#!/usr/bin/env python3
"""Run the decision procedure of past commits on the Figure 11 formulas.

For each commit given, export its tree (git archive, nothing checked out) to a
scratch directory, write a probe module that imports that commit's `decide`
(its SCC procedure: `decideSCC` while there were several) and `derivSize`,
defines the 46 formulas of Schmitt & Goubault-Larrecq's Figure 11 (as
LTL/Tests/Formulas.agda does today), and asks Agda to normalise
`derivSize` of each derivation (0 for a countermodel).  Records the time to
typecheck the probe from scratch, and when each answer arrives.

    tools/repo-history/proofsizes.py [--jobs N] [--timeout S] COMMIT...

Appends to docs/history/proofsizes.csv (commit, formula, derivation size,
lasso length, seconds) and
docs/history/checktimes.csv (commit, seconds to load).
"""
import argparse, csv, json, os, re, select, shutil, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
OUT = os.path.join(ROOT, "docs", "history")
SCRATCH = os.environ.get("PROBE_DIR", tempfile.gettempdir())


def git(*a):
    return subprocess.check_output(["git", "-C", ROOT, *a], text=True)


def figure11():
    """Names of the 46 formulas in the figure's order, and the definitions they need."""
    verdicts = git("show", "HEAD:LTL/Benchmarks/KnownVerdicts.agda")
    names = re.findall(r"^(\w+)-verdict :", verdicts, re.M)
    src = git("show", "HEAD:LTL/Tests/Formulas.agda")
    defs = dict(re.findall(r"^(\S+) : Formula\n(\1 = .*)$", src, re.M))
    names = [n for n in names if n in defs]           # the figure's, not axK5fwd
    keep = ["pv", "qv", "rv", "dumL", "dumLb", "dumR"] + names
    body = "\n".join(f"{n} : Formula\n{defs[n]}" for n in keep)
    return names, body


def module_of(tree, pattern, prefer=None):
    """The module (dotted name) of the first .agda file whose text matches."""
    hits = []
    for dirpath, _, files in os.walk(os.path.join(tree, "LTL")):
        for f in files:
            if f.endswith(".agda"):
                p = os.path.join(dirpath, f)
                if re.search(pattern, open(p, encoding="utf-8").read(), re.M):
                    hits.append(os.path.relpath(p, tree)[:-5].replace(os.sep, "."))
    if prefer:
        hits.sort(key=lambda h: not re.search(prefer, h))
    return hits[0] if hits else None


def hs(s):
    return json.dumps(s)


def probe(commit, timeout, names, body):
    short = git("rev-parse", "--short", commit).strip()
    tree = os.path.join(SCRATCH, f"probe-{short}")
    shutil.rmtree(tree, ignore_errors=True)
    os.makedirs(tree)
    subprocess.run(f"git -C {hs(ROOT)} archive {commit} | tar -x -C {hs(tree)}",
                   shell=True, check=True)
    scc = module_of(tree, r"^decideSCC *:")
    dec = scc or module_of(tree, r"^decide *:")
    fn = "decideSCC" if scc else "decide"
    size = module_of(tree, r"^derivSize( |$)")
    shape = module_of(tree, r"^cmCycle *:")
    # The lasso's states: the start, the stem and the cycle.  Until 8 December
    # cmRest lists the stem followed by the cycle; later cmStem the stem alone.
    stem_fn = "cmStem" if module_of(tree, r"^cmStem *:") and not module_of(tree, r"^cmRest *:") else "cmRest"
    lasso = ("suc (len (L.cmStem Q c) + len (L.cmCycle Q c))" if stem_fn == "cmStem"
             else "suc (len (L.cmRest Q c))")
    form = module_of(tree, r"^module LTL\.([\w-]+\.)?Formula ")      # LTL/…/Formula.agda
    prel = module_of(tree, r"^module LTL\.(\d-Lib\.|Lib\.)?Prelude")
    src = f"""module Probe where
open import Agda.Builtin.Nat
open import {form}
open import {prel} using (inl; inr; List; []; _∷_)   -- the commit's own List
import {dec} as D
import {size} as I
import {shape} as L

{body}

len : {{A : Set}} -> List A -> Nat
len []       = zero
len (_ ∷ xs) = suc (len xs)

-- The derivation's size and 0, or 0 and the countermodel's lasso length.
size : Formula -> List Nat
size Q with D.{fn} Q
... | inl d = I.derivSize d ∷ 0 ∷ []
... | inr c = 0 ∷ {lasso} ∷ []
"""
    probe_file = os.path.join(tree, "Probe.agda")
    open(probe_file, "w", encoding="utf-8").write(src)
    flags = [] if any(f.endswith(".agda-lib") for f in os.listdir(tree)) else ["-i", tree]
    load = f"IOTCM {hs(probe_file)} NonInteractive Indirect (Cmd_load {hs(probe_file)} [{','.join(map(hs, flags))}])"
    cmds = [load] + [f"IOTCM {hs(probe_file)} NonInteractive Indirect "
                     f"(Cmd_compute_toplevel DefaultCompute {hs('size ' + n)})" for n in names]
    proc = subprocess.Popen(["agda", "--interaction-json"], cwd=tree, stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    proc.stdin.write("\n".join(cmds) + "\n"); proc.stdin.close()
    # Agda answers a long computation in one line, so a read can block past the
    # time limit: a watchdog kills it then, and the answers so far are kept.
    watchdog = threading.Timer(timeout, proc.kill); watchdog.start()
    start = last = time.time()
    loaded, results, i, error = None, [], 0, ""
    while time.time() - start < timeout and i < len(names):
        r, _, _ = select.select([proc.stdout], [], [], 5)
        if not r:
            if proc.poll() is not None:
                break
            continue
        line = proc.stdout.readline()
        if not line:
            break
        line = line.removeprefix("JSON> ").strip()
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        info = msg.get("info", {}) if msg.get("kind") == "DisplayInfo" else {}
        if info.get("kind") == "AllGoalsWarnings" and loaded is None:
            loaded = last = time.time()
            if info.get("errors"):
                error = str(info["errors"])[:500]; break
        elif info.get("kind") == "Error":
            error = str(info.get("error", info))[:500]
            if loaded is None:
                break
            results.append((names[i], "", "", round(time.time() - last, 2))); last = time.time(); i += 1
        elif info.get("kind") == "NormalForm":
            now = time.time()
            nums = re.findall(r"\d+", info.get("expr", ""))
            results.append((names[i], *(nums + ["", ""])[:2], round(now - last, 2)))
            last = now; i += 1
    watchdog.cancel(); proc.kill()
    shutil.rmtree(tree, ignore_errors=True)
    print(f"{short}: {fn} from {dec}; load {None if loaded is None else round(loaded - start)} s, "
          f"{i}/{len(names)} formulas in {round(time.time() - start)} s {error}", file=sys.stderr)
    return short, (None if loaded is None else round(loaded - start, 1)), results, error


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("commits", nargs="+")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=1200)
    a = ap.parse_args()
    names, body = figure11()
    os.makedirs(OUT, exist_ok=True)
    with ThreadPoolExecutor(a.jobs) as ex:
        futures = [ex.submit(probe, c, a.timeout, names, body) for c in a.commits]
        for f in as_completed(futures):     # each commit saved as soon as it is done
            short, load, results, error = f.result()
            with open(os.path.join(OUT, "checktimes.csv"), "a", newline="") as fh:
                csv.writer(fh).writerow([short, load, len(results), error])
            with open(os.path.join(OUT, "proofsizes.csv"), "a", newline="") as fh:
                w = csv.writer(fh)
                for n, s, l, t in results:
                    w.writerow([short, n, s, l, t])


if __name__ == "__main__":
    main()
