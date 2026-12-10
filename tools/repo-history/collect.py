#!/usr/bin/env python3
"""Walk the git history of main and write one row of metrics per commit.

Output, in docs/history/: commits.csv (one row per commit), files.csv (the
per-file sizes at HEAD) and line-ages.csv (HEAD's lines by the day they were
last written).
Reads blobs through `git cat-file --batch`, so it checks nothing out.
Run from anywhere inside the repository:  tools/repo-history/collect.py
"""
import csv, datetime, os, re, subprocess, sys
from collections import Counter

ROOT = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
OUT = os.path.join(ROOT, "docs", "history")

TEST_NAMES = {"Lecture", "Proofs", "Examples", "Compare", "Checks", "Figure11",
              "GraphExamples", "CertShape"}
DISPLAY_NAMES = {"Pretty", "Outline", "Inspect"}
SPEC_NAMES = {"Statement", "Trusted", "Specification", "Main"}
KEYWORDS = {"module", "open", "import", "data", "record", "field", "variable",
            "private", "infix", "infixl", "infixr", "where", "pattern",
            "postulate", "constructor", "instance", "syntax", "mutual", "abstract",
            "--", "{-", "{-#", "with", "rewrite"}
BLOCK_STARTS = ("data ", "record ", "variable", "field", "constructor", "private variable")
SIG = re.compile(r"^( {0,2})(\S+(?: +\S+)*?) +: ")


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args], text=True)


def category(path):
    """spec / proof / display / tests, by where the module lives and its name."""
    name = os.path.splitext(os.path.basename(path))[0]
    if name in SPEC_NAMES:
        return "spec"
    if re.search(r"(^|/)(\d-)?(Tests|Benchmarks)/", path) or name in TEST_NAMES \
            or name.endswith("Tests") or name in {"All", "Formulas", "Readouts",
                                                  "KnownVerdicts", "WorkedExample"}:
        return "tests"
    if name in DISPLAY_NAMES or "Display/" in path:
        return "display"
    return "proof"


def layer(path):
    m = re.match(r"LTL/(\d)-", path)
    return m.group(1) if m else ""


def agda_stats(text):
    """Lines that are blank, comment or code; top-level definitions (approximate:
    type signatures at indentation 0 or 2, outside data/record/variable blocks);
    data and record types; non-ASCII symbols used."""
    blank = comment = code = defs = types = 0
    in_block = 0          # depth of {- -} comments
    skip_indent = None    # inside a data/record/variable block opened at this indent
    for raw in text.splitlines():
        line = raw.rstrip()
        s = line.strip()
        if in_block:
            comment += 1
            in_block += s.count("{-") - s.count("-}")
            continue
        if not s:
            blank += 1
            continue
        if s.startswith("{-") and not s.startswith("{-#"):
            comment += 1
            in_block = max(0, s.count("{-") - s.count("-}"))
            continue
        if s.startswith("--"):
            comment += 1
            continue
        code += 1
        indent = len(line) - len(line.lstrip(" "))
        if skip_indent is not None:
            if indent > skip_indent:
                continue
            skip_indent = None
        if indent <= 2 and (s.startswith("data ") or s.startswith("record ")):
            types += 1
        if any(s.startswith(b) for b in BLOCK_STARTS):
            skip_indent = indent
            continue
        m = SIG.match(line)
        if m and indent <= 2:
            names = m.group(2).split()
            if names[0] not in KEYWORDS and not names[0].startswith(("(", "{", "∀", "λ")):
                defs += len(names)
    symbols = {ch for ch in text if ord(ch) > 127}
    return dict(blank=blank, comment=comment, code=code, defs=defs, types=types), symbols


def main():
    commits = git("log", "--reverse", "--first-parent", "--format=%H\t%h\t%aI\t%an\t%s",
                  "HEAD").strip().splitlines()
    numstat = {}
    for block in git("log", "--first-parent", "--numstat", "--format=@%H").split("@")[1:]:
        lines = block.strip().splitlines()
        added = deleted = a_agda = d_agda = 0
        for l in lines[1:]:
            parts = l.split("\t")
            if len(parts) != 3 or parts[0] == "-":
                continue
            a, d, p = int(parts[0]), int(parts[1]), parts[2]
            added += a; deleted += d
            if p.endswith(".agda") or p.endswith(".agda}"):
                a_agda += a; d_agda += d
        numstat[lines[0]] = (added, deleted, a_agda, d_agda)

    cat = subprocess.Popen(["git", "-C", ROOT, "cat-file", "--batch"],
                           stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def blob(sha):
        cat.stdin.write((sha + "\n").encode()); cat.stdin.flush()
        header = cat.stdout.readline().split()
        size = int(header[2])
        data = cat.stdout.read(size); cat.stdout.read(1)
        return data.decode("utf-8", errors="replace")

    rows, cache = [], {}
    cats = ("spec", "proof", "display", "tests")
    files_at_head = []
    for i, entry in enumerate(commits):
        full, short, date, author, subject = entry.split("\t", 4)
        tree = git("ls-tree", "-r", "--format=%(objectname)\t%(path)", full).splitlines()
        row = dict(n=i + 1, hash=short, date=date, author=author, subject=subject)
        for c in cats:
            for k in ("files", "lines", "code", "comment", "blank", "defs", "types"):
                row[f"{c}_{k}"] = 0
        for k in range(1, 10):
            row[f"layer{k}_code"] = 0
        symbols = set()
        tex = md = tool = review = statement = 0
        for t in tree:
            sha, path = t.split("\t", 1)
            if path.endswith(".agda"):
                if sha not in cache:
                    cache[sha] = agda_stats(blob(sha))
                st, sy = cache[sha]
                symbols |= sy
                c = category(path)
                row[f"{c}_files"] += 1
                row[f"{c}_lines"] += st["blank"] + st["comment"] + st["code"]
                for k in ("code", "comment", "blank", "defs", "types"):
                    row[f"{c}_{k}"] += st[k]
                if layer(path):
                    row[f"layer{layer(path)}_code"] += st["code"]
                if os.path.basename(path) in ("Statement.agda", "Trusted.agda"):
                    statement = st["code"]
                if i == len(commits) - 1:
                    files_at_head.append(dict(path=path, category=c, layer=layer(path), **st))
            elif path.endswith(".tex"):
                tex += blob(sha).count("\n")
            elif path.endswith(".md") and not path.startswith(".claude"):
                md += blob(sha).count("\n")
            elif path.startswith("tools/") and not path.endswith((".svg", ".json", ".css", ".md")):
                tool += blob(sha).count("\n")
            elif path == "docs/review.tsv":
                review = sum(1 for l in blob(sha).splitlines() if l and not l.startswith("#"))
        row.update(tex_lines=tex, md_lines=md, tool_lines=tool, reviewed_defs=review,
                   statement_code=statement, symbols=len(symbols),
                   agda_files=sum(row[f"{c}_files"] for c in cats),
                   agda_lines=sum(row[f"{c}_lines"] for c in cats),
                   agda_code=sum(row[f"{c}_code"] for c in cats),
                   agda_defs=sum(row[f"{c}_defs"] for c in cats))
        a, d, aa, da = numstat.get(full, (0, 0, 0, 0))
        row.update(added=a, deleted=d, agda_added=aa, agda_deleted=da)
        rows.append(row)
        print(f"{i + 1:3} {short} {row['agda_code']:6} code {row['agda_defs']:5} defs", file=sys.stderr)
    cat.stdin.close(); cat.wait()

    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, "commits.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader(); w.writerows(rows)
    with open(os.path.join(OUT, "files.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(files_at_head[0].keys()))
        w.writeheader(); w.writerows(sorted(files_at_head, key=lambda r: r["path"]))
    line_ages([r["path"] for r in files_at_head])


def line_ages(paths):
    """git blame of every Agda line at HEAD (following moves and copies), counted
    by the day its text was last written, its author and its kind."""
    counts = Counter()
    for path in paths:
        out = git("blame", "-w", "-M", "-C", "--line-porcelain", "HEAD", "--", path)
        when = who = None
        for l in out.splitlines():
            if l.startswith("author-time "):
                when = int(l.split()[1])
            elif l.startswith("author "):
                who = l[7:]
            elif l.startswith("\t"):
                s = l[1:].strip()
                kind = "blank" if not s else "comment" if s.startswith(("--", "{-", "-}")) else "code"
                day = datetime.datetime.fromtimestamp(when).date().isoformat()
                counts[(day, who, category(path), kind)] += 1
    with open(os.path.join(OUT, "line-ages.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["day", "author", "category", "kind", "lines"])
        for k in sorted(counts):
            w.writerow([*k, counts[k]])


if __name__ == "__main__":
    main()
