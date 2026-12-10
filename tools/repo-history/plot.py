#!/usr/bin/env python3
"""Draw the history charts from docs/history/*.csv into docs/history/*.svg.

Sized for a 16:9 slide below its title (10 x 5 in); text in the Metropolis
theme's dark colour, set in Fira Sans when the viewer has it (text stays text
in the SVG, so Typst sets it in the slides' own font).
"""
import csv, datetime as dt, os, statistics, subprocess
from collections import Counter, defaultdict
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.dates as mdates
from matplotlib.ticker import FuncFormatter

ROOT = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
D = os.path.join(ROOT, "docs", "history")

INK, MUTED, GRID = "#23373b", "#6b7b7e", "#e3e6e6"
PROOF, DISPLAY, TESTS, EXTRA = "#257de0", "#eb811b", "#00b894", "#6a4ce2"   # validated order
plt.rcParams.update({
    "svg.fonttype": "none", "font.family": "sans-serif",
    "font.sans-serif": ["Fira Sans", "DejaVu Sans"], "font.size": 15,
    "text.color": INK, "axes.labelcolor": INK, "xtick.color": MUTED, "ytick.color": MUTED,
    "axes.edgecolor": GRID, "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.8,
    "axes.spines.top": False, "axes.spines.right": False, "axes.spines.left": False,
    "axes.axisbelow": True, "figure.figsize": (10, 5), "savefig.transparent": True,
    "lines.linewidth": 2, "legend.frameon": False,
})
thousands = FuncFormatter(lambda v, _: f"{v:,.0f}")


def rows(name):
    p = os.path.join(D, name)
    return list(csv.DictReader(open(p))) if os.path.exists(p) else []


def when(r):
    return dt.datetime.fromisoformat(r["date"]).replace(tzinfo=None)


def date_axis(ax):
    ax.xaxis.set_major_locator(mdates.WeekdayLocator(byweekday=mdates.MO))
    ax.xaxis.set_major_formatter(mdates.DateFormatter("%-d %b"))
    ax.grid(axis="x", visible=False)


def save(fig, name):
    fig.tight_layout()
    fig.savefig(os.path.join(D, name + ".svg"))
    fig.savefig(os.path.join(D, name + ".png"), dpi=200)
    plt.close(fig)


def code_size(C):
    """Agda code lines (no comments, no blank lines) by part, commit by commit."""
    xs = [when(r) for r in C] + [when(C[-1]) + dt.timedelta(hours=12)]
    I = lambda k: [int(r[k]) for r in C] + [int(C[-1][k])]
    proof = [a + b for a, b in zip(I("spec_code"), I("proof_code"))]
    parts = [("Proof path (Statement, Main, layers 1–8)", proof, PROOF),
             ("Display (Pretty and friends)", I("display_code"), DISPLAY),
             ("Tests and benchmarks", I("tests_code"), TESTS)]
    fig, ax = plt.subplots()
    ax.stackplot(xs, *[p[1] for p in parts], colors=[p[2] for p in parts], step="post",
                 edgecolor="white", linewidth=1.5)
    ax.yaxis.set_major_formatter(thousands)
    ax.set_ylabel("Lines of Agda code")
    date_axis(ax)
    events = [("2026-11-10", "Unicode\nsyntax"), ("2026-11-19", "One procedure\nof three kept"),
              ("2026-12-03", "Until\nadded"), ("2026-12-08", "Readable\nproofs")]
    top = max(sum(p[1][i] for p in parts) for i in range(len(xs)))
    for d, label in events:
        x = dt.datetime.fromisoformat(d)
        ax.axvline(x, color=INK, lw=0.8, ls=(0, (2, 2)))
        ax.text(x, top * 1.04, label, fontsize=11, color=MUTED, ha="center", va="bottom")
    ax.set_ylim(0, top * 1.22)
    y = 0
    for label, series, _ in parts:          # direct labels, inside each band at the right
        ax.text(xs[-1], y + series[-1] / 2, " " + label.split(" (")[0], va="center",
                fontsize=12, color=INK)
        y += series[-1]
    start = dt.datetime(2026, 11, 9)       # unchanged since the import of 26 Oct
    ax.set_xlim(start, xs[-1])
    ax.margins(x=0)
    save(fig, "code-size")


def proof_path(C):
    """The proof path alone: code and definitions, each on its own axis (two panels)."""
    xs = [when(r) for r in C]
    code = [int(r["spec_code"]) + int(r["proof_code"]) for r in C]
    defs = [int(r["spec_defs"]) + int(r["proof_defs"]) for r in C]
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.6))
    for ax, ys, label in ((axes[0], code, "Code lines"), (axes[1], defs, "Definitions")):
        ax.step(xs, ys, where="post", color=PROOF)
        ax.set_title(label, loc="left", fontsize=15, color=INK)
        ax.yaxis.set_major_formatter(thousands)
        ax.set_ylim(0, max(ys) * 1.15)
        date_axis(ax)
        ax.xaxis.set_major_locator(mdates.WeekdayLocator(byweekday=mdates.MO, interval=2))
        lo = min(range(1, len(ys)), key=lambda i: ys[i])
        for i, va in ((0, "bottom"), (lo, "top"), (len(ys) - 1, "bottom")):
            ax.plot(xs[i], ys[i], "o", ms=7, color=PROOF, mec="white", mew=1.5)
            ax.annotate(f"{ys[i]:,}", (xs[i], ys[i]), textcoords="offset points",
                        xytext=(0, 9 if va == "bottom" else -11), ha="center", va=va, fontsize=12)
    save(fig, "proof-path")


def churn(C):
    """Agda lines added and deleted, per day."""
    add, rem = Counter(), Counter()
    for r in C[1:]:              # the initial import (12,289 lines) is off the scale
        d = when(r).date()
        add[d] += int(r["agda_added"]); rem[d] += int(r["agda_deleted"])
    days = sorted(add)
    fig, ax = plt.subplots()
    ax.bar(days, [add[d] for d in days], color=PROOF, width=0.7, label="Lines added")
    ax.bar(days, [-rem[d] for d in days], color=DISPLAY, width=0.7, label="Lines deleted")
    ax.axhline(0, color=INK, lw=0.8)
    ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{abs(v):,.0f}"))
    ax.set_ylabel("Agda lines per day")
    date_axis(ax)
    ax.legend(loc="lower right", ncol=1)
    big = max(days, key=lambda d: rem[d])
    ax.annotate("Two procedures removed", (big, -rem[big]), textcoords="offset points",
                xytext=(14, 4), fontsize=12, va="center")
    save(fig, "churn")


def layers(F):
    """Code lines per layer at HEAD."""
    names = {"1": "1 Foundations", "2": "2 Syntax, proof system", "3": "3 Derived rules",
             "4": "4 Semantics on lassos", "5": "5 States, transitions", "6": "6 Countermodels",
             "7": "7 SCC certificates", "8": "8 Decision procedure", "9": "9 Display"}
    count = Counter()
    for r in F:
        key = names.get(r["layer"]) or ("Statement + Main" if r["category"] == "spec" else
                                         "Benchmarks" if "Benchmarks" in r["path"] else "Tests")
        count[key] += int(r["code"])
    order = ["Statement + Main"] + list(names.values()) + ["Tests", "Benchmarks"]
    colour = lambda k: DISPLAY if k.startswith("9") else TESTS if k in ("Tests", "Benchmarks") else PROOF
    fig, ax = plt.subplots(figsize=(10, 5.4))
    ys = range(len(order))[::-1]
    ax.barh(list(ys), [count[k] for k in order], color=[colour(k) for k in order], height=0.65)
    for y, k in zip(ys, order):
        ax.text(count[k] + 15, y, f"{count[k]:,}", va="center", fontsize=12, color=INK)
    ax.set_yticks(list(ys), order, color=INK)
    ax.tick_params(axis="y", length=0)
    ax.grid(axis="y", visible=False)
    ax.xaxis.set_major_formatter(thousands)
    ax.set_xlabel("Lines of Agda code today")
    save(fig, "layers")


def review(C):
    xs = [when(r) for r in C if int(r["reviewed_defs"]) or when(r) > dt.datetime(2026, 11, 23)]
    ys = [int(r["reviewed_defs"]) for r in C if int(r["reviewed_defs"]) or when(r) > dt.datetime(2026, 11, 23)]
    fig, ax = plt.subplots(figsize=(10, 4.6))
    ax.step(xs, ys, where="post", color=PROOF)
    total = 590   # tools/proof-map status: definitions below `statement` today
    ax.axhline(total, color=MUTED, lw=1, ls=(0, (4, 3)))
    ax.text(xs[0], total + 12, f"{total} definitions on the proof path today", fontsize=12, color=MUTED)
    ax.plot(xs[-1], ys[-1], "o", ms=7, color=PROOF, mec="white", mew=1.5)
    ax.annotate(f"{ys[-1]} marked", (xs[-1], ys[-1]), textcoords="offset points", xytext=(0, -14),
                ha="center", va="top", fontsize=12)
    ax.set_ylim(0, total * 1.12)
    ax.set_ylabel("Definitions marked reviewed")
    date_axis(ax)
    save(fig, "review")


def line_age(A):
    """HEAD's code lines by the day they were last written."""
    by = defaultdict(Counter)
    for r in A:
        if r["kind"] == "code":
            by[r["category"] if r["category"] != "spec" else "proof"][dt.date.fromisoformat(r["day"])] += int(r["lines"])
    days = sorted(set().union(*by.values()))
    fig, ax = plt.subplots()
    bottom = [0] * len(days)
    for cat, colour, label in (("proof", PROOF, "Proof path"), ("display", DISPLAY, "Display"),
                               ("tests", TESTS, "Tests and benchmarks")):
        vals = [by[cat][d] for d in days]
        ax.bar(days, vals, bottom=bottom, color=colour, width=0.7, label=label,
               edgecolor="white", linewidth=1)
        bottom = [b + v for b, v in zip(bottom, vals)]
    ax.yaxis.set_major_formatter(thousands)
    ax.set_ylabel("Code lines in today's files")
    date_axis(ax)
    ax.legend(loc="upper left")
    save(fig, "line-age")


def proof_sizes(P, M):
    """Derivation size (constructors of ⊢) of decide's answer on the 22 valid
    Figure 11 formulas, at the probed commits."""
    if not P:
        return
    date = {r["hash"]: when(r) for r in M}
    by = defaultdict(dict)
    for c, f, s, t in P:
        if s.isdigit():
            by[c][f] = int(s)
    valid = sorted({f for c in by for f, s in by[c].items() if s > 0})
    commits = sorted((c for c in by if c in date), key=lambda c: date[c])
    if len(commits) < 3:                 # not a history yet: run proofsizes.py on more commits
        return
    fig, ax = plt.subplots()
    for f in valid:
        pts = [(date[c], by[c][f]) for c in commits if by[c].get(f)]
        ax.plot([p[0] for p in pts], [p[1] for p in pts], color=PROOF, alpha=0.25, lw=1.2)
    med = [(date[c], statistics.median([by[c][f] for f in valid if by[c].get(f)]))
           for c in commits if any(by[c].get(f) for f in valid)]
    ax.plot([m[0] for m in med], [m[1] for m in med], color=DISPLAY, lw=2.5, marker="o", ms=7,
            mec="white", mew=1.5, label="Median of the 22 valid formulas")
    ax.plot([], [], color=PROOF, alpha=0.4, lw=1.2, label="One valid formula")
    ax.set_yscale("log")
    ax.yaxis.set_major_formatter(thousands)
    ax.set_ylabel("Derivation size (rule applications)")
    date_axis(ax)
    ax.legend(loc="upper right")
    save(fig, "proof-sizes")


def speed(P, T, M):
    """Seconds to typecheck from scratch, and to decide all 46 formulas."""
    if not T:
        return
    date = {r["hash"]: when(r) for r in M}
    total = Counter(); n = Counter()
    for c, f, s, t in P:
        total[c] += float(t); n[c] += 1
    load = {r[0]: float(r[1]) for r in T if r[1]}
    full = sorted((c for c in load if c in date and n[c] == 46), key=lambda c: date[c])
    if len(full) < 3:
        return
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.6))
    for ax, ys, title in ((axes[0], [load[c] for c in full], "Typecheck from scratch"),
                          (axes[1], [total[c] for c in full], "Decide all 46 formulas")):
        ax.plot([date[c] for c in full], ys, color=PROOF, marker="o", ms=7, mec="white", mew=1.5)
        ax.set_title(title + " (s)", loc="left", fontsize=15, color=INK)
        ax.set_ylim(0, max(ys) * 1.15)
        date_axis(ax)
        ax.xaxis.set_major_locator(mdates.WeekdayLocator(byweekday=mdates.MO, interval=2))
    save(fig, "speed")


def hours(C):
    h = Counter(when(r).hour for r in C)
    fig, ax = plt.subplots(figsize=(10, 4))
    xs = list(range(7, 19))
    ax.bar(xs, [h[x] for x in xs], color=PROOF, width=0.7)
    ax.set_xticks(xs, [f"{x}:00" for x in xs], fontsize=12)
    ax.grid(axis="x", visible=False)
    ax.set_ylabel("Commits")
    save(fig, "hours")


def main():
    C = rows("commits.csv")
    code_size(C); proof_path(C); churn(C); layers(rows("files.csv")); review(C)
    line_age(rows("line-ages.csv")); hours(C)
    P = [tuple(r) for r in csv.reader(open(os.path.join(D, "proofsizes.csv")))] \
        if os.path.exists(os.path.join(D, "proofsizes.csv")) else []
    T = [tuple(r) for r in csv.reader(open(os.path.join(D, "checktimes.csv")))] \
        if os.path.exists(os.path.join(D, "checktimes.csv")) else []
    proof_sizes(P, C); speed(P, T, C)


if __name__ == "__main__":
    main()
