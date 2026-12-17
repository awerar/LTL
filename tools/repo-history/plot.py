#!/usr/bin/env python3
"""Draw the history charts from docs/history/*.csv into docs/history/*.svg,
and write the tables the slides draw five of them from (docs/history/slides,
read by docs/presentation/charts.typ).

The SVGs are 10 x 5 in, text in the Metropolis theme's dark colour.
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
    "svg.fonttype": "none", "svg.hashsalt": "history", "font.family": "sans-serif",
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


def save(fig, name, tight=True):
    if tight:
        fig.tight_layout()
    fig.savefig(os.path.join(D, name + ".svg"), metadata={"Date": None})   # same data, same file
    fig.savefig(os.path.join(D, name + ".png"), dpi=200)
    plt.close(fig)


# The turns the code-size charts mark, at the commits that made them.
EVENTS = [("6047f96", "One procedure\nof three kept"), ("64542f4", "Until\nadded"),
          ("898cfcd", "Readable\nproofs")]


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
    at = {r["hash"]: when(r) for r in C}
    top = max(sum(p[1][i] for p in parts) for i in range(len(xs)))
    for commit, label in EVENTS:
        x = at[commit]
        ax.axvline(x, ymax=1.02 / 1.22, color=INK, lw=0.8, ls=(0, (2, 2)))   # stops below its label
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


def probed(P, M):
    """Per probed commit (in time order): its date, and for each formula decided
    within the time limit its derivation size (0 for a countermodel), lasso
    length (0 for a derivation) and the seconds it took."""
    date = {r["hash"]: when(r) for r in M}
    size, lasso, secs = defaultdict(dict), defaultdict(dict), defaultdict(dict)
    for c, f, s, l, t in P:
        if s.isdigit():
            size[c][f] = int(s); lasso[c][f] = int(l); secs[c][f] = float(t)
    commits = sorted((c for c in size if c in date), key=lambda c: date[c])
    return date, commits, size, lasso, secs


def proof_sizes(P, M):
    """Rule applications in decide's proof of each valid Figure 11 formula, at
    the probed commits; a formula not decided within the time limit is absent."""
    date, commits, size, _, _ = probed(P, M)
    if len(commits) < 3:                 # not a history yet: run proofsizes.py on more commits
        return
    valid = sorted({f for c in commits for f, n in size[c].items() if n > 0})
    fig, ax = plt.subplots()
    for f in valid:
        if f == "axT":
            continue
        pts = [(date[c], size[c][f]) for c in commits if size[c].get(f)]
        ax.plot([p[0] for p in pts], [p[1] for p in pts], color=PROOF, alpha=0.35, lw=1.2,
                marker="o", ms=3)
    pts = [(date[c], size[c]["axT"]) for c in commits if size[c].get("axT")]
    ax.plot([p[0] for p in pts], [p[1] for p in pts], color=DISPLAY, lw=2.5, marker="o", ms=7,
            mec="white", mew=1.5, label="□ p ⇒ p", zorder=3)
    ax.annotate(f"{pts[0][1]:,}", pts[0], textcoords="offset points", xytext=(0, 10),
                ha="center", va="bottom", fontsize=12)
    ax.annotate(f"{pts[-1][1]:,}", pts[-1], textcoords="offset points", xytext=(10, 0),
                ha="left", va="center", fontsize=12)
    ax.set_xlim(right=pts[-1][0] + dt.timedelta(days=1.5))
    ax.plot([], [], color=PROOF, alpha=0.5, lw=1.2, marker="o", ms=3, label="Other valid formulas")
    ax.set_yscale("log")
    ax.set_ylim(top=max(p[1] for p in pts) * 8)
    ax.yaxis.set_major_formatter(thousands)
    ax.set_ylabel("Proof size (rule applications)")
    date_axis(ax)
    ax.legend(loc="upper right")
    save(fig, "proof-sizes")


# The versions the runtime chart compares: the last before the search could
# get far, and the days it decided more, or all 46 faster.
UNDONE = "#c5cdcf"     # not decided within the limit: a grey that holds on a white slide
MILESTONES = ["a81d37c", "11707da", "47a19a4", "f971585", "b62d01f"]


def speed(P, T, M):
    """Per milestone: which of the 46 Figure 11 formulas it decides within the
    time limit (a dot each, filled if decided), and the seconds for all of
    them, or a bar to the limit where it was stopped."""
    date, commits, size, _, secs = probed(P, M)
    ms = [c for c in MILESTONES if c in size]
    if len(ms) < 3:
        return
    limit, total = 180, 46
    fig, (left, right) = plt.subplots(1, 2, figsize=(10, 4.6), sharey=True,
                                      gridspec_kw={"width_ratios": [1.25, 1]})
    for y, c in enumerate(ms[::-1]):
        done = len(size[c])
        for k in range(total):              # two rows of 23 dots
            x, dy = k % 23, (0.14 if k < 23 else -0.14)
            left.plot(x, y + dy, "o", ms=6.5, mew=0, color=PROOF if k < done else UNDONE)
        if done == total:
            right.barh(y, sum(secs[c].values()), color=PROOF, height=0.55)
            right.text(sum(secs[c].values()) + 4, y, f"{sum(secs[c].values()):.0f} s",
                       va="center", fontsize=13)
        else:
            right.barh(y, limit, color=UNDONE, height=0.55, hatch="///", edgecolor="#9fabae",
                       linewidth=0)
    right.axvline(limit, color=MUTED, lw=1, ls=(0, (4, 3)))
    left.set_yticks(range(len(ms)), [date[c].strftime("%-d %b") for c in ms[::-1]], color=INK)
    left.set_xlim(-1, 23)
    left.set_xticks([])
    left.set_xlabel("Formulas decided (of 46)")
    right.set_xlim(0, 200)
    right.set_xticks([0, 60, 120, 180], ["0 s", "60 s", "120 s", "3 min"])
    right.set_xlabel("Time for all 46")
    for ax in (left, right):
        ax.grid(axis="y", visible=False)
        ax.tick_params(axis="y", length=0)
    left.grid(axis="x", visible=False)
    fig.subplots_adjust(left=0.12, right=0.97, top=0.96, bottom=0.2, wspace=0.08)
    save(fig, "speed", tight=False)


def lassos(P, M):
    """The lasso (start, stem and cycle) of each invalid Figure 11 formula, a
    dot each in the row of its length: at the first commit that refuted them
    all, and today."""
    date, commits, size, lasso, _ = probed(P, M)
    found = {c: [n for n in lasso[c].values() if n > 0] for c in commits}
    full = max(len(v) for v in found.values())
    complete = [c for c in commits if len(found[c]) == full]
    if len(complete) < 2:
        return
    first, last = complete[0], complete[-1]
    lo = min(found[first] + found[last]); hi = max(found[first] + found[last])
    width = max(max(Counter(found[c]).values()) for c in (first, last))
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.6), sharey=True, gridspec_kw={"wspace": 0.05})
    for ax, c, label in ((axes[0], first, date[first].strftime("%-d %b")), (axes[1], last, "Today")):
        count = Counter(found[c])
        for n in range(lo, hi + 1):
            ax.axhline(n, color=GRID, lw=1, zorder=1)
            ax.plot(range(count[n]), [n] * count[n], "o", ms=9, color=PROOF, mew=0, zorder=2)
        for side in ("left", "right", "top", "bottom"):
            ax.spines[side].set_visible(False)
        ax.grid(False)
        ax.set_xticks([])
        ax.tick_params(axis="y", length=0)
        ax.set_xlim(-0.8, width + 0.5)
        ax.set_title(label, fontsize=15, color=INK, loc="left")
    axes[0].set_yticks(range(lo, hi + 1))
    axes[0].set_ylim(hi + 0.6, lo - 0.6)
    axes[0].set_ylabel("Lasso length")
    save(fig, "lassos")


def hours(C):
    h = Counter(when(r).hour for r in C)
    fig, ax = plt.subplots(figsize=(10, 4))
    xs = list(range(7, 19))
    ax.bar(xs, [h[x] for x in xs], color=PROOF, width=0.7)
    ax.set_xticks(xs, [f"{x}:00" for x in xs], fontsize=12)
    ax.grid(axis="x", visible=False)
    ax.set_ylabel("Commits")
    save(fig, "hours")


# The slides draw their charts in Typst (docs/presentation/charts.typ) from
# these tables, written to docs/history/slides/: time is in days since the
# Monday the code-size chart starts on.
ORIGIN = dt.datetime(2026, 11, 9)


def days(t):
    return round((t - ORIGIN).total_seconds() / 86400, 4)


def write(name, header, table):
    os.makedirs(os.path.join(D, "slides"), exist_ok=True)
    with open(os.path.join(D, "slides", name + ".csv"), "w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(header)
        out.writerows(table)


def slide_tables(P, M):
    """The data of the five slide charts, one table each."""
    # Code lines by part after each commit, from the last commit before the
    # origin; a last row half a day on, so the final step shows.
    start = max(i for i, r in enumerate(M) if when(r) <= ORIGIN)
    code = [(max(0, days(when(r))), int(r["spec_code"]) + int(r["proof_code"]),
             int(r["display_code"]), int(r["tests_code"])) for r in M[start:]]
    code.append((code[-1][0] + 0.5,) + code[-1][1:])
    write("code-size", ("day", "proof", "display", "tests"), code)
    at = {r["hash"]: when(r) for r in M}
    write("events", ("day", "label"),           # a | breaks the label's line
          [(days(at[c]), label.replace("\n", "|")) for c, label in EVENTS])

    add, rem = Counter(), Counter()
    for r in M[1:]:                     # the initial import is off the scale
        d = when(r).replace(hour=0, minute=0, second=0)
        add[d] += int(r["agda_added"]); rem[d] += int(r["agda_deleted"])
    write("churn", ("day", "added", "deleted"),
          [(days(d), add[d], rem[d]) for d in sorted(add)])

    date, commits, size, lasso, secs = probed(P, M)
    write("proof-sizes", ("formula", "day", "size"),
          [(f, days(date[c]), n) for c in commits for f, n in sorted(size[c].items()) if n > 0])

    write("speed", ("date", "decided", "seconds"),
          [(date[c].strftime("%-d %b"), len(size[c]),
            round(sum(secs[c].values())) if len(size[c]) == 46 else "")
           for c in MILESTONES if c in size])

    found = {c: [n for n in lasso[c].values() if n > 0] for c in commits}
    full = max(len(v) for v in found.values())
    complete = [c for c in commits if len(found[c]) == full]
    before, after = Counter(found[complete[0]]), Counter(found[complete[-1]])
    write("lassos", ("length", "before", "after"),
          [(n, before[n], after[n]) for n in range(min(before | after), max(before | after) + 1)])


def main():
    C = rows("commits.csv")
    code_size(C); proof_path(C); churn(C); layers(rows("files.csv")); review(C)
    line_age(rows("line-ages.csv")); hours(C)
    P = [tuple(r) for r in csv.reader(open(os.path.join(D, "proofsizes.csv")))] \
        if os.path.exists(os.path.join(D, "proofsizes.csv")) else []
    T = [tuple(r) for r in csv.reader(open(os.path.join(D, "checktimes.csv")))] \
        if os.path.exists(os.path.join(D, "checktimes.csv")) else []
    proof_sizes(P, C); speed(P, T, C); lassos(P, C)
    slide_tables(P, C)


if __name__ == "__main__":
    main()
