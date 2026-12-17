# Tools

Helpers for reading and reviewing the development. Run them from the
repository root. They need Python 3 and Agda on the `PATH`; set `AGDA` to
choose another Agda binary.

| Tool | What it does | More |
|---|---|---|
| [`show-proof`](show-proof) | Decides a formula and prints the result readably: a numbered Hilbert proof, a proof tree, or a lasso countermodel. Formulas may be written in ASCII (`'G p -> p'`) or in Agda syntax. | [Viewing proofs](../README.md#viewing-proofs) |
| [`proof-map`](proof-map) | Shows the proof as a tree of definitions, top down from `statement` in `LTL/Main.agda` or upwards from any definition. Records which definitions are reviewed in `docs/review.tsv` and marks one as stale when its code changes; `/rereview` in Claude Code groups the stale ones for re-accepting. | [below](#reviewing-the-proof-with-proof-map) |
| [`repo-history/`](repo-history) | Charts and facts about the repository's history: `collect.py` reads every commit, `proofsizes.py` runs past commits' own `decide` on Figure 11, `plot.py` draws the charts and the tables the slides draw theirs from. | [docs/history](../docs/history/README.md) |
| [`vscode-proof-map/`](vscode-proof-map) | A VS Code extension that runs `proof-map`: the tree with checkboxes, lists of what to review next, review status above each definition, and next/previous unreviewed definition in a file. | [its README](vscode-proof-map/README.md) |

```sh
tools/show-proof 'F p & F q -> F (p & q)'   # countermodel
tools/proof-map tree --depth 2              # the top of the proof
tools/proof-map next                        # what to review next, top down
tools/proof-map next --up                   # ... and bottom up
tools/proof-map file LTL/1-Lib/Graph.agda   # what is left to review in a file
tools/proof-map triage                      # stale reviews as Claude grouped them
tools/vscode-proof-map/test/run             # the extension's test, without a window
tools/vscode-proof-map/screenshots/run      # the presentation's screenshots of it
tools/repo-history/plot.py                  # the history charts, after collect.py
```

Each script prints its full usage with `--help`. `proof-map` writes Agda's
HTML to `_build/proof-map/`, which is not tracked. To install the extension,
run *Developer: Install Extension from Location…* in VS Code and choose
`tools/vscode-proof-map`.

## Reviewing the proof with proof-map

`tools/proof-map` shows the development as a tree of definitions under
`statement` in [LTL/Main.agda](../LTL/Main.agda), read from Agda's own cross-references (`agda --html`). It
also records which definitions have been reviewed:

```sh
tools/proof-map tree --depth 2           # the top of the tree
tools/proof-map tree sccGraph --open     # a subtree, reviewed parts folded
tools/proof-map next                     # open definitions with a reviewed user
tools/proof-map next provableSCC         # ... only inside that branch
tools/proof-map next --up                # open definitions whose uses are reviewed
tools/proof-map tree closure --up        # who uses closure, upwards
tools/proof-map show provableSCC --src   # uses, users and source
tools/proof-map done decide -m "note"    # mark as reviewed
tools/proof-map done LTL/1-Lib/Exhaustible.agda    # mark a whole file (or LTL.1-Lib.Exhaustible)
tools/proof-map status                   # progress per module
tools/proof-map file LTL/1-Lib/Graph.agda    # what is left to review in a file
tools/proof-map stale --diff             # reviews that are out of date, and what changed
tools/proof-map triage                   # ... as Claude grouped them (/rereview)
tools/proof-map accept low               # re-mark every low-risk group
```

Marks can be made in any order, so a review can work top down from
`statement` (`next`), bottom up from the foundations (`next --up`; a group
of mutually recursive definitions becomes ready together), or from both ends.
`status` then also counts the open definitions left between a reviewed
definition above and one below, where the two meet.

The next lists are grouped by branch (the children of the root), the branch
with the most open definitions first. Inside a branch they follow the tree,
heaviest subtree first, so a review finishes one part before moving on
rather than jumping around. To review one part of the proof on its own, give
its top definition as the root: `next provableSCC` lists only what lies
under `provableSCC`. `--order weight` gives a single list ranked by what each
definition carries, `--order tree` a single list in tree order.

Review marks are kept in `docs/review.tsv` (written by the first `done`), with a
hash of each definition's source (comments and spacing are ignored). When the
code of a reviewed definition changes, its mark shows as stale (`~`) until it
is marked again. `stale` lists these, and also marks whose definition no
longer exists (renamed or removed); `undo` with the old full name removes
such a mark.

A rename makes every user of the renamed definition stale. Marking the
renamed definition (its new name) re-marks those users whose only change is
the new name, keeping their review dates, and removes the old name's mark
when the definition kept exactly its reviewed code. Renamed files are
followed through git.

What a refactor leaves beyond that, Claude triages: run `/rereview` in Claude
Code (the skill is in [`.claude/skills/rereview/`](../.claude/skills/rereview/SKILL.md)). It reads `stale --json`,
explains each change, decides where the marks of vanished definitions went
(renamed to what, or removed), and groups everything by cause and risk (low:
statements unchanged; medium: changed but equivalent; high: the meaning may
have changed) in `_build/proof-map-triage.json`. `triage` prints the groups;
`accept GROUP` (or `accept low`) re-marks a whole group: its stale
definitions, and for a renamed definition the new name, dropping the old
mark. Claude never marks anything unless you name the groups; an item whose
code changed after the triage is skipped.

`Statement` (the hand-checked specification) and Agda's builtins are not
tracked. `Base` and `Prelude` are tracked but folded: they are used almost
everywhere, so the tree and the next lists do not go into them from the rest
of the proof. Review them by file (`done LTL/1-Lib/Prelude.agda`, or the
CodeLenses and badges in VS Code), or focus on one of their definitions to
see its tree within the library. `status` counts them with the proof that
uses them.
