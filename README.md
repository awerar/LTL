# Constructive LTL decision procedures in Agda

This development constructs a decision procedure, `decide`, returning either
a derivation of a temporal formula or a certified lasso countermodel. It
searches the state graph for fair strongly connected components (m5). Its
derivations use a checked propositional-consequence rule, which keeps the
certificates short.

The current language has propositional variables, the constants `⊤` and `⊥`,
negation `¬`, implication `⇒`, conjunction `∧`, disjunction `∨`, **next** `○`,
**always** `□` and **until** `U`. Eventually `◇` and equivalence `⇔` are
abbreviations.

## Start here

- [Master's thesis proposal](docs/ltl-master-thesis.pdf)
  ([LaTeX source](docs/ltl-master-thesis.tex)): learn LTL, understand the existing
  proof, extend it with Until, and study execution and readable certificates.
- [Proof extraction from a failed LTL tableau](docs/m4.pdf)
  ([LaTeX](docs/m4.tex)): the state-elimination argument.
- [The SCC decision procedure](docs/m5.pdf)
  ([LaTeX](docs/m5.tex)): the graph certificate argument and comparison.
- [The shape of the proof](docs/proof-shape.pdf)
  ([LaTeX](docs/proof-shape.tex)): how the Agda proof is put together, read
  top down from the specification, and where it differs from the two notes
  above.
- [LTL/Statement.agda](LTL/Statement.agda): the specification, a small
  hand-checked module stating the LTL semantics and what a decision procedure
  must prove. [LTL/8-Procedures/Correct.agda](LTL/8-Procedures/Correct.agda) proves it for the
  procedure, and [LTL/Main.agda](LTL/Main.agda) states the result: a few lines
  whose type is the specification's record of obligations.
- [LTL/8-Procedures/Decide.agda](LTL/8-Procedures/Decide.agda): the public
  decision procedure, [LTL/8-Procedures/Answer.agda](LTL/8-Procedures/Answer.agda):
  what it returns, and [LTL/8-Procedures/Inspect.agda](LTL/8-Procedures/Inspect.agda):
  how to look inside an answer.

## Check the development

Tested with **Agda 2.8.0**. No Agda standard library is needed. From the repository
root (`LTL.agda-lib` supplies the include path; interfaces go to `_build/`):

```sh
agda LTL/Main.agda
agda LTL/Pretty.agda
agda LTL/9-Tests/Checks.agda
agda LTL/9-Tests/GraphExamples.agda
agda LTL/9-Tests/Figure11.agda
agda LTL/9-Benchmarks/Examples.agda
agda LTL/9-Benchmarks/Lecture.agda
```

`Checks` and `GraphExamples` hold the computational checks of the core
modules. `Examples` decides 46 formulas from Schmitt and Goubault-Larrecq.
`Lecture` examines a worked example. These benchmark modules take longer than
the core proofs.
Timings quoted in the source comments depend on the machine and evaluation
method.

The files use `--safe --without-K --exact-split`. There are no postulates,
unfinished goals, or termination overrides. The procedures return a derivation
or a finite lasso countermodel. `LTL/8-Procedures/Correct.agda` connects this to the
semantics of `LTL/Statement.agda`: `decide` is a `DecisionProcedure`, a formula
is derivable exactly when it is valid, and it has a lasso countermodel exactly
when it is not. `LTL/Main.agda` collects the three as the specification's
record `Statement`; since `--safe` is coinfective, checking it also checks that
nothing below it is unsafe.
When it answers true, the formula is valid, meaning true at time 0 of every
lasso (ultimately periodic) interpretation. When it answers false, it returns a
lasso on which the formula is false. Validity on arbitrary infinite words is
not stated. The proposal discusses that distinction.

## Viewing proofs

[LTL/Pretty.agda](LTL/Pretty.agda) prints the result of `decide` in a
readable form. For a valid formula you get a numbered Hilbert proof, where
each line is an axiom or follows from earlier lines by MP, Gen, or PC: a
tautological consequence of the lines it cites, the tautology itself not
printed. An axiom instance that only one line uses is named in that line
(`PC 4, K○, Exp`) rather than given its own. Only the lines the conclusion
rests on are shown, and the characteristic formula of each state is named
once, as χ₁, χ₂, …, at the top, with the sets of states the proof uses as
β₁, β₂, …, each with what it is ("the states removed by removals 1–2").

The proof opens with a sketch in words: the states as a table of the atoms
that tell them apart, where each state can step, and why each removal goes
("χ₁ steps only to itself, and ◇ p holds in it; yet it promises ◇ □ ¬ p").
Then come its parts: the state condition, the transition facts, one part per
removal (its step lemmas, its refutation, and the join to the states removed
before), and the conclusion. Each transition fact is noted in words, as
"¬ □ p carries over while p holds". The proof applies a few derived rules
over and over (a longer transition fact, the step from a state's facts to
where it can go, the refutation of a sink or a block, the join); each use is
one line citing its premises, as `[block] 14–16` (the rule's name in brackets), and each rule is derived
once, in an appendix, at one of its uses, with letters for the formulas that
change from use to use. `--flat` prints the same derivation as one list in
the order it was built, with no sketch, parts or appendix. Both open with
the proof's size: its numbered lines, and those of the appendix. For an invalid formula you get the lasso
countermodel: the variables true at each time point, and where the loop
starts. The abbreviations `⇔` and `◇` are printed as such.

From a terminal (needs Python 3):

```sh
tools/show-proof 'G p -> p'                 # numbered proof
tools/show-proof '□ pv ⇒ pv'                # the same, in Agda syntax
tools/show-proof --flat 'G p -> p'          # the proof as one flat list
tools/show-proof --html proof.html 'F G p -> G F p'   # also a page with foldable parts
tools/show-proof --tree 6 'G p -> p'        # proof tree, to depth 6
tools/show-proof 'F p & F q -> F (p & q)'   # countermodel
tools/show-proof --raw 'F p'                # formula without abbreviations
tools/show-proof --expr 'renderDeriv (dne {pv})'   # any String expression
```

The formula can be written in ASCII or in Agda syntax, or a mix of both. The
ASCII forms are:

| ASCII | Means |
|---|---|
| `~`, `!`, `not` | `¬` |
| `X`, `next` | `○` |
| `G`, `[]`, `always` | `□` |
| `F`, `<>`, `eventually` | `◇` |
| `&`, `/\`, `and` | `∧` |
| `\|`, `\/`, `or` | `∨` |
| `->`, `=>` | `⇒` |
| `<->`, `<=>` | `⇔` |
| `true`, `false` | `⊤`, `⊥` |

The variables `p q r s t` and `x0`, `x1`, … are `var 0` to `var 4` and `var N`.
In the output, `var 0` to `var 4` are printed `p` to `t`, and later variables `x5`, `x6`, ….
Precedence is Agda's: prefix operators bind tightest, then `U`, `∧`, `∨`, `⇒`
(right associative), `⇔`. The
formula is evaluated with `LTL.Pretty` and `LTL.9-Tests.Figure11` open, so `pv`, `qv`,
`axT`, … can also be used. `tools/show-proof --help` lists all of this. Set
`AGDA` to choose the Agda binary. Quote the formula: unquoted, the shell reads
the `>` in `->` as a redirection. The first run after an edit rechecks the
modules `LTL.Pretty` depends on, which can take a minute.

In an editor, load `LTL/Pretty.agda`, then:

- Emacs: `C-u C-u C-c C-n prove (□ pv ⇒ pv)` prints the text with real line
  breaks. Plain `C-c C-n` shows a quoted string with `\n` escapes.
- Editors that talk to Agda over `--interaction-json` (for example the VS Code
  extensions) always show a quoted string. `C-c C-n proveLines (□ pv ⇒ pv)`
  gives one quoted string per line.

Other functions: `proveTree n Q`, `renderDeriv d` and `renderTree n d` for any
derivation `d`, `showFormula` and `showFormulaRaw`.

Limitations: rendering is computed by Agda's normaliser, so it is only
practical for small certificates.

## Reviewing the proof

`tools/proof-map` shows the development as a tree of definitions under
`statement` in [LTL/Main.agda](LTL/Main.agda), read from Agda's own cross-references (`agda --html`). It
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
Code (the skill is in `.claude/skills/rereview/`). It reads `stale --json`,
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

### In VS Code

[tools/vscode-proof-map](tools/vscode-proof-map) is a small extension that
shows the same map in VS Code. It is a front end to `tools/proof-map` and
needs no npm packages or build step. It adds:

- a **Proof Map** view in the activity bar: the tree under the root, with a
  checkbox per definition (ticking it runs `done` or `undo`), the number of
  open definitions below each node, and a filter that hides fully reviewed
  subtrees. Right-click a node to focus on its branch (*Focus on This
  Branch*, also in the editor's context menu for the definition at the
  cursor) or to add a note. While focused, the tree, both next lists and the
  status bar count cover only that branch, and the view shows where it sits
  (`statement › decideCorrect › decide › provableSCC`). The go-to-file button in each
  view's title, or a click on the status bar count, opens the focused
  definition. To unfocus, use the × button in any view's title or beside the
  status bar count, *Unfocus* in the editor's context menu, or *Proof Map:
  Unfocus* in the command palette.
  *Show Users* switches the tree to the definitions that use a node, upwards
  (as `tree --up`); the home button returns to the main tree.
- **Next, top down** and **Next, bottom up** lists (`next` and `next --up`),
  grouped by branch the same way, each entry showing its weight.
- above each definition in an Agda file, its review status (click to toggle),
  how many definitions it uses (click to reveal it in the tree) and how many
  use it (click for its users). The editor's context menu has *Reveal in
  Proof Map* and *Show Users*.
- at the top of each Agda file, how many of its definitions are reviewed:
  click the count to list the rest and jump to one, or *mark all*. *Mark
  File Reviewed* is also in the explorer's, the editor tab's and the tree's
  context menus, with an Undo button afterwards; *Remove File's Review
  Marks* asks first.
- to find what is left in a file: `Alt+N` and `Alt+P` (*Go to Next/Previous
  Unreviewed Definition*) move the cursor through the definitions not yet
  reviewed, or changed since, wrapping around at the ends; *List Unreviewed
  in This File…* (the editor's, the tab's and the explorer's context menus)
  lists them; and each open definition has a blue mark in the scroll bar.
- in the explorer and on editor tabs, a badge per Agda file and folder: the
  number of open definitions (`9+` beyond 99), a green `✓` when all are
  reviewed, a yellow `~` when some changed since their review; the tooltip
  gives the counts. Partly reviewed files keep git's colours. The setting
  `proofMap.explorerBadges` turns this off.
- the overall count in the status bar; its tooltip gives the number of open
  definitions between reviewed ones.
- out-of-date reviews, shown clearly: a **Changed since review** view
  (only when there are some, with a count badge) lists definitions whose
  code changed since their review, and marks of definitions that no longer
  exist. Click an entry to open it; a mark whose definition was renamed is
  matched, by its reviewed code, to the likely new name, which a click opens
  (right-click to remove the old mark). In the editor only what changed
  since the review is marked: changed text on a yellow background, a dashed
  line where lines were removed, the reviewed text on hover, and a mark in
  the scroll bar. This compares with a copy of each reviewed definition that
  `proof-map` keeps in `_build/proof-map-reviewed/` (or, failing that, with
  git); without either, only the name is marked. In the tree their names are
  highlighted and described as changed; the status bar turns yellow with
  the count and opens the view. Ticking a checkbox, or the CodeLens above
  the definition, marks it reviewed again.
- after `/rereview`, the **Changed since review** view shows Claude's triage:
  *Low risk*, *Medium risk* and *High risk* headers, each holding its
  groups. A group opens with Claude's reason, then its old marks as where
  they went (`All → Inside`, `Pred (removed)`), then its changed
  definitions, each with a one-line summary and its module (the summary is
  also in the editor's hover on the change). The ✓✓ button re-marks a group,
  or every group under a risk header, with Undo afterwards; what changed
  since the triage stays under *Not triaged*. The view's sparkle button
  copies `/rereview` for Claude Code.
- the **Re-review** tab (the preview button on that view, or *Proof Map:
  Open Re-review Tab*): the same triage with the room of an editor. Each
  risk level and group is a card with Claude's full reason and Accept
  buttons; each item shows its summary and module, opens on a click, and
  unfolds a diff of the definition as reviewed against now, the changed
  words marked. A filter narrows everything by name, summary or module.
  Without a triage it lists the out-of-date reviews one by one.
- *Show Diff Against Review* opens VS Code's side-by-side diff of a stale
  definition (or a vanished one against its new name) as reviewed and now:
  from the tab (↗), the view (inline), the `diff` CodeLens above a stale
  definition, or the editor's context menu.

The map is rebuilt when an `.agda` file is saved and when `docs/review.tsv`
changes. If Agda fails, the last checked state is shown, with a warning.
To install it, run *Developer: Install Extension from Location…* from the
command palette and choose `tools/vscode-proof-map`. `test/run` drives the
extension in a separate, windowless VS Code instance (`test/suite.js`), on a
copy of the ledger.

## Repository layout

The notes (`m4`, `m5`), the thesis proposal and the methodology are in
[docs/](docs). The Agda modules are grouped by the part of the argument they
formalise. A module's name follows its path, so `LTL/2-Syntax/Formula.agda` is
`LTL.2-Syntax.Formula`.

| Folder | Modules | What it is |
|---|---|---|
| `LTL/` | `Statement`, `Main`, `Pretty` | the specification (semantics, the proof system `⊢`, the obligations) and the few lines stating they are met, the two files to trust; readable output |
| `LTL/1-Lib/` | `Base`, `Prelude`, `ListTests`, `Subsets`, `Exhaustible`, `DecEq`, `Nodes`, `Graph`, `FairGraph` | foundations without the standard library; Boolean tests over lists; sets with Boolean membership; inductively finite sets; decidable equality and membership; graph search and the generic fair-graph certificate theorem of m5 |
| `LTL/2-Syntax/` | `Formula`, `Skel`, `SkelLemmas`, `Deriv` | syntax and deductive rules (`⊢ A`: A is derivable), m4 §1 |
| `LTL/3-Rules/` | `Prop`, `Temporal` | derived rules, m4 Lemmas 1.1–1.2 (each propositional rule one (PC) node at a scheme) |
| `LTL/4-Semantics/` | `Orbit`, `OrbitEval` | positions on a lasso and Boolean evaluation of formulas there |
| `LTL/5-States/` | `Valuation`, `Common`, `State`, `Step`, `StateGraph`, `Eventuality`, `Taut`, `CompletePC`, `StepLemma`, `Closure` | states, the transition relation and its graph, eventualities, the (PC) nodes about beta and the step lemma, and the explored state space, m4 §2 and §4 |
| `LTL/6-Countermodel/` | `Lasso`, `Hintikka` | finite lasso countermodels and their correctness, m4 §5 |
| `LTL/7-SCC/` | `SccExtract` | graph certificates applied to temporal logic, m5 |
| `LTL/8-Procedures/` | `Answer`, `Inspect`, `Decide`, `Everything`, `Correct` | the decision procedure and its answer type, m4 Thm 6.1; functions that look inside an answer; the proof that the Boolean evaluation is the specification's semantics, so the procedure is a `DecisionProcedure` and derivability and countermodels match validity |
| `LTL/9-Tests/` | `Checks`, `GraphExamples`, `CertShape`, `Figure11` | computational checks of the core modules; the shape of a certificate, for the checks; the formulas of the benchmark, without running it |
| `LTL/9-Benchmarks/` | `Examples`, `Lecture` | slow benchmarks |

The modules that work over one fixed formula P (most of `5-States/`,
and all of `6-Countermodel/` and `7-SCC/`) take it as a module parameter,
so P is not passed around inside them. `Decide` is parameterised the same way
by the input Q, and opens them at `¬ Q`. `LTL/8-Procedures/Everything.agda`
opens all of these modules without arguments for everyone else, so there
every name takes its formula first: `allStates P`, `Lasso (¬ Q) v0`, `decide Q`.

The textbook and external papers used during the original development are not
included in this repository; bibliographic links are provided in the proposal.
