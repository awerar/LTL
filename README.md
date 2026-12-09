# Constructive LTL decision procedures in Agda

A decision procedure for linear temporal logic, written and proved correct in
Agda. Given a formula, `decide` returns either a Hilbert-style derivation of
it or a finite lasso on which it is false, so every answer comes with a
certificate that can be checked on its own.

The logic has propositional variables, the constants `⊤` and `⊥`, negation
`¬`, implication `⇒`, conjunction `∧`, disjunction `∨`, **next** `○`,
**always** `□` and **until** `U`; eventually `◇` and equivalence `⇔` are
abbreviations. The proof system is Ben-Ari's, with the two axioms of Until
and one checked propositional rule (PC).

## What is proved

[LTL/Statement.agda](LTL/Statement.agda) is the specification: a short
module, checked by hand, that defines the semantics of LTL on lassos, the
proof system `⊢`, and a record of obligations.
[LTL/Main.agda](LTL/Main.agda) inhabits that record:

- `decide` is a **decision procedure**: when it answers true the formula is
  valid, and when it answers false it gives a lasso countermodel;
- a formula is **derivable exactly when it is valid** (soundness and
  completeness of `⊢`);
- a formula has a **lasso countermodel exactly when it is not valid**.

Every file is checked with `--safe --without-K --exact-split`, without the
standard library: there are no postulates, holes or termination pragmas, and
since `--safe` is inherited by importers, checking `Main` checks everything
below it. Valid means true at time 0 of every lasso, that is, every
ultimately periodic model. Validity over arbitrary infinite sequences is not
stated. For LTL the two agree, but that theorem is not formalised.

The procedure searches the state graph of the negated formula for a cycle
that keeps every promise its states make (every `◇` and every `U` is
eventually fulfilled). If it finds one, the cycle is the countermodel. If it
does not, the search returns a finite record of why, an order in which the
graph can be taken apart, and the derivation is built by induction along
that order. No infinite path, pigeonhole principle or excluded middle is
used.

## Documentation

- [docs/deciding-ltl.pdf](docs/deciding-ltl.pdf)
  ([LaTeX](docs/deciding-ltl.tex)): the mathematics of the whole
  development in one note: the specification, soundness, states and
  transitions, the graph theorem, the two branches of the procedure,
  examples, and the design choices. Every result is tagged with its Agda
  name, and an appendix maps results to modules.
- [docs/examples.md](docs/examples.md): what `tools/show-proof` prints, a
  derivation with its sketch and a lasso countermodel.
- [docs/ltl-master-thesis.pdf](docs/ltl-master-thesis.pdf)
  ([LaTeX](docs/ltl-master-thesis.tex)): the project proposal.
- [tools/README.md](tools/README.md): the tools for printing proofs and for
  reviewing the development.

To read the code, start at [LTL/Statement.agda](LTL/Statement.agda) and
[LTL/Main.agda](LTL/Main.agda), then
[LTL/8-Procedures/Correct.agda](LTL/8-Procedures/Correct.agda) (the
obligations from `decide`) and
[LTL/8-Procedures/Decide.agda](LTL/8-Procedures/Decide.agda) (the
procedure). Section 1 of the note draws the proof tree below `statement`,
with the section that explains each part.

## Check the development

Tested with **Agda 2.8.0** and **2.6.3**. No Agda standard library is needed.
From the repository root (`LTL.agda-lib` supplies the include path;
interfaces go to `_build/`):

```sh
agda LTL/Main.agda
agda LTL/9-Display/Pretty.agda
agda LTL/Tests/All.agda
agda LTL/Benchmarks/KnownVerdicts.agda
agda LTL/Benchmarks/WorkedExample.agda
```

`Main` is the result. `Tests/All` checks every fast test: the graph
search (`GraphTests`), the state space (`StateTests`), `decide`'s answers
(`DecideTests`) and the printer's exact output (`PrettyTests`), on the
formulas named in `Tests/Formulas`. The two benchmarks take longer.
`KnownVerdicts` runs `decide` on the 46 formulas of Figure 11 of Schmitt and
Goubault-Larrecq and checks that it proves exactly the 22 marked valid
there: a check of the specification against verdicts settled independently.
`WorkedExample` compares one formula's run with a course's hand analysis
(and finds its countermodel unfair). Timings quoted in the source comments
depend on the machine.

Then try the procedure (needs Python 3; the first run checks `LTL.9-Display.Pretty`):

```sh
tools/show-proof 'G p -> G G p'             # valid: a derivation
tools/show-proof 'F p & F q -> F (p & q)'   # invalid: a countermodel
```

```
⊬ ◇ p ∧ ◇ q ⇒ ◇ (p ∧ q)

Countermodel: the formula is false at time 0.  Variables true at each time:
    0  {p}
    1  {q}
    2  {}
then repeating forever:
    3  {}
  (back to time 3)
```

## Viewing proofs

[LTL/9-Display/Pretty.agda](LTL/9-Display/Pretty.agda) prints the result of `decide` in a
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
Then come its parts: the state condition, the transitions, one part per
removal (its step lemmas, its refutation, and the join to the states removed
before), and the conclusion. Each transition is noted in words, as
"¬ □ p carries over while p holds". The proof applies a few derived rules
over and over (a longer transition, the step from a state's transitions
to where it can go, the refutation of a sink or a block, the join); each use is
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
tools/show-proof --expr 'renderDeriv ¬⊥'    # any String expression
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
formula is evaluated with `LTL.9-Display.Pretty` and `LTL.Tests.Formulas` open, so `pv`, `qv`,
the example formulas (`bnb`, `uConv`, …) and those of Figure 11 (`axT`, `axG`, …)
can also be used. `tools/show-proof --help` lists all of this. Set
`AGDA` to choose the Agda binary. Quote the formula: unquoted, the shell reads
the `>` in `->` as a redirection. The first run after an edit rechecks the
modules `LTL.9-Display.Pretty` depends on, which can take a minute.

In an editor, load `LTL/9-Display/Pretty.agda`, then:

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
`statement` and records which definitions have been reviewed, in
`docs/review.tsv`; [tools/vscode-proof-map](tools/vscode-proof-map) shows
the same map in VS Code. See [tools/README.md](tools/README.md).

## Repository layout

The note, the examples, the proposal and the review ledger
(`review.tsv`) are in [docs/](docs). The Agda modules are grouped by the
part of the argument they formalise; the last column gives the section of
[the note](docs/deciding-ltl.pdf) that explains each folder. A module's name follows its path, so `LTL/2-Syntax/Formula.agda` is
`LTL.2-Syntax.Formula`.

| Folder | Modules | What it is | Note |
|---|---|---|---|
| `LTL/` | `Statement`, `Main` | the specification (semantics, the proof system `⊢`, the obligations) and the few lines stating they are met, the two files to trust | §2 |
| `LTL/1-Lib/` | `Base`, `Prelude`, `ListTests`, `Subsets`, `Exhaustible`, `DecEq`, `Nodes`, `Graph`, `FairGraph` | foundations without the standard library; Boolean tests over lists; sets with Boolean membership; inductively finite sets; decidable equality and membership; graph search and the generic fair-graph certificate theorem | §5, §6 |
| `LTL/2-Syntax/` | `Formula`, `Skel`, `SkelLemmas`, `Deriv` | syntax and deductive rules (`⊢ A`: A is derivable) | §2 |
| `LTL/3-Rules/` | `Prop`, `Temporal` | derived rules (each propositional rule one (PC) node at a scheme) | §3 |
| `LTL/4-Semantics/` | `Orbit`, `OrbitEval` | positions on a lasso, Boolean evaluation of formulas there, and soundness | §4 |
| `LTL/5-States/` | `Valuation`, `Common`, `State`, `Step`, `StateGraph`, `Eventuality`, `Taut`, `CompletePC`, `StepLemma`, `Closure` | states, the transition relation and its graph, eventualities, the (PC) nodes about beta and the step lemma, and the explored state space | §5, §7, §8 |
| `LTL/6-Countermodel/` | `Lasso`, `Hintikka` | finite lasso countermodels and their correctness | §9 |
| `LTL/7-SCC/` | `SccExtract` | graph certificates turned into derivations | §8 |
| `LTL/8-Procedures/` | `Answer`, `Decide`, `Everything`, `Correct` | the decision procedure and its answer type; the proof that the Boolean evaluation is the specification's semantics, so the procedure is a `DecisionProcedure` and derivability and countermodels match validity | §4, §10 |
| `LTL/9-Display/` | `Inspect`, `Trace`, `Outline`, `Pretty` | off the proof path: looking inside an answer, the certificate's removals one by one, the sections of a printed proof, and the readable output | §11 |
| `LTL/Tests/` | `Formulas`, `Readouts`, `GraphTests`, `StateTests`, `DecideTests`, `PrettyTests`, `All` | fast checks by `refl`: the named example formulas, results read as plain data, and one module per subject; `All` imports them all | §6, §11 |
| `LTL/Benchmarks/` | `KnownVerdicts`, `WorkedExample` | slow: `decide` against published verdicts, and against a hand analysis | §11 |

The modules that work over one fixed formula P (most of `5-States/`,
and all of `6-Countermodel/` and `7-SCC/`) take it as a module parameter,
so P is not passed around inside them. `Decide` is parameterised the same way
by the input Q, and opens them at `¬ Q`. `LTL/8-Procedures/Everything.agda`
opens all of these modules without arguments for everyone else, so there
every name takes its formula first: `allStates P`, `Lasso (¬ Q) v0`, `decide Q`.

## Background

The project started from Thierry Coquand's development
[coquand/LTL](https://github.com/coquand/LTL), which decided the fragment
with `○` and `□` and came with two notes, on an elimination procedure and on
SCC certificates. This repository is a project in the Chalmers course DAT085
that builds on it: it adds Until, the hand-checked specification
`Statement` and its proof `Main`, a single SCC procedure whose derivations
stay short, readable printed proofs, and tools for reviewing the proof.
[docs/deciding-ltl.pdf](docs/deciding-ltl.pdf) replaces the two notes. The
textbook and papers it cites are not included; the note and the proposal
give the references.
