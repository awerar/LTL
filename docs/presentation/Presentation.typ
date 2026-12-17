#import "@preview/touying:0.8.0": *
#import themes.metropolis: *

#import "@preview/curryst:0.6.0": rule, prooftree

// The theme, colours, operators and repeated tables are in style.typ, the
// drawings in figures.typ; this file holds the slides' content.
#import "style.typ": *
#import "figures.typ": *

#show: presentation.with(
  title: [A decision procedure for Linear Temporal Logic in Agda],
  subtitle: [A project for DAT085],
  author: [Alexander Wahlsten \ #text(size: 0.8em, fill: luma(110))[Supervisor: Thierry Coquand]],
  date: datetime.today(),
)

// The opening of both semantics slides: what an interpretation is, an
// example one as an infinite word, and the notation σ, i ⊨ A.
#let semantics-intro() = [
  An *Interpretation* $sigma(i, x)$ is an assigment of truth values to variables at each time

  #v(1em)

  #align(center, infinite-word(
    ($p$, $q$),
    (
      (true, false, false, true, true, false, true, true),
      (false, false, true, true, false, true, false, true),
    ),
  ))

  We write $sigma, i models p$ if formula $p$ evaluates to true in interpretation $sigma$ at time $i$.
]

#title-slide()

/*
Presentation plan:
Short overview of the project and the presentation
What is linear temporal logic
How does the proof work? (Explain with propositional first)
Showcase Agda
Process

*/

/*== Outline <touying:hidden>

#components.adaptive-columns(outline(title: none, indent: 1em))*/

== What is Linear Temporal Logic?

#title-focus("ltl")

- Temporal extension of propositional logic
- New connectives: $alw, ev, nxt, until$
- Examples @benari[p. 231]:
  - "If a request is made to print a file, eventually the file will be printed." \
    #h(1.5em) $alw ("request" -> ev "printed")$
  - "The operating system will never deadlock." \
    #h(1.5em) $alw not "deadlock"$

== What is a decision procedure?

#title-focus("procedure")

*Validity:* "It is always true"

- $a -> a or b$
- $not (a and b) <-> not a or not b$

*Decision Procedure:* Procedure that decides validity

#v(0.5em)

#align(center, decision-figure())

== What is Agda?

#title-focus("agda")

#grid(
  columns: (2fr, 3fr),
  align: top,
  gutter: 2cm,
  text()[
    - Interactive Theorem Prover
    - Functional programming language
      - Dependent types
    - Types are propositions
    - Programs are proofs

    #pause

    #v(0.5em)

    #unnumbered[
      ```agda
      decide : (Q : Formula)
            -> Valid Q ⊎ Invalid Q
      ```
    ]
  ],
  text()[
    // Shown from the start; only the signature on the left waits.
    #meanwhile
    ```agda
    data Bool : Set where
      true  : Bool
      false : Bool

    not : Bool -> Bool
    not true  = false
    not false = true

    not-not : (b : Bool) -> not (not b) ≡ b
    not-not true  = refl
    not-not false = refl
    ```
  ]
)

== Project Overview

- *Starting point*
  - An existing Agda LTL development
  - Three decision procedures
  - Fully written by an LLM

- *Goals*
  - Understand LTL & decision procedure
  - Improve code
    - Simplify
    - Shorter derivations
    - Add #until
    - Faster runtime
  - Learn how to use AI with formal verification

== AI Disclosure

This presentation has been created with AI aid

- AI has been used for:
  - Formatting & styling
  - Generating tables / figures
  - Examples
  - Typst code
  - Proofreading

- AI has *not* been used for:
  - Structure
  - Content
  - "Generate a presentation for me"


= Linear Temporal Logic (LTL)

== Propositional Logic

#grid(
  columns: (1fr, auto),
  align: horizon,
  gutter: 2cm,
  [
    - Variables: $a, b, c, p, q$ ...
    - Connectives: $not, and, or, ->, <->, top, bot$
    - Formulas: $(not a), (a or b), (a -> b -> c)$
    - Semantics:
      - An *interpretation* $sigma$ assigns T / F to each variable
      - Evaluation by truth table ($sigma models A$)
      - $A$ is *valid* if it is true for any interpretation ($models A$)
    /*- Tautology: $a and b -> a$
    - Proof system: $der a and b -> a$*/
  ],
  stack(
    dir: ttb,
    spacing: 1.2em,
    align(center, interpretation(($a$, $b$), (true, false))),
    truth-table(($a$, $b$, $a or b$),
      ([T], [T], [T]),
      ([T], [F], [T]),
      ([F], [T], [T]),
      ([F], [F], [F]),
      highlight: 1,
    ),
  ),
)

== Formulas

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | top | bot | not A | A -> B | A and B | A or B | A <-> B \
  "Temporal" & quad & | & nxt A | alw A | ev A | A until B
$

=== Readings

#align(center, reading-table(
  ($nxt A$, [$A$ is true at the _next_ step]),
  ($alw A$, [$A$ is _always_ true]),
  ($ev A$, [$A$ is _eventually_ true]),
  ($A until B$, [$B$ is eventually true, and $A$ is true _until_ then]),
))


#readings()

== Reduced Propositional Grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | not A | A -> B \
  "Temporal" & quad & | & nxt A | alw A | ev A | A until B
$

=== Other connectives

#align(center, definition-table(
  ($top$, $p -> p$),
  ($bot$, $not top$),
  ($A or B$, $not A -> B$),
  ($A and B$, $not (A -> not B)$),
  ($A <-> B$, $(A -> B) and (B -> A)$),
))



#readings()

== Semantics

#semantics-intro()

#v(1em)

#align(center)[
  $
    sigma, i models p & quad <==> quad sigma(i, p) "is true" \
    sigma, i models not A & quad <==> quad "not" sigma, i models A \
    sigma, i models A -> B & quad <==> quad "if" sigma, i models A "then" sigma, i models B
  $
]

#readings()

== Temporal Semantics

#semantics-intro()

#v(1em)

#align(center)[
  $
    sigma, i models nxt A & quad <==> quad sigma, i + 1 models A \
    sigma, i models alw A & quad <==> quad sigma, k models A "for all" k >= i \
    sigma, i models ev A & quad <==> quad sigma, k models A "for some" k >= i \
    sigma, i models A until B & quad <==> quad sigma, k models B "for some" k >= i", and" sigma, j models A "for all" i <= j < k
  $
]

#readings()

== Examples: ○ and □

#example($nxt p$, ($p$,),
  ((false, true, false, true, false),),
  marked: (1,))

#v(2.5em)

#example($alw p$, ($p$,),
  ((true, true, true, true, true),),
  marked: range(5))

#readings()

== Examples: ◇ and U

#example($ev p$, ($p$,),
  ((false, false, false, true, false),),
  marked: (3,))
  
#v(2.5em)

#example($p until q$, ($p$, $q$),
  (
    (true, true, false, true, false),
    (false, false, true, false, false),
  ),
  marked: (0, 1, 2))

#readings()

/*== Examples from beginning

#example($alw ("request" -> ev "printed")$, ($"request"$, $"printed"$),
  (
    (false, true, false, false, true, false, false),
    (false, false, false, true, false, true, false),
  ),
  marked: (1, 3, 4, 5))

#v(2.5em)

#example($alw not "deadlock"$, ($"deadlock"$,),
  ((false, false, false, false, false),),
  marked: range(5))

#readings()*/

== Reduced Temporal Grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | not A | A -> B \
  "Temporal" & quad & | & nxt A | alw A | A until B
$

=== Connective #ev

#align(center, definition-table(
  ($ev A$, $not alw not A$),
))

#align(center)["Not always not $A$" #h(0.4em) $<=>$ #h(0.4em) "sometimes $A$" #h(0.4em) $<=>$ #h(0.4em) "eventually $A$"]

#readings()

/*== Actual project grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | top | bot | not A | A -> B | A <-> B | A and B | A or B \
  "Temporal" & quad & | & nxt A | alw A | A until B
$

=== Connective #ev

#align(center, definition-table(
  ($ev A$, $not alw not A$),
))

#readings()*/


= Decision Procedure


== The problem with infinite interpretations

- Evaluating $sigma, 0 models ev p$ on an arbitrary $sigma$ requires:
  - ```agda (σ : Interpretation) -> (σ , 0 ⊨ ◇ p) ⊎ (σ , 0 ⊨ ¬ ◇ p)```
- A form of the Limited Principle of Omniscience (LPO)
- LPO can be neither proved nor refuted in Agda
- So no general way to check a countermodel $sigma$

#v(2em)

#example($ev p$, ($p$,),
  ((false, false, false, false, false, false, false),))

#readings()

== Lassos are the solution

*Lasso* = Stem + Loop

#let lasso-values = (
  (false, true, true, false, true),
  (false, false, true, true, false),
)

#align(center, lasso(($p$, $q$), lasso-values, loop: 2))

#align(center, infinite-word(($p$, $q$), unroll(lasso-values, loop: 2, len: 9),
  spans: ((2, 4), (5, 7), (8, none))))

#v(1em)

```agda 
Valid f = (lasso : Lasso) -> interpret lasso , 0 ⊨ f
decide : (Formula : f) -> Valid f ⊎ CounterLasso f
```



== Proof System

#grid(
  columns: (auto, auto),
  column-gutter: 2.5em,
  align: top,
  rule-table(title: [*Axioms*],
    ([(K#sym.square.stroked)], $der alw (A -> B) -> alw A -> alw B$),
    ([(K#sym.circle.stroked)], $der nxt (A -> B) -> nxt A -> nxt B$),
    ([(Exp)], $der alw A -> A and nxt A and nxt alw A$),
    ([(Ind)], $der alw (A -> nxt A) -> A -> alw A$),
    ([(Lin)], $der nxt not A <-> not nxt A$),
    ([(UExp)], $der A until B <-> B or (A and nxt (A until B))$),
    ([(UEv)], $der A until B -> not alw not B$),
  ),
  rule-table(title: [*Rules*], row-gutter: 0.25em,
    ([(MP)], prooftree(rule($der A -> B$, $der A$, $der B$))),
    ([(Gen)], prooftree(rule($der A$, $der alw A$))),
    ([(PC)], prooftree(rule([$A$ a tautology], $der A$))),
  ),
)

```agda ⊢-valid : {A : Formula} -> ⊢ A -> Valid A```

#readings()

== Propositional Tautology

// The skeleton's letters and the atoms they stand for, each boxed in its
// colour.
#let P = atom-box("alw-a", $p$)
#let Q = atom-box("nxt-bc", $q$)
#let C = atom-box("c", $c$)
#let BA = atom-box("alw-a", $alw a$)
#let NBC = atom-box("nxt-bc", $nxt (b or c)$)

#grid(
  columns: (1fr, auto),
  column-gutter: 2em,
  align: horizon,
  text(size: 1.1em, grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.3em,
    align: (right + horizon, left + horizon),
    text(fill: luma(110))[Tautology], $#P and #Q -> #P or #C$,
    text(fill: luma(110))[Substitute], [#atom-box("alw-a", $p := alw a$) #h(1.5em) #atom-box("nxt-bc", $q := nxt (b or c)$)],
    text(fill: luma(110))[Tautology], $#BA and #NBC -> #BA or #C$,
  )),
  // The rule as on the proof system slide.
  rule-table(([(PC)], prooftree(rule([$A$ a tautology], $der A$)))),
)

#readings()

// The formula the procedure is shown on, from here to the end of the section.
#let running = $alw ev p -> ev alw p$
// Its negation, which the procedure looks for a model of: the slides after
// the illustration work with it.
#let negated = $not (running)$

#example-slide(running)

== Example Illustration

#example-box(running)

// The left side, p infinitely often, above, at uneven gaps so that it does
// not read as a pattern; the right side, p from some point on for ever, below.
#example($alw ev p$, ($p$,),
  ((false, true, false, false, true, false, true),),
  marked: (1, 4, 6))

#v(1em)

#example($ev alw p$, ($p$,),
  ((false, false, true, true, true, true, true),),
  marked: (2, 3, 4, 5, 6))

#readings()

== Equivalent framings

#example-box(running)

- *Valid:* True for every lasso
  - #running not *valid*

- *Satisfiable:* True for some lasso
  - $negated$ *satisfiable*

#readings()

#example-slide(negated, caption: [Negated running example])

== Atoms

#example-box(negated)

#align(center, subformula-tree(atoms: true))

#readings()

== Lassos of Valuations

#example-box(negated)

// The start of a lasso satisfying the formula in the corner, p false and
// then true, with the rest not known yet.  Below it the same start with each
// position as a valuation of the five atoms, the values a model of the
// formula must have there.
// The rows are labelled by the atoms in their colours on the atoms slide,
// each box overhanging its row a little, so that neighbours stay apart; more
// below than above, where the tail of p reaches past the baseline.
#let row-atom(atom, body) = atom-box(atom, body, inset: (x: 0.4em),
  outset: (top: 0.08em, bottom: 0.38em))
#align(center, expanded-lasso(
  (row-atom("p", $p$), row-atom("bp", $alw p$), row-atom("bnp", $alw not p$),
   row-atom("bnbp", $alw not alw p$), row-atom("bnbnp", $alw not alw not p$)), (
    (false, true),
    (false, false),
    (false, false),
    (true, true),
    (true, true),
  ), loop: none))

#readings()

/*== States

#example-box(negated)

=== Atoms

#atom-row(($p$, $alw p$, $alw not p$, $alw not alw p$, $alw not alw not p$))

=== Idea

Each atom is either true or false at each time

All subformlas get determined by atoms

A *State* is a valuation 

#readings()*/

== States

#example-box(negated)

=== State Rules

#align(center, ruled-table(
  columns: 2,
  inset: (x: 0.6em, y: 0.4em),
  align: (right + horizon, left + horizon),
  [For each $alw A$], $alw A -> A$,
  [For each $A until B$], [$B -> A until B$ #h(1.5em) $A until B -> A or B$],
))

=== States

// The two states of the running example (the nodes of the state graph):
// the formula in the corner holds just where □ ¬ □ p and □ ¬ □ ¬ p do, and
// these force □ p and □ ¬ p false, so the states differ only in p.  Past the
// last rule, the value of the formula: true in each.  Shown again under the
// state graph.
#let states-table = truth-table(splits: (1, 6),
  ([], $p$, $alw p$, $alw not p$, $alw not alw p$, $alw not alw not p$, [Formula]),
  ($chi_1$, truth(true), truth(false), truth(false), truth(true), truth(true), truth(true)),
  ($chi_2$, truth(false), truth(false), truth(false), truth(true), truth(true), truth(true)),
)

#align(center, states-table)

#readings()

== State transitions

#example-box(negated)

// What a state demands of its successor, one atom at a time; an atom that
// matches no row is free in the successor.
#align(center, ruled-table(
  columns: 2,
  inset: (x: 1.5em, y: 0.5em),
  align: (left + horizon, left + horizon),
  table.header(text(fill: luma(110))[Now], text(fill: luma(110))[Next]),
  table.hline(stroke: 0.6pt + luma(160)),
  $nxt B$, $B$,
  $not nxt B$, $not B$,
  $alw A$, $alw A$,
  $not alw A, A$, $not alw A$,
  $A until B, not B$, $A until B$,
  $not (A until B), A$, $not (A until B)$,
))

#readings()

== State graph

#example-box(negated)

// Before the pause, so that both pages show it.
#readings()

// Three pages: the graph alone; then a run traced on it, starting in χ₁
// and staying there; then, the run still traced, the states table of the
// states slide under it.
// As large as on the fairness sets slide, so that the graph keeps its size.
#only(1, align(center, scale(150%, reflow: true, state-graph())))
#only("2-", align(center, scale(150%, reflow: true,
  state-graph(highlight: (("start", 1), ("loop", 1))))))

#uncover(3)[
  #v(1em)

  #align(center, states-table)
]

== Eventualities

#example-box(negated)

// One eventuality for each □ A and each A U B among the atoms: a promise
// that is open (pending) where the first column holds and kept (fulfilled)
// where the second does.  A fair loop meets each fairness set, not pending
// or fulfilled (for □ A, ¬ ¬ □ A ∨ ¬ A simplified), so an eventuality that
// is never pending asks nothing of it.
#align(center, ruled-table(
  columns: 4,
  inset: (x: 1.5em, y: 0.5em),
  align: (right + horizon, left + horizon, left + horizon, left + horizon),
  table.header([], text(fill: luma(110))[Pending], text(fill: luma(110))[Fulfilled],
    text(fill: luma(110))[Fairness set]),
  table.hline(stroke: 0.6pt + luma(160)),
  [For each $alw A$], $not alw A$, $not A$, $alw A or not A$,
  [For each $A until B$], $A until B$, $B$, $not (A until B) or B$,
))

#readings()

== Fairness sets

#example-box(negated)

// The state graph again, each state with a strip of one slot per fairness
// set, filled in the colour of the □ atom whose eventuality the set is for
// (as on the atoms slide) where the state is in it: green, for ¬ □ ¬ p, at
// χ₁ (p true); blue, for ¬ □ p, at χ₂; purple and amber, whose eventualities
// are never pending, at both.
// Two pages: the sets alone, then a run traced: in at χ₁, then the fair
// loop χ₁ → χ₂ → χ₁, which meets every set.
#let fairness-sets = (
  ((1,), "bnp"),
  ((2,), "bp"),
  ((1, 2), "bnbp"),
  ((1, 2), "bnbnp"),
)

// Before the pause, so that both pages show it.
#readings()

// Larger than on the state graph slide, so that the strips read.
#let fairness-graph(..args) = align(center,
  scale(150%, reflow: true, state-graph(sets: fairness-sets, ..args)))
#only(1, fairness-graph())
#only("2-", fairness-graph(highlight: (("start", 1), ("step", 1, 2), ("step", 2, 1))))

== The constructed lasso

#example-box(negated)

// The fair loop of the fairness sets slide read off as a lasso, in p alone:
// in at χ₁ (p true), then χ₂ (p false), then back to χ₁ for ever.  Below
// it the infinite word it describes, each round of the loop bracketed, as
// on the lassos slide.
#let constructed-lasso = ((true, false),)

#align(center, lasso(($p$,), constructed-lasso, loop: 0))

#align(center, infinite-word(($p$,), unroll(constructed-lasso, loop: 0, len: 9),
  spans: ((0, 1), (2, 3), (4, 5), (6, 7), (8, none))))

#readings()

/*== A graph problem

+ Construct graph
+ Identify fairness sets
+ Find fair circuit
+ Convert to lasso*/

== Elimination: finding a lasso

// The search on a state graph where it ends in a lasso, two pages per
// removal (the graph and its steps are in figures.typ): one frames in red
// the component it removes, the next fades it; the last page traces the
// lasso the remaining fair cycle gives.
#for k in range(elimination-pages(lasso-search-steps) + 1) {
  only(k + 1, align(center, scale(130%, reflow: true, lasso-search-graph(page: k))))
}

#readings()

== Characteristic formulas

#example-box(negated)

// The states of the states slide, and under them the formula each stands
// for: one literal per atom, the atom where the state makes it true and its
// negation where false, joined by ∧.
#align(center, states-table)

#v(1em)

#align(center, definition-table(
  ($chi_1$, $p and not alw p and not alw not p and alw not alw p and alw not alw not p$),
  ($chi_2$, $not p and not alw p and not alw not p and alw not alw p and alw not alw not p$),
))

#readings()

== Proof idea

#example-box(negated)

// Why the states are refuted: wherever the negation holds, the instant is
// one of them (by the state rules), so refuting them all refutes the
// negation, which proves the formula.
#align(center, ruled-table(
  columns: 1,
  inset: (x: 0.6em, y: 0.4em),
  align: left + horizon,
  $der negated -> chi_1 or chi_2$,
  $der not (chi_1 or chi_2)$,
  $der not negated$,
  $der running$,
))

#readings()

== Elimination: producing a derivation

// The search on a state graph where it removes everything (the graph and
// its steps are in figures.typ), two pages per removal: one frames in red
// the component it removes, the next fades it.  In the tab, what the
// derivation has reached on each page: no removed state ever occurs, and on
// a page that frames a component, in red, its refutation.
#for k in range(elimination-pages(elimination-steps)) {
  only(k + 1, {
    elimination-tab(page: k)
    align(center, scale(130%, reflow: true, elimination-graph(page: k)))
  })
}

#readings()

= Approach

// What a reviewer must trust: the obligations (Statement's record Statement)
// and how Main meets them (its definition of statement), read from the
// repository when the slides are compiled, with each file's length.
== A verified statement

#align(center, block(width: 94%, align(left, text(size: 0.9em)[
  #agda-source("LTL/Statement.agda", from: "record Statement")
  #v(0.8em)
  #agda-source("LTL/Main.agda", from: "statement :")
])))

== Review Tool

// The VS Code extension (tools/vscode-proof-map), in a screenshot taken by
// tools/vscode-proof-map/screenshots/run: in the explorer, each file's review
// progress (open count, ✓ all reviewed, ~ changed since review); in the
// editor, above each definition, whether it is reviewed; on the right, the
// tree under statement, focused on decide, and the reviews gone stale.
#align(center + horizon, image("review-vscode.png", width: 88%))

= Results

== Example: a proof

// What tools/show-proof prints for G p → F p, copied from the terminal.
#align(center + horizon, terminal("tools/show-proof \"G p → F p\"", ```
⊢ □ p ⇒ ◇ p

Size: 4 lines.

No state contains ¬ (□ p ⇒ ◇ p): it contradicts the state condition,
the propositional facts every state satisfies.  So the derivation below is
propositional: the state condition, and its consequence.

The state condition: what every state satisfies
1  PC Exp   □ p ⇒ p
2  PC Exp   □ ¬ p ⇒ ¬ p
3  PC 1, 2  (□ p ⇒ p) ∧ (□ ¬ p ⇒ ¬ p)    -- what every state satisfies

Conclusion
4  PC 3     □ p ⇒ ◇ p    -- no state contains ¬ (□ p ⇒ ◇ p): each was removed
```.text))

== Example: a countermodel

// What tools/show-proof prints for F p → G p, copied from the terminal.
#align(center + horizon, terminal("tools/show-proof \"F p → G p\"", ```
⊬ ◇ p ⇒ □ p

Countermodel: the formula is false at time 0.  Variables true at each time:
    0  {p}
    1  {}
then repeating forever:
    2  {}
  (back to time 2)
```.text))

// The history charts are drawn by tools/repo-history/plot.py into
// docs/history (rerun collect.py and plot.py to bring them up to date).
== Code size over time

#align(center + horizon, image("../history/code-size.svg", width: 90%))

== Edits

#align(center + horizon, image("../history/churn.svg", width: 90%))

// Each commit's own decide on the 46 formulas of Figure 11, stopped after
// 3 minutes (tools/repo-history/proofsizes.py).
== Derivation size over time

#align(center + horizon, image("../history/proof-sizes.svg", width: 90%))

== Decision runtime over time

#align(center + horizon, image("../history/speed.svg", width: 90%))

== Lasso length over time

#align(center + horizon, image("../history/lassos.svg", width: 90%))

= Conclusions

== References

#bibliography("refs.bib", style: "chicago-author-date", title: none)
