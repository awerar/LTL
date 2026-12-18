#import "@preview/touying:0.8.0": *
#import themes.metropolis: *

#import "@preview/curryst:0.6.0": rule, prooftree

// The theme, colours, operators and repeated tables are in style.typ, the
// drawings in figures.typ; this file holds the slides' content.
#import "style.typ": *
#import "figures.typ": *
#import "charts.typ": code-size-chart, churn-chart, proof-sizes-chart, speed-chart, lasso-chart

#show: presentation.with(
  title: [A decision procedure for Linear Temporal Logic in Agda],
  subtitle: [A project for DAT085],
  author: [Alexander Wahlsten \ #text(size: 0.8em, fill: luma(110))[Supervisor: Thierry Coquand]],
  date: datetime.today(),
)

// The opening of the semantics slide: what an interpretation is, an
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

*Decision procedure:* Procedure that decides validity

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

    ```agda
    decide : (P : Formula)
          -> Valid P ⊎ Invalid P
    ```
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

== Project overview

- *Starting point*
  - An existing Agda LTL development (without #until)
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

== AI disclosure

This presentation has been created with AI aid

- AI has been used for:
  - Formatting & styling
  - Generating tables / figures
  - Examples

- AI has *not* been used for:
  - Structure
  - "Generate a presentation for me"


= Linear Temporal Logic (LTL)

== Propositional logic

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

/*== Reduced Propositional Grammar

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
))*/



#readings()

== Semantics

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

== Reduced temporal grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | top | bot | not A | A -> B | A and B | A or B | A <-> B \
  "Temporal" & quad & | & nxt A | alw A | A until B
$

=== Connective #ev

#align(center, definition-table(
  ($ev A$, $not alw not A$),
))

#align(center)["Not always not $A$" #h(0.4em) $<=>$ #h(0.4em) "sometimes $A$" #h(0.4em) $<=>$ #h(0.4em) "eventually $A$"]

#readings()

= Decision procedure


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
Valid P = (lasso : Lasso) -> interpret lasso , 0 ⊨ P
decide : (P : Formula) -> Valid P ⊎ CounterLasso P
⊢-valid : {P : Formula} -> ⊢ P -> Valid P
```



== Proof system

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
  // (PC) in substitution form: S with each formula A_i put for the variable p_i.
  rule-table(title: [*Rules*], row-gutter: 0.25em,
    ([(MP)], prooftree(rule($der A -> B$, $der A$, $der B$))),
    ([(Gen)], prooftree(rule($der A$, $der alw A$))),
    ([(PC)], prooftree(rule(
      [$models S$ #h(0.3em) #text(size: 0.8em, fill: luma(110))[($S$ propositional)]],
      $der S[A_1 slash p_1, ..., A_n slash p_n]$))),
  ),
)

#readings()

/*== Propositional Tautology

// The skeleton's letters and the atoms they stand for, each boxed.
#let P = atom-box($p$)
#let Q = atom-box($q$)
#let C = atom-box($c$)
#let BA = atom-box($alw a$)
#let NBC = atom-box($nxt (b or c)$)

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
    text(fill: luma(110))[Substitute], [#atom-box($p := alw a$) #h(1.5em) #atom-box($q := nxt (b or c)$)],
    text(fill: luma(110))[Tautology], $#BA and #NBC -> #BA or #C$,
  )),
  // The rule as on the proof system slide.
  rule-table(([(PC)], prooftree(rule([$A$ a tautology], $der A$)))),
)

#readings()*/

// The formula the procedure is shown on, from here to the end of the section.
#let running = $alw ev p -> ev alw p$
// Its negation, which the procedure looks for a model of: the slides after
// the illustration work with it.
#let negated = $not (running)$
// Each in the corner tab, with what holds of it.
#let running-box = example-box(running, word: [invalid])
#let negated-box = example-box(negated, word: [satisfiable])

#example-slide(running)

== Example illustration

#running-box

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

// The two questions are one: a formula is invalid exactly when its
// negation has a model, as the running example's is.
#align(center + horizon, text(size: 1.3em,
  $running #h(0.3em) #strong[invalid] quad <==> quad negated #h(0.3em) #strong[satisfiable]$))

== Atoms

#negated-box

#align(center, subformula-tree(atoms: true))

#readings()

== Lassos of valuations

#negated-box

// The start of a lasso satisfying the formula in the corner, p false and
// then true, with the rest not known yet.  Below it the same start with each
// position as a valuation of the five atoms, the values a model of the
// formula must have there.
#let atom-labels = ($p$, $alw p$, $alw not p$, $alw not alw p$, $alw not alw not p$)
#align(center, expanded-lasso(
  atom-labels, (
    (false, true),
    (false, false),
    (false, false),
    (true, true),
    (true, true),
  ), loop: none))

#readings()

/*== States

#negated-box

=== Atoms

#atom-row(($p$, $alw p$, $alw not p$, $alw not alw p$, $alw not alw not p$))

=== Idea

Each atom is either true or false at each time

All subformlas get determined by atoms

A *State* is a valuation 

#readings()*/

== States

#negated-box

// What makes a valuation a state.
// Laid out as the table of the state transitions slide, each row an
// implication read across.
#let state-rules = ruled-table(
  columns: 2,
  inset: (x: 1.5em, y: 0.4em),
  align: (left + horizon, left + horizon),
  table.header(text(fill: luma(110))[If], text(fill: luma(110))[Then]),
  table.hline(stroke: 0.6pt + luma(160)),
  $alw A$, $A$,
  $B$, $A until B$,
  $A until B$, $A or B$,
)

// The four instances of □ A ⇒ A over the atoms of the formula in the corner
// (there is no U in it), the formulas every state must make true, as
// triples for `valuation-sieve`: where atom i is true, atom j has value b.
#let sieve-rules = ((1, 0, true), (2, 0, false), (3, 1, false), (4, 2, false))

// The names of the 12 states, from their values: χ₁ and χ₂ the two the
// formula in the corner holds in, as on the state graph, and the rest
// numbered from left to right.
#let state-names = (
  TFFTT: 1, FFFTT: 2, FFFFF: 3, FFFFT: 4, FFFTF: 5, FFTFF: 6,
  FFTTF: 7, TFFFF: 8, TFFFT: 9, TFFTF: 10, TTFFF: 11, TTFFT: 12)

// Page by page: the 32 valuations; the one with □ p alone true marked, as
// one no model has (□ p but not p), until the removal; the rules; and last
// the valuations that break one removed at once, leaving the 12 states; then
// the two states that make the formula in the corner true (□ ¬ □ p and
// □ ¬ □ ¬ p true, so □ p and □ ¬ p false), χ₂ and χ₁ of the state graph,
// in green.  Each page holds everything, hidden until its turn, so that
// nothing moves.
#for page in range(1, 6) {
  let shown(from, body) = if page >= from { body } else { hide(body) }
  only(page, align(center, {
    v(1.5em)
    text(size: 0.7em, valuation-sieve(
      atom-labels,
      sieve-rules, removed: page >= 4,
      marked: if page >= 2 { ((false, true, false, false, false),) } else { () },
      names: state-names,
      chosen: if page >= 5 {
        ((false, false, false, true, true), (true, false, false, true, true))
      } else { () }))
    // Room under the boxes for the states' names.
    v(2.2em)
    shown(3, state-rules)
  }))
}

#readings()

== State transitions

#negated-box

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

== Full state graph

#negated-box

// All 12 states of the States slide, named there, and their steps.  A step
// keeps the bit of □ A wherever □ A or A holds (T2, T3), so □ ¬ □ p and
// □ ¬ □ ¬ p never change (their arguments ¬ □ p and ¬ □ ¬ p hold in every
// state where they are false), and the graph falls into four parts, one for
// each value of the two.  Every state steps to itself.  The part where both
// are true, χ₁ and χ₂, the only states the formula in the corner holds in,
// is the state graph of the next slide, and laid out as there.  Two pages:
// the whole graph; then the states not reachable from χ₁ or χ₂, a model's
// possible starts, rejected (faded), which leaves χ₁ and χ₂ alone.
#let full-graph(removed) = align(center + horizon, state-graph(removed: removed,
  places: (
    (5, 1), (6, 1),                         // χ₁ χ₂: □ ¬ □ p, □ ¬ □ ¬ p
    (1, 0), (6, 0), (0, 1), (3, 0), (2, 1), // χ₃ … χ₇
    (2, 0), (7, 0), (1, 1), (0, 0), (5, 0), // χ₈ … χ₁₂
  ),
  edges: (
    ..range(1, 13).map(i => (i, i)),
    (1, 2, (bend: 25deg)), (2, 1, (bend: 25deg)),
    (3, 8, (bend: 25deg)), (8, 3, (bend: 25deg)), (3, 11), (8, 6),
    (4, 9, (bend: 25deg)), (9, 4, (bend: 25deg)), (4, 12),
    (5, 10, (bend: 25deg)), (10, 5, (bend: 25deg)), (10, 7),
  ),
  spacing: (2.2em, 3em)))

#only(1, full-graph(()))
#only(2, full-graph(range(3, 13)))

#readings()

== State graph

#negated-box

// Before the pause, so that both pages show it.
#readings()

// Three pages: the graph alone; then a run traced on it, starting in χ₁
// and staying there, with a question mark (is it a model?); then the run in
// red and the question mark turned into a red cross (it is not: χ₁ has □ p
// false, yet p holds for ever), and the states' values under it.
// As large as on the fairness sets slide, so that the graph keeps its size.
#let chi1-run = (("start", 1), ("loop", 1))
// The graph in the middle of the slide and a mark centred in the space to
// its right, level with it: empty, then ? (orange), then a cross (red),
// two strokes about as tall as the ?.
#let graph-row(mark-colour, glyph, ..args) = grid(
  columns: (1fr, auto, 1fr), align: center + horizon,
  [], scale(150%, reflow: true, state-graph(..args)),
  text(size: 4.5em, weight: "bold", fill: mark-colour, glyph))
#only(1, graph-row(black, []))
#only(2, graph-row(accent, [?], highlight: chi1-run))
#let cross = {
  let stroke = (paint: removal-red, thickness: 0.13em, cap: "round")
  box(width: 0.55em, height: 0.55em, {
    place(line(start: (0%, 0%), end: (100%, 100%), stroke: stroke))
    place(line(start: (0%, 100%), end: (100%, 0%), stroke: stroke))
  })
}
#only("3-", graph-row(removal-red, cross, highlight: chi1-run, highlight-colour: removal-red))

// The two states, the nodes of the graph: the formula in the corner holds
// just where □ ¬ □ p and □ ¬ □ ¬ p do, and these force □ p and □ ¬ p false,
// so the states differ only in p.
#uncover(3)[
  #v(1em)

  #align(center, truth-table(splits: (1,),
    ([], $p$, $alw p$, $alw not p$, $alw not alw p$, $alw not alw not p$),
    ($chi_1$, truth(true), truth(false), truth(false), truth(true), truth(true)),
    ($chi_2$, truth(false), truth(false), truth(false), truth(true), truth(true)),
  ))
]

== Eventualities

#negated-box

=== Rules

// One eventuality for each □ A and each A U B among the atoms: a promise,
// open (pending) where the second column holds and kept (fulfilled) where
// the third does.
#align(center, ruled-table(
  columns: 3,
  inset: (x: 1.5em, y: 0.5em),
  align: (left + horizon, left + horizon, left + horizon),
  table.header(text(fill: luma(110))[Eventuality], text(fill: luma(110))[Promise],
    text(fill: luma(110))[Kept by]),
  table.hline(stroke: 0.6pt + luma(160)),
  $alw A$, $not alw A$, $not A$,
  $A until B$, $A until B$, $B$,
))

=== Fairness sets

- Each eventuality $e$ defines a *fairness set* $f_e$
- A state is in $f_e$ if $e$ is not promised or it is kept
- A *fair lasso* has a loop that hits each fairness set

#readings()

== A fair lasso

#negated-box

// The state graph again, each state with a strip of one slot per fairness
// set, filled in the set's colour where the state is in it: green, for ¬ □ ¬ p, at
// χ₁ (p true); blue, for ¬ □ p, at χ₂; purple and slate, whose eventualities
// are never pending, at both.
// Two pages: the sets alone, then a run traced: in at χ₁, then the fair
// loop χ₁ → χ₂ → χ₁, which meets every set.
#let fairness-sets = (
  ((1,), set-colours.green),
  ((2,), set-colours.blue),
  ((1, 2), set-colours.purple),
  ((1, 2), set-colours.slate),
)

// Before the pause, so that both pages show it.
#readings()

// Larger than on the state graph slide, so that the strips read.
#let fairness-graph(..args) = align(center,
  scale(150%, reflow: true, state-graph(sets: fairness-sets, ..args)))
#only(1, fairness-graph())
#only("2-", fairness-graph(highlight: (("start", 1), ("step", 1, 2), ("step", 2, 1))))

== The constructed lasso

#negated-box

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

// The search on a state graph where it ends in a lasso (the graph and its
// steps are in figures.typ): the graph, then its strongly connected
// components framed, then two pages per removal: one frames in red the
// component it removes, the next fades it; then the cycle left, which is
// fair, framed in green; and last the lasso it gives traced.
#let search-pages = elimination-pages(lasso-search-steps)
#let search-page(k) = if k == 1 {
  lasso-search-graph(page: 0, components: true)
} else if k == search-pages + 1 {
  lasso-search-graph(page: search-pages - 1, fair: true)
} else {
  lasso-search-graph(page: if k > search-pages { k - 2 } else { calc.max(k - 1, 0) })
}
#for k in range(search-pages + 3) {
  only(k + 1, align(center, scale(130%, reflow: true, search-page(k))))
}

#readings()

== Proof idea

#example-box($not P$, word: [unsatisfiable])

// Why the states are refuted, for any formula P with states χ₁ … χₙ:
// wherever ¬ P holds, the instant is one of them (by the state rules), so
// refuting them all refutes ¬ P, which proves P.
#align(center, ruled-table(
  columns: 1,
  inset: (x: 0.6em, y: 0.4em),
  align: left + horizon,
  $der not P -> chi_1 or dots.h or chi_n$,
  $der not (chi_1 or dots.h or chi_n)$,
  $der not not P$,
  $der P$,
))

#readings()

== Elimination: producing a derivation

// The search on a state graph where it removes everything (the graph and
// its steps are in figures.typ): the graph, then its strongly connected
// components framed, then two pages per removal: one frames in red the
// component it removes, the next fades it.  In the tab, what the derivation
// has reached on each page: no removed state ever occurs, and on a page
// that frames a component, in red, its refutation.
#for k in range(elimination-pages(elimination-steps) + 1) {
  only(k + 1, if k == 1 {
    align(center, scale(130%, reflow: true, elimination-graph(page: 0, components: true)))
  } else {
    let page = calc.max(k - 1, 0)
    elimination-tab(page: page)
    align(center, scale(130%, reflow: true, elimination-graph(page: page)))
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

== Review tool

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

// The history charts are drawn by charts.typ from the tables
// tools/repo-history/plot.py writes (rerun collect.py and plot.py to bring
// them up to date).
== Code size over time

#align(center + horizon, code-size-chart())

/*== Edits over time

#align(center + horizon, churn-chart())*/

== Decision runtime over time

#align(center + horizon, speed-chart())

// Each commit's own decide on the 46 formulas of Figure 11, stopped after
// 3 minutes (tools/repo-history/proofsizes.py).
== Derivation size over time

#align(center + horizon, proof-sizes-chart())
== Lasso length over time

#align(center + horizon, lasso-chart())

= Conclusions

/*== Repository improvements

- Simpler
- Faster
- Shorter derivations
- Shorter lassos
- More features*/

== Using AI well is hard

- Who makes decisions?
- The illusion of understanding

== AI tips

- Identify what needs to be trusted
  - Manually check critical definitions
- Understanding is still important
  - Question!
  - Some friction is required
- AI is great at making tools

== References

#bibliography("refs.bib", style: "chicago-author-date", title: none)

#focus-slide[#text(size: 2em)[Thanks for listening!]]
