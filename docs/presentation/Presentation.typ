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

== Examples from beginning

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

#readings()

== Reduced Temporal Grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | not A | A -> B \
  "Temporal" & quad & | & nxt A | A until B
$

=== Connectives #ev #alw

#align(center, definition-table(
  ($ev A$, $top #until A$),
  ($alw A$, $not ev not A$),
))

#readings()

== Actual project grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | top | bot | not A | A -> B | A <-> B | A and B | A or B \
  "Temporal" & quad & | & nxt A | alw A | A until B
$

=== Abbreviation

#align(center, definition-table(
  ($ev A$, $not alw not A$),
))

#readings()


== The problem with infinite interpretations

- Consider $sigma, 0 models ev p$
- Deciding it for every $sigma$ requires procedure:
  - ```agda (σ : Interpretation) -> (σ , 0 ⊨ ◇ p) ⊎ (σ , 0 ⊨ ¬ ◇ p)```
- This is exactly the Limited Principle of Omniscience (LPO)
- LPO can be neither proved nor refuted in Agda

#v(2em)

#example($ev p$, ($p$,),
  ((false, false, false, false, false, false, false),))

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

#readings()

== Subformulas

#align(center, subformula-tree())

== Valuations

#align(center, grid(
  columns: 2,
  column-gutter: 3em,
  align: horizon,
  subformula-tree(atoms: true),
  valuation-table((
    ("a", $a$, true),
    ("b", $b$, false),
    ("c", $c$, false),
    ("alw-a", $alw a$, false),
    ("nxt-bc", $nxt (b or c)$, true),
  )),
))

== Propositional Tautology

#grid(
  columns: (1fr, auto),
  column-gutter: 2em,
  align: horizon,
  [
    $p and q -> p or c$ is a tautology

    If
    - $p = alw a$
    - $q = nxt (b or c)$
    Then

    $alw a and nxt (b or c) -> alw a or c$ is a tautology
  ],
  // The rule as on the proof system slide.
  rule-table(([(PC)], prooftree(rule([$A$ a tautology], $der A$)))),
)

= Approach

= Results

= Conclusions

== References

#bibliography("refs.bib", style: "chicago-author-date", title: none)
