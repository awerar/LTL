#import "@preview/touying:0.8.0": *
#import themes.metropolis: *

#import "@preview/curryst:0.6.0": rule, prooftree, rule-set

#import "@preview/numbly:0.1.0": numbly

#import "@preview/codly:1.3.0": codly, codly-init

#import "agda/agda.typ": agda

#let alw = math.class("unary", sym.square.stroked)
#let ev  = math.class("unary", sym.diamond.stroked)
#let nxt = math.class("unary", sym.circle.stroked)
#let der = math.class("binary", sym.tack.r)
#let until = math.class("binary", math.sans("U"))

// How the temporal operators read, as one line pinned to the bottom of the
// slide, down in the footer's band: put #readings() anywhere on a slide.
#let readings() = {
  let pairs = (
    ($nxt A$, [_next_ $A$]),
    ($alw A$, [_always_ $A$]),
    ($ev A$, [_eventually_ $A$]),
    ($A until B$, [$A$ _until_ $B$]),
  )
  // The pairs spread over 80% of the width, a dash between an operator and
  // its reading.
  let sep = h(1fr)
  place(bottom + center, dy: 1em, box(width: 80%, text(size: 0.8em, fill: luma(110),
    pairs.map(((f, r)) => [#f #h(0.3em) #text(fill: luma(170))[—] #h(0.3em) #r]).join(sep))))
}

// An infinite word: one box per time step holding the truth value of each
// variable, joined by arrows and trailing off in an ellipsis.  `values`
// gives, per variable, its values at steps 0, 1, ….
#let infinite-word(vars, values) = {
  let cell = (inset: (x: 0.55em, y: 0.35em))
  let column(body) = stack(dir: ttb, ..body.map(b => box(..cell, b)))
  let state(i) = box(stroke: 0.6pt + luma(140), radius: 4pt,
    column(values.map(v => if v.at(i) { [T] } else { text(fill: luma(150))[F] })))
  let arrow = text(fill: luma(120), sym.arrow.r)
  let n = values.at(0).len()
  grid(
    columns: 2 * n + 2,
    align: center + horizon,
    column-gutter: 0.45em,
    row-gutter: 0.3em,
    [], ..range(n).map(i => (text(size: 0.75em, fill: luma(120))[#i], [])).flatten(), [],
    column(vars),
    ..range(n).map(i => (state(i), arrow)).flatten(),
    text(fill: luma(120))[$dots.c$],
  )
}

// The talk's title with one part highlighted in metropolis' primary colour
// and the rest faded: focus is "procedure", "logic", "temporal", "ltl" or
// "agda".  "logic" lights Logic, "temporal" Temporal Logic, and "ltl" all of
// Linear Temporal Logic, so the three build the name up word by word.
// It floats to the top of the slide, above the slide's other content, which
// metropolis centres vertically in the space left.
#let title-focus(focus) = {
  let part(keys, body) = if focus in keys {
    text(fill: rgb("#eb811b"), weight: "bold", body)
  } else { body }
  place(top + center, float: true, clearance: 1em,
    text(size: 1.4em, fill: luma(175))[
      A #part(("procedure",))[decision procedure] for
      #part(("ltl",))[Linear]
      #part(("temporal", "ltl"))[Temporal]
      #part(("logic", "temporal", "ltl"))[Logic]
      in #part(("agda",))[Agda]
    ])
}

#let codly-plain = codly(
  stroke: 0.5pt + luma(200),
  number-format: n => text(fill: luma(160), str(n)),
  display-icon: false,
  display-name: false,
)

#show: metropolis-theme.with(
  aspect-ratio: "16-9",
  footer: self => self.info.institution,
  config-common(preamble: codly-plain),
  config-info(
    title: [A decision procedure for Linear Temporal Logic in Agda],
    //subtitle: [Subtitle],
    author: [Alexander Wahlsten],
    date: datetime.today(),
  ),
)

#set heading(numbering: numbly("{1}.", default: "1.1"))

// Code blocks framed by codly (its settings are in the theme's preamble),
// a little smaller than the text.
#show: codly-init
#show raw.where(block: true): set text(size: 0.9em)

// ```agda blocks in Agda's colours; refl and ≡ come from outside the blocks.
// After codly-init, so that its colours reach the lines codly lays out.
#show: agda.with(definitions: ("_≡_",), constructors: ("refl",))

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
  ],
  text()[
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

== What is Propositional Logic?

#title-focus("logic")

#grid(
  columns: (1fr, auto),
  align: top,
  gutter: 2cm,
  [
    - Variables: $a, b, c, p, q$ ...
    - Connectives: $not, and, or, ->, <->$
    - Formulas: $(not a), (a or b), (a -> b -> c)$
    - Semantics:
      - T / F assigment to each variable
      - Evaluation by truth table
    /*- Tautology: $a and b -> a$
    - Proof system: $der a and b -> a$*/
  ],
  table(
    columns: 3,
    stroke: none,
    inset: (x: 0.9em, y: 0.45em),
    align: center,
    table.header($a$, $b$, $a or b$),
    table.hline(),
    [T], [T], [T],
    [T], [F], [T],
    [F], [T], [T],
    [F], [F], [F],
    table.hline(),
  ),
)


== What is Linear Temporal Logic?

#title-focus("ltl")

- Temporal extension of propositional logic
- New connectives: $alw, ev, nxt, until$
- Useful for computer science
- Examples @benari[p. 231]:
  - "If a request is made to print a file, eventually the file will be printed." \
    #h(1.5em) $alw ("request" => ev "printed")$
  - "The operating system will never deadlock." \
    #h(1.5em) $alw not "deadlock"$

== What is a decision procedure?

#title-focus("procedure")

*Validity:* Every interpretation evaluates to true

*Satisfiability:* Some interpretation evaluates to true

*Decision Procedure:* Procedure that decides validity

```agda decide : (Q : Formula) -> ⊢ Q ⊎ Countermodel Q```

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

== Formulas

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | top | bot | not A | A => B | A and B | A or B | A <=> B \
  "Temporal" & quad & | & nxt A | alw A | ev A | A until B
$

=== Reading a temporal formula

#align(center, table(
  columns: 2,
  stroke: none,
  inset: (x: 0.8em, y: 0.45em),
  align: (right + horizon, left + horizon),
  table.hline(stroke: 0.6pt + luma(160)),
  $nxt A$, [$A$ is true at the _next_ step],
  $alw A$, [$A$ is _always_ true],
  $ev A$, [$A$ is _eventually_ true],
  $A until B$, [$B$ is eventually true, and $A$ is true _until_ then],
  table.hline(stroke: 0.6pt + luma(160)),
))


#readings()

== Semantics

An *Interpretation* $sigma(i, x)$ is an assigment of truth values to variables at each time

#v(1em)

#align(center, infinite-word(
  ($p$, $q$),
  (
    (true, false, false, true, true, false, true, true),
    (false, false, true, true, false, true, false, true),
  ),
))

#pause

#v(1em)

#align(center)[
  $
    sigma, i models p & quad <==> quad sigma(i,p) = "T" \
    sigma, i models nxt A & quad <==> quad sigma, i + 1 models A \
    sigma, i models alw A & quad <==> quad forall k >= i. thin sigma, k models A \
    sigma, i models A until B & quad <==> quad exists k >= i. thin sigma, k models B and (forall j. thin i <= j < k -> sigma, j models A)
  $
  #text(size: 0.8em, fill: luma(120))[$not, and, or, =>$: as in propositional logic, at step $i$]
]

#readings()

== Proof System

#[
  #set table(stroke: none, inset: (x: 0.6em, y: 0.5em), align: horizon + left)

  #grid(
    columns: (auto, auto),
    column-gutter: 2.5em,
    align: top,
    table(
      columns: 2,
      table.header[*Axioms*][],
      table.hline(),
      [(K#sym.square.stroked)], $der alw (A => B) => alw A => alw B$,
      [(K#sym.circle.stroked)], $der nxt (A => B) => nxt A => nxt B$,
      [(Exp)], $der alw A => A and nxt A and nxt alw A$,
      [(Ind)], $der alw (A => nxt A) => A => alw A$,
      [(Lin)], $der nxt not A <=> not nxt A$,
      [(UExp)], $der A until B <=> B or (A and nxt (A until B))$,
      [(UEv)], $der A until B => not alw not B$,
      table.hline(),
    ),
    table(
      columns: 2,
      table.header[*Rules*][],
      table.hline(),
      row-gutter: 0.25em,
      [(MP)], prooftree(rule($der A => B$, $der A$, $der B$)),
      [(Gen)], prooftree(rule($der A$, $der alw A$)),
      [(PC)], prooftree(rule([$A$ a tautology], $der A$)),
      table.hline(),
    ),
  )
]

== Subformulas

= Approach

= Results

= Conclusions

== References

#bibliography("refs.bib", style: "chicago-author-date", title: none)
