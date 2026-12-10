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

// The talk's title with one part highlighted in metropolis' primary colour
// and the rest faded: focus is "procedure", "ltl" or "agda".
#let title-focus(focus) = {
  let part(key, body) = if key == focus {
    text(fill: rgb("#eb811b"), weight: "bold", body)
  } else { body }
  align(center, text(size: 1.4em, fill: luma(175))[
    A #part("procedure")[decision procedure] for
    #part("ltl")[Linear Temporal Logic] in #part("agda")[Agda]
  ])
}

// Codly kept plain: thin border, grey line numbers, no stripes, no
// language badge.  Set in the theme's preamble, since a bare #codly(..)
// before the first slide would become an empty slide of its own.
#let codly-plain = codly(
  zebra-fill: none,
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

== What is Linear Temporal Logic?

#title-focus("ltl")

== What is a decision procedure?

#title-focus("procedure")

== AI Disclosure

This presentation has been created with AI aid

- AI has been used for:
  - Formatting & styling
  - Generating tables / figures
  - Examples
  - Typst code

- AI has *not* been used for:
  - Structure
  - Content
  - "Generate a presentation for me"


= Linear Temporal Logic (LTL)




== What is 

a

== LTL Formulas

$
  A, B class("relation", "::=") p | top | bot | not A | A => B | A and B | A or B | nxt A | alw A | A until B
$

#v(1em)

*Abbreviations*
$
  A <=> B & := (A => B) and (B => A) \
  ev A    & := not alw not A
$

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