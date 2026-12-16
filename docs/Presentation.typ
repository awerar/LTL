#import "@preview/touying:0.8.0": *
#import themes.metropolis: *

#import "@preview/curryst:0.6.0": rule, prooftree, rule-set

#import "@preview/numbly:0.1.0": numbly

#import "@preview/codly:1.3.0": codly, codly-init, local as codly-local

#import "@preview/fletcher:0.6.0": diagram, node, edge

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
  place(bottom + center, dy: 0.5em, box(width: 80%, text(size: 0.8em, fill: luma(110),
    pairs.map(((f, r)) => [#f #h(0.3em) #text(fill: luma(170))[—] #h(0.3em) #r]).join(sep))))
}

// An infinite word: one box per time step holding the truth value of each
// variable, joined by arrows and trailing off in an ellipsis.  `values`
// gives, per variable, its values at steps 0, 1, …; the steps listed in
// `marked` are outlined in the accent colour.  Each of `spans`, a pair
// (from, to), is a bracket in the accent colour under steps from to to; a
// `to` of none runs the bracket on, open, under the ellipsis.
#let infinite-word(vars, values, marked: (), spans: ()) = {
  let cell = (inset: (x: 0.55em, y: 0.35em))
  let column(body) = stack(dir: ttb, ..body.map(b => box(..cell, b)))
  let outline(i) = if i in marked { 1.4pt + rgb("#eb811b") } else { 0.6pt + luma(140) }
  let state(i) = box(stroke: outline(i), radius: 4pt,
    column(values.map(v => if v.at(i) { [T] } else { text(fill: luma(150))[F] })))
  let arrow = text(fill: luma(120), sym.arrow.r)
  let n = values.at(0).len()
  // Step i sits in grid column 2i + 1, the ellipsis in column 2n + 1.
  let bracket((from, to)) = {
    let line = 1.4pt + rgb("#eb811b")
    let last = if to == none { 2 * n + 1 } else { 2 * to + 1 }
    grid.cell(x: 2 * from + 1, y: 2, colspan: last - 2 * from, pad(x: 0.15em,
      box(width: 100%, height: 0.4em,
        stroke: (left: line, bottom: line, right: if to == none { none } else { line }))))
  }
  grid(
    columns: 2 * n + 2,
    align: center + horizon,
    column-gutter: 0.45em,
    row-gutter: 0.3em,
    [], ..range(n).map(i => (text(size: 0.75em, fill: luma(120))[#i], [])).flatten(), [],
    column(vars),
    ..range(n).map(i => (state(i), arrow)).flatten(),
    text(fill: luma(120))[$dots.c$],
    ..spans.map(bracket),
  )
}

// A propositional interpretation: one box, like a step of an infinite word,
// holding the truth value of each variable, labelled σ.
#let interpretation(vars, values) = {
  let cell = (inset: (x: 0.55em, y: 0.35em))
  let column(body) = stack(dir: ttb, ..body.map(b => box(..cell, b)))
  grid(
    columns: 3,
    align: center + horizon,
    column-gutter: 0.45em,
    text(fill: luma(120))[$sigma$ :],
    column(vars),
    box(stroke: 0.6pt + luma(140), radius: 4pt,
      column(values.map(v => if v { [T] } else { text(fill: luma(150))[F] }))),
  )
}

// A lasso: finitely many states, the last stepping back to state `loop`,
// so that it describes the infinite word that runs the stem once and then
// the loop forever.  Drawn like `infinite-word`, the states as boxes of
// truth values, with an arrow from the last state back to the loop's start.
#let lasso(vars, values, loop: 0) = {
  let grey = luma(120)
  let n = values.at(0).len()
  let cell = (inset: (x: 0.55em, y: 0.35em))
  let column(body) = stack(dir: ttb, ..body.map(b => box(..cell, b)))
  let state(i) = column(values.map(v => if v.at(i) { [T] } else { text(fill: luma(150))[F] }))
  diagram(
    spacing: (1.6em, 1em),
    node-inset: 0pt,
    node-corner-radius: 4pt,
    edge-stroke: 1pt + grey,
    node((-1, 0), column(vars), stroke: none),
    ..range(n).map(i => node((i, 0), state(i), name: label("s" + str(i)),
      stroke: 0.6pt + luma(140))),
    // Step numbers above the states.
    ..range(n).map(i => node((i, -0.75), text(size: 0.75em, fill: grey)[#i],
      stroke: none)),
    ..range(n - 1).map(i => edge(label("s" + str(i)), label("s" + str(i + 1)), "-|>")),
    // The step back, under the loop's states.
    edge(label("s" + str(n - 1) + ".south"), (n - 1, 0.9), (loop, 0.9),
      label("s" + str(loop) + ".south"), "-|>", corner-radius: 6pt,
      label: text(size: 0.75em, fill: grey)[loop], label-side: left),
  )
}

// The first `len` steps of the infinite word a lasso describes, as values
// for `infinite-word`: step j is state j in the stem, and past the end it
// goes round the loop again from state `loop`.
#let unroll(values, loop: 0, len: 9) = {
  let n = values.at(0).len()
  let at(j) = if j < n { j } else { loop + calc.rem(j - loop, n - loop) }
  values.map(v => range(len).map(j => v.at(at(j))))
}

// A worked example: the judgement σ, 0 ⊨ A and an interpretation σ making
// it true, the steps that matter marked.
#let example(formula, vars, values, marked: ()) = {
  align(center, $sigma, 0 models formula$)
  v(0.2em)
  align(center, infinite-word(vars, values, marked: marked))
}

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

// A decision procedure as a flow: a formula goes in, and either a derivation
// (the formula is valid) or a countermodel (it is not) comes out.  Only the
// procedure is boxed; its two outcomes share a trunk and fork at right angles.
#let decision-figure() = {
  let accent = rgb("#eb811b")
  let grey = luma(120)
  let label(body) = text(size: 0.75em, fill: grey, body)
  diagram(
    spacing: (1em, 0em),
    node-inset: 0.5em,
    edge-stroke: 1pt + grey,
    edge-corner-radius: 6pt,
    node((-1, 0), [Formula], name: <in>),
    node((1, 0), text(fill: accent, weight: "bold")[Decision procedure],
      stroke: 1.4pt + accent, corner-radius: 4pt, name: <dp>),
    // Empty nodes that only widen columns: column 0 holds the input arrow,
    // the fork sits in column 2, and the branches run through column 3,
    // where their labels go.
    node((0, 0), [], width: 1.5em),
    node((2, 0), [], width: 1em),
    node((3, 0), [], width: 3.5em),
    // The outcomes start level, at their arrows' tips.
    node((4, -1), align(left)[Derivation], width: 7em, name: <yes>),
    node((4, 1), align(left)[Countermodel], width: 7em, name: <no>),
    edge(<in>, <dp>, "-|>"),
    edge(<dp.east>, (2, 0), (2, -1), <yes.west>, "-|>",
      label: label[valid], label-pos: 75%, label-side: right),
    edge(<dp.east>, (2, 0), (2, 1), <no.west>, "-|>",
      label: label[not valid], label-pos: 75%, label-side: left),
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
    subtitle: [A project for DAT085],
    author: [Alexander Wahlsten \ #text(size: 0.8em, fill: luma(110))[Supervisor: Thierry Coquand]],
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

    // Without line numbers.  codly's local rule takes the block before the
    // Agda colouring does, so the colouring is applied again inside it.
    #codly-local(number-format: none)[
      #show: agda.with(definitions: ("_≡_",), constructors: ("refl",))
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
    table(
      columns: 3,
      stroke: none,
      inset: (x: 0.9em, y: 0.45em),
      align: center,
      fill: (_, y) => if y == 2 { rgb("#eb811b").transparentize(80%) },
      table.header($a$, $b$, $a or b$),
      table.hline(),
      [T], [T], [T],
      [T], [F], [T],
      [F], [T], [T],
      [F], [F], [F],
      table.hline(),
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

== Reduced Propositional Grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | not A | A -> B \
  "Temporal" & quad & | & nxt A | alw A | ev A | A until B
$

=== Other connectives

#align(center, table(
  columns: 3,
  stroke: none,
  inset: (x: 0.6em, y: 0.45em),
  align: (right + horizon, center + horizon, left + horizon),
  table.hline(stroke: 0.6pt + luma(160)),
  $top$, $:=$, $p -> p$,
  $bot$, $:=$, $not top$,
  $A or B$, $:=$, $not A -> B$,
  $A and B$, $:=$, $not (A -> not B)$,
  $A <-> B$, $:=$, $(A -> B) and (B -> A)$,
  table.hline(stroke: 0.6pt + luma(160)),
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

#align(center, table(
  columns: 3,
  stroke: none,
  inset: (x: 0.6em, y: 0.45em),
  align: (right + horizon, center + horizon, left + horizon),
  table.hline(stroke: 0.6pt + luma(160)),
  $ev A$, $:=$, $top #until A$,
  $alw A$, $:=$, $not ev not A$,
  table.hline(stroke: 0.6pt + luma(160)),
))

#readings()

== Actual project grammar

=== Grammar

$
  "Propositional" & quad & A, B class("relation", "::=") & p | top | bot | not A | A -> B | A <-> B | A and B | A or B \
  "Temporal" & quad & | & nxt A | alw A | A until B
$

=== Abbreviation

#align(center, table(
  columns: 3,
  stroke: none,
  inset: (x: 0.6em, y: 0.45em),
  align: (right + horizon, center + horizon, left + horizon),
  table.hline(stroke: 0.6pt + luma(160)),
  $ev A$, $:=$, $not alw not A$,
  table.hline(stroke: 0.6pt + luma(160)),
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
      [(K#sym.square.stroked)], $der alw (A -> B) -> alw A -> alw B$,
      [(K#sym.circle.stroked)], $der nxt (A -> B) -> nxt A -> nxt B$,
      [(Exp)], $der alw A -> A and nxt A and nxt alw A$,
      [(Ind)], $der alw (A -> nxt A) -> A -> alw A$,
      [(Lin)], $der nxt not A <-> not nxt A$,
      [(UExp)], $der A until B <-> B or (A and nxt (A until B))$,
      [(UEv)], $der A until B -> not alw not B$,
      table.hline(),
    ),
    table(
      columns: 2,
      table.header[*Rules*][],
      table.hline(),
      row-gutter: 0.25em,
      [(MP)], prooftree(rule($der A -> B$, $der A$, $der B$)),
      [(Gen)], prooftree(rule($der A$, $der alw A$)),
      [(PC)], prooftree(rule([$A$ a tautology], $der A$)),
      table.hline(),
    ),
  )
]

#readings()

== Subformulas

// The atoms of the subformula example, each with its own colour: hues
// spread round the wheel, so that neighbours in the tree stay apart.
#let atom-colours = (
  a: rgb("#d62728"), b: rgb("#2ca02c"), c: rgb("#b03fb0"),
  alw-a: rgb("#1f5fd6"), nxt-bc: rgb("#e6a100"),
)
#let atom-stroke(atom) = 1.8pt + atom-colours.at(atom)
#let atom-fill(atom) = atom-colours.at(atom).transparentize(80%)

// The syntax tree of a short propositional tautology whose atoms are
// temporal formulas: each node is a subformula, the root the formula.
// With atoms: true, each atom (a variable or a formula under ○, □ or U) is
// boxed in its own colour, the same at each of its occurrences.
// Nodes are placed at fixed lengths (y grows upwards) rather than in
// fletcher's grid, whose columns would widen to the root's width.
#let subformula-tree(atoms: false) = {
  let grey = luma(120)
  let sf(pos, name, body, atom: none) = {
    let coloured = atoms and atom != none
    node(pos, body, name: name, shape: rect, corner-radius: 4pt,
      stroke: if coloured { atom-stroke(atom) } else { 0.6pt + luma(140) },
      fill: if coloured { atom-fill(atom) } else { none })
  }
  diagram(
    node-inset: 0.45em,
    edge-stroke: 1pt + grey,
    sf((8.6em, 0em), <imp>, $alw a and nxt (b or c) -> alw a or c$),
    sf((3.1em, -3em), <and>, $alw a and nxt (b or c)$),
    sf((14.2em, -3em), <or>, $alw a or c$),
    sf((0em, -6em), <b1>, $alw a$, atom: "alw-a"),
    sf((6.2em, -6em), <x>, $nxt (b or c)$, atom: "nxt-bc"),
    sf((12.5em, -6em), <b2>, $alw a$, atom: "alw-a"),
    sf((15.8em, -6em), <c>, $c$, atom: "c"),
    sf((0em, -9em), <a1>, $a$, atom: "a"),
    sf((6.2em, -9em), <bc>, $b or c$),
    sf((12.5em, -9em), <a2>, $a$, atom: "a"),
    sf((4.8em, -12em), <b>, $b$, atom: "b"),
    sf((7.7em, -12em), <c2>, $c$, atom: "c"),
    edge(<imp>, <and>), edge(<imp>, <or>),
    edge(<and>, <b1>), edge(<and>, <x>),
    edge(<or>, <b2>), edge(<or>, <c>),
    edge(<b1>, <a1>),
    edge(<x>, <bc>),
    edge(<bc>, <b>), edge(<bc>, <c2>),
    edge(<b2>, <a2>),
  )
}

#align(center, subformula-tree())

== Valuations

// A valuation: a truth value for each atom, the atom boxed as in the tree.
#let valuation-table(values) = {
  let cell(atom, body) = box(body, inset: (x: 0.45em, y: 0.35em), radius: 4pt,
    stroke: atom-stroke(atom), fill: atom-fill(atom))
  let value(v) = if v { [T] } else { text(fill: luma(150))[F] }
  table(
    columns: 2,
    stroke: none,
    inset: (x: 0.8em, y: 0.3em),
    align: center + horizon,
    table.header[*Atom*][*Value*],
    table.hline(stroke: 0.6pt + luma(160)),
    ..values.map(((atom, body, v)) => (cell(atom, body), value(v))).flatten(),
    table.hline(stroke: 0.6pt + luma(160)),
  )
}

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
  table(
    columns: 2,
    stroke: none,
    inset: (x: 0.6em, y: 0.5em),
    align: horizon + left,
    [(PC)], prooftree(rule([$A$ a tautology], $der A$)),
  ),
)

= Approach

= Results

= Conclusions

== References

#bibliography("refs.bib", style: "chicago-author-date", title: none)
