// The look of the talk: the theme and its settings, the colours, the
// temporal operators, and the tables and overlays the slides repeat.
// Presentation.typ applies `presentation` once and then holds only content.

#import "@preview/touying:0.8.0": *
#import themes.metropolis: *

#import "@preview/numbly:0.1.0": numbly

#import "@preview/codly:1.3.0": codly, codly-init, local as codly-local

#import "agda/agda.typ": agda

// Metropolis' primary colour, used for every highlight.
#let accent = rgb("#eb811b")

#let alw = math.class("unary", sym.square.stroked)
#let ev  = math.class("unary", sym.diamond.stroked)
#let nxt = math.class("unary", sym.circle.stroked)
#let der = math.class("binary", sym.tack.r)
#let until = math.class("binary", math.sans("U"))

// ```agda blocks in Agda's colours; refl and ≡ come from outside the blocks.
#let agda-colours = agda.with(definitions: ("_≡_",), constructors: ("refl",))

#let codly-plain = codly(
  stroke: 0.5pt + luma(200),
  number-format: n => text(fill: luma(160), str(n)),
  display-icon: false,
  display-name: false,
)

// The metropolis theme with the talk's settings; `info` (title, subtitle,
// author, date) goes to config-info.  Use: #show: presentation.with(...)
#let presentation(..info, body) = {
  show: metropolis-theme.with(
    aspect-ratio: "16-9",
    footer: self => self.info.institution,
    config-common(preamble: codly-plain),
    config-info(..info),
  )

  set heading(numbering: numbly("{1}.", default: "1.1"))

  // Code blocks framed by codly (its settings are in the theme's preamble),
  // a little smaller than the text.
  show: codly-init
  show raw.where(block: true): set text(size: 0.9em)

  // After codly-init, so that its colours reach the lines codly lays out.
  show: agda-colours

  body
}

// A code block without line numbers.  codly's local rule takes the block
// before the Agda colouring does, so the colouring is applied again inside.
#let unnumbered(body) = codly-local(number-format: none)[
  #show: agda-colours
  #body
]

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

// The talk's title with one part highlighted in metropolis' primary colour
// and the rest faded: focus is "procedure", "logic", "temporal", "ltl" or
// "agda".  "logic" lights Logic, "temporal" Temporal Logic, and "ltl" all of
// Linear Temporal Logic, so the three build the name up word by word.
// It floats to the top of the slide, above the slide's other content, which
// metropolis centres vertically in the space left.
#let title-focus(focus) = {
  let part(keys, body) = if focus in keys {
    text(fill: accent, weight: "bold", body)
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

// A table between two thin rules, without other lines.
#let ruled-table(..args) = {
  let rule = table.hline(stroke: 0.6pt + luma(160))
  table(stroke: none, ..args.named(), rule, ..args.pos(), rule)
}

// Each pair (symbol, reading) as a row: what a connective means.
#let reading-table(..pairs) = ruled-table(
  columns: 2,
  inset: (x: 0.8em, y: 0.45em),
  align: (right + horizon, left + horizon),
  ..pairs.pos().flatten(),
)

// Each pair (A, B) as a row A := B: connectives defined from others.
#let definition-table(..pairs) = ruled-table(
  columns: 3,
  inset: (x: 0.6em, y: 0.45em),
  align: (right + horizon, center + horizon, left + horizon),
  ..pairs.pos().map(((a, b)) => (a, $:=$, b)).flatten(),
)

// A truth table: `header` names the columns, each of `rows` lists one row's
// cells, and the row `highlight` (counted from 0) is tinted in the accent.
#let truth-table(header, ..rows, highlight: none) = table(
  columns: header.len(),
  stroke: none,
  inset: (x: 0.9em, y: 0.45em),
  align: center,
  fill: (_, y) => if highlight != none and y == highlight + 1 { accent.transparentize(80%) },
  table.header(..header),
  table.hline(),
  ..rows.pos().flatten(),
  table.hline(),
)

// Labelled axioms or rules, each pair (label, statement) a row.  With a
// `title`, the rows sit under it between rules; without, they stand bare.
#let rule-table(title: none, row-gutter: none, ..rows) = {
  let body = rows.pos().flatten()
  table(
    columns: 2,
    stroke: none,
    inset: (x: 0.6em, y: 0.5em),
    align: horizon + left,
    ..if row-gutter != none { (row-gutter: row-gutter) },
    ..if title == none { body } else {
      (table.header(title, []), table.hline(), ..body, table.hline())
    },
  )
}
