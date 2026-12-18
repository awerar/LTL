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

// ```agda blocks in Agda's colours.  The names the slides' blocks use but
// do not declare are listed here, so that each is coloured on every slide.
#let agda-colours = agda.with(
  definitions: ("_≡_", "_⊎_", "⊢_", "_⊨_", "_↔_", "Formula", "Valid", "Invalid",
    "Lasso", "CounterLasso", "interpret", "Interpretation", "DecisionProcedure",
    "LassoCountermodel", "Empty"),
  constructors: ("refl",))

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

// How the temporal operators read, as one line pinned to the bottom of the
// slide, down in the footer's band: put #readings() anywhere on a slide.
// With dark: true, in lighter greys, for a slide on the dark background.
#let readings(dark: false) = {
  let (fill, dash) = if dark { (luma(170), luma(110)) } else { (luma(110), luma(170)) }
  let pairs = (
    ($nxt A$, [_next_ $A$]),
    ($alw A$, [_always_ $A$]),
    ($ev A$, [_eventually_ $A$]),
    ($A until B$, [$A$ _until_ $B$]),
  )
  // The pairs spread over 80% of the width, a dash between an operator and
  // its reading.
  let sep = h(1fr)
  place(bottom + center, dy: 0.5em, box(width: 80%, text(size: 0.8em, fill: fill,
    pairs.map(((f, r)) => [#f #h(0.3em) #text(fill: dash)[—] #h(0.3em) #r]).join(sep))))
}

// A slide that introduces the running example: the focus slide's dark page,
// but the normal slides' margins and text size, so that the readings line
// sits as it does on every other slide.  Like the focus slide, it is not
// counted.  The `caption` above the formula says what it is.
#let example-slide(formula, caption: [Running example]) = touying-slide-wrapper(self => {
  self = utils.merge-dicts(self,
    config-common(freeze-slide-counter: true),
    config-page(fill: self.colors.neutral-dark))
  touying-slide(self: self,
    setting: body => align(horizon + center, text(fill: self.colors.neutral-lightest, body)),
    {
      text(fill: luma(190), caption)
      v(0.6em)
      text(size: 2.2em, formula)
      readings(dark: true)
    })
})

// Metropolis' secondary colour, the header bar's.
#let bar = rgb("#23373b")

// The running example in a tab that hangs from the right end of the header
// bar, to keep it in view on the slides that work through it: put
// #example-box(formula) anywhere on a slide.  The tab meets the bar and the
// page's right edge, so only its left and bottom edges are drawn.  The bar
// ends 0.9em above the content and the page 2em right of it (metropolis'
// header and margins).  A `word` after the formula says what holds of it,
// such as "invalid" or "satisfiable".
#let example-box(formula, word: none) = place(top + right, dx: 2em, dy: -0.9em,
  box(inset: (x: 0.9em, y: 0.6em), radius: (bottom-left: 5pt),
    stroke: (left: 1.2pt + bar, bottom: 1.2pt + bar),
    text(size: 1.2em, formula + if word != none { h(0.5em) + word })))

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
// A vertical rule stands before each column listed in `splits` (counted from 0).
#let truth-table(header, ..rows, highlight: none, splits: ()) = table(
  columns: header.len(),
  stroke: none,
  inset: (x: 0.9em, y: 0.45em),
  align: center,
  fill: (_, y) => if highlight != none and y == highlight + 1 { accent.transparentize(80%) },
  table.header(..header),
  table.hline(),
  ..rows.pos().flatten(),
  table.hline(),
  ..splits.map(x => table.vline(x: x, stroke: 0.6pt + luma(160))),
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

// A command run in a terminal and what it printed, set as text in the
// terminal's colours: the prompt "LTL$" (blue, bold), the command, then
// `output`, a string whose lines and runs of spaces are kept as they are.
// Pass the output as a raw literal's text (```...```.text), so that it can be
// pasted from the terminal unchanged.
// The window has a fixed size and its text starts at the top left, so
// consecutive terminal slides show the same window with only the text
// changed; pass width and height auto to fit the window to its text.
#let terminal(command, output, size: 0.65em, width: 90%, height: 85%) = block(
  width: width,
  height: height,
  fill: rgb("#191a1b"),
  radius: 4pt,
  inset: (x: 1.1em, y: 0.9em),
  {
    set text(font: "Fira Code", size: size, fill: rgb("#cccccc"))
    set par(leading: 0.55em, justify: false)
    set align(left + top)
    text(fill: rgb("#608ee3"), weight: "bold")[LTL]
    [\$ #command]
    for line in output.split("\n") {
      linebreak()
      text(line)
    }
  },
)

// A source file of the repository, read when the slides are compiled (the
// project root must be the repository's): its name and length above it, then
// its lines as an Agda block numbered as in the file.  With `from`, only the
// paragraph that starts at the first line beginning (after its indentation)
// with `from`, up to the next blank line, dedented by that line's indentation.
#let agda-source(path, from: none) = {
  let lines = read("../../" + path).split("\n")
  if lines.last() == "" { lines = lines.slice(0, -1) }
  let first = 0
  let shown = lines
  if from != none {
    first = lines.position(l => l.trim().starts-with(from))
    let indent = lines.at(first).len() - lines.at(first).trim(at: start).len()
    let rest = lines.slice(first)
    let end = rest.position(l => l.trim() == "")
    shown = rest.slice(0, if end == none { rest.len() } else { end })
    shown = shown.map(l => l.slice(calc.min(indent, l.len())))
  }
  block(below: 0.6em, text(size: 1.1em)[
    #raw(path) #h(0.4em) #text(fill: luma(130))[#lines.len() lines]
  ])
  // codly's local rule takes the block before the Agda colouring does, so
  // the colouring is applied again inside.
  codly-local(offset: first)[
    #show: agda-colours
    #raw(shown.join("\n"), lang: "agda", block: true)
  ]
}
