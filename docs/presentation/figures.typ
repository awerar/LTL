// The talk's drawings: interpretations as infinite words and lassos, the
// decision procedure as a flow, and the subformula tree with its valuation.
// Each is a function of what it shows, so the slides pass only the data.

#import "@preview/fletcher:0.6.0": diagram, node, edge

#import "style.typ": accent, alw, nxt

// A column of cells, one per entry: the variables of a state, or their values.
#let cell-column(body) = stack(dir: ttb, ..body.map(b => box(inset: (x: 0.55em, y: 0.35em), b)))

// A truth value as a state shows it, F faded.
#let truth(v) = if v { [T] } else { text(fill: luma(150))[F] }

// An infinite word: one box per time step holding the truth value of each
// variable, joined by arrows and trailing off in an ellipsis.  `values`
// gives, per variable, its values at steps 0, 1, …; the steps listed in
// `marked` are outlined in the accent colour.  Each of `spans`, a pair
// (from, to), is a bracket in the accent colour under steps from to to; a
// `to` of none runs the bracket on, open, under the ellipsis.
#let infinite-word(vars, values, marked: (), spans: ()) = {
  let outline(i) = if i in marked { 1.4pt + accent } else { 0.6pt + luma(140) }
  let state(i) = box(stroke: outline(i), radius: 4pt,
    cell-column(values.map(v => truth(v.at(i)))))
  let arrow = text(fill: luma(120), sym.arrow.r)
  let n = values.at(0).len()
  // Step i sits in grid column 2i + 1, the ellipsis in column 2n + 1.
  let bracket((from, to)) = {
    let line = 1.4pt + accent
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
    cell-column(vars),
    ..range(n).map(i => (state(i), arrow)).flatten(),
    text(fill: luma(120))[$dots.c$],
    ..spans.map(bracket),
  )
}

// A propositional interpretation: one box, like a step of an infinite word,
// holding the truth value of each variable, labelled σ.
#let interpretation(vars, values) = grid(
  columns: 3,
  align: center + horizon,
  column-gutter: 0.45em,
  text(fill: luma(120))[$sigma$ :],
  cell-column(vars),
  box(stroke: 0.6pt + luma(140), radius: 4pt, cell-column(values.map(truth))),
)

// A lasso: finitely many states, the last stepping back to state `loop`,
// so that it describes the infinite word that runs the stem once and then
// the loop forever.  Drawn like `infinite-word`, the states as boxes of
// truth values, with an arrow from the last state back to the loop's start.
#let lasso(vars, values, loop: 0) = {
  let grey = luma(120)
  let n = values.at(0).len()
  let state(i) = cell-column(values.map(v => truth(v.at(i))))
  diagram(
    spacing: (1.6em, 1em),
    node-inset: 0pt,
    node-corner-radius: 4pt,
    edge-stroke: 1pt + grey,
    node((-1, 0), cell-column(vars), stroke: none),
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

// A decision procedure as a flow: a formula goes in, and either a derivation
// (the formula is valid) or a countermodel (it is not) comes out.  Only the
// procedure is boxed; its two outcomes share a trunk and fork at right angles.
#let decision-figure() = {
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

// A valuation: a truth value for each atom, the atom boxed as in the tree.
// Each of `values` is a triple (atom, formula, value).
#let valuation-table(values) = {
  let cell(atom, body) = box(body, inset: (x: 0.45em, y: 0.35em), radius: 4pt,
    stroke: atom-stroke(atom), fill: atom-fill(atom))
  table(
    columns: 2,
    stroke: none,
    inset: (x: 0.8em, y: 0.3em),
    align: center + horizon,
    table.header[*Atom*][*Value*],
    table.hline(stroke: 0.6pt + luma(160)),
    ..values.map(((atom, body, v)) => (cell(atom, body), truth(v))).flatten(),
    table.hline(stroke: 0.6pt + luma(160)),
  )
}
