// The talk's drawings: interpretations as infinite words and lassos, the
// decision procedure as a flow, and the subformula tree with its valuation.
// Each is a function of what it shows, so the slides pass only the data.

#import "@preview/fletcher:0.6.0": diagram, node, edge

#import "style.typ": accent, alw, nxt, der, example-box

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
// A `result`, a pair (label, values), is one more row under a rule: a value
// computed from each state's column, such as the formula's; the states listed
// in `marked` have their result in the accent colour.  A `label-width`
// fixes the width of the labels' column, so that lassos stacked with the
// same one have their states in line.  With `loop: none` the lasso is open:
// only its first states are known, and a dashed arrow leads from the last
// to a question mark, in a column `lasso-open` wide.
#let lasso-gap = 1.6em
#let lasso-open = 1.2em
#let lasso(vars, values, loop: 0, result: none, marked: (), label-width: auto) = {
  let grey = luma(120)
  let n = values.at(0).len()
  // A column of cells, with the result's cell under a rule.
  let column(cells, last) = if result == none { cell-column(cells) } else {
    grid(columns: 1, cell-column(cells),
      grid.hline(stroke: 0.6pt + luma(160)), cell-column((last,)))
  }
  let outcome(i) = if i in marked {
    // Not `truth`, whose grey F would hide the accent.
    text(fill: accent, weight: "bold", if result.at(1).at(i) [T] else [F])
  } else { truth(result.at(1).at(i)) }
  let state(i) = column(values.map(v => truth(v.at(i))),
    if result != none { outcome(i) })
  diagram(
    spacing: (lasso-gap, 1em),
    node-inset: 0pt,
    node-corner-radius: 4pt,
    edge-stroke: 1pt + grey,
    node((-1, 0), box(width: label-width,
      align(center, column(vars, if result != none { result.at(0) }))), stroke: none),
    // A rectangle always: fletcher would draw a near-square state, one of a
    // single variable, as a circle.
    ..range(n).map(i => node((i, 0), state(i), name: label("s" + str(i)),
      shape: rect, stroke: 0.6pt + luma(140))),
    // Step numbers just above the states, whatever their height (cetz's y
    // grows upwards).
    ..range(n).map(i => node((rel: (0em, 0.75em), to: label("s" + str(i) + ".north")),
      text(size: 0.75em, fill: grey)[#i], stroke: none)),
    ..range(n - 1).map(i => edge(label("s" + str(i)), label("s" + str(i + 1)), "-|>")),
    ..if loop == none {
      // The rest is not known yet.
      (node((n, 0), box(width: lasso-open, align(center,
        text(size: 1.3em, fill: grey)[?])), name: <rest>, stroke: none),
       edge(label("s" + str(n - 1)), <rest>, "-|>", dash: "dashed"))
    } else {
      // The step back, under the loop's states.
      (edge(label("s" + str(n - 1) + ".south"), (n - 1, 0.9), (loop, 0.9),
        label("s" + str(loop) + ".south"), "-|>", corner-radius: 6pt,
        label: text(size: 0.75em, fill: grey)[loop], label-side: left),)
    },
  )
}

// A vertical arrow pointing up, in the lassos' grey: of two figures
// stacked, the upper is read off the lower.
#let read-up(length: 2.4em) = diagram(spacing: (0em, length),
  edge((0, 0), (0, 1), "<|-", stroke: 1pt + luma(120)))

// A lasso over the first of `vars` alone, and under it, joined by an arrow
// up, the same lasso with a row for each of `vars` (and the `result`),
// which the one above is read off: its states are the columns of the other.  Both
// lassos take `label-width` for their labels, so their states line up, and
// the arrow stands under the middle of the states.  These sit right of the
// centre by half the labels' column and the gap after it, less, for an open
// lasso, half the gap and the column of its question mark on the right.
#let expanded-lasso(vars, values, loop: 0, result: none, marked: (), label-width: 5em) = grid(
  columns: 1,
  row-gutter: 0.3em,
  align: center,
  lasso((vars.at(0),), (values.at(0),), loop: loop, label-width: label-width),
  move(dx: if loop == none { (label-width - lasso-open) / 2 } else {
    (label-width + lasso-gap) / 2 }, read-up(length: 1.8em)),
  lasso(vars, values, loop: loop, result: result, marked: marked, label-width: label-width),
)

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

// The one colour atoms are boxed in: the accent.
#let atom-colour = accent
#let atom-stroke = 1.8pt + atom-colour
#let atom-fill = atom-colour.transparentize(80%)

// The colours of the fairness sets, in the strips of a state graph's states,
// one palette for every graph, from the talk's own colours: the green and
// blue of the history charts, metropolis' slate of the header bar, and a
// purple of the same flat tone.  None is near the orange accent or the red
// of a removal.
#let set-colours = (
  green: rgb("#00b894"), blue: rgb("#257de0"), purple: rgb("#9b59b6"), slate: rgb("#23373b"),
)

// An atom boxed in the atoms' colour.  By default the box fits in a line of text,
// its height outside the line, and reaches further below the baseline than
// above, to hold the tails of p and q; the valuation table gives it room
// instead.
#let atom-box(body, inset: (x: 0.25em), outset: (top: 0.2em, bottom: 0.42em)) = box(body,
  inset: inset, outset: outset, radius: 4pt,
  stroke: atom-stroke, fill: atom-fill)

// The syntax tree of the running example's negation, ¬ (□ ◇ p ⇒ ◇ □ p),
// with ◇ unfolded to ¬ □ ¬, as the procedure reads it: each node is a
// subformula, the root the formula.  With atoms: true, each atom (a
// variable or a formula under ○, □ or U) is boxed, all in one colour.  Nodes are placed at fixed lengths (y
// grows upwards) rather than in fletcher's grid, whose columns would widen
// to the root's width.
#let subformula-tree(atoms: false) = {
  let grey = luma(120)
  let sf(pos, name, body, atom: false) = {
    let boxed = atoms and atom
    node(pos, body, name: name, shape: rect, corner-radius: 4pt,
      stroke: if boxed { atom-stroke } else { 0.6pt + luma(140) },
      fill: if boxed { atom-fill } else { none })
  }
  // Level k sits k·dy below the root; the two branches are chains, the
  // left one under □ ◇ p, the right one under ◇ □ p.
  let dy = 2.3em
  let (l, m, r) = (0em, 3.6em, 7.2em)
  let at(x, k) = (x, -k * dy)
  diagram(
    node-inset: 0.4em,
    edge-stroke: 1pt + grey,
    sf(at(m, 0), <neg>, $not (alw not alw not p -> not alw not alw p)$),
    sf(at(m, 1), <imp>, $alw not alw not p -> not alw not alw p$),
    sf(at(l, 2), <l2>, $alw not alw not p$, atom: true),
    sf(at(l, 3), <l3>, $not alw not p$),
    sf(at(l, 4), <l4>, $alw not p$, atom: true),
    sf(at(l, 5), <l5>, $not p$),
    sf(at(l, 6), <l6>, $p$, atom: true),
    sf(at(r, 2), <r2>, $not alw not alw p$),
    sf(at(r, 3), <r3>, $alw not alw p$, atom: true),
    sf(at(r, 4), <r4>, $not alw p$),
    sf(at(r, 5), <r5>, $alw p$, atom: true),
    sf(at(r, 6), <r6>, $p$, atom: true),
    edge(<neg>, <imp>),
    edge(<imp>, <l2>), edge(<imp>, <r2>),
    edge(<l2>, <l3>), edge(<l3>, <l4>), edge(<l4>, <l5>), edge(<l5>, <l6>),
    edge(<r2>, <r3>), edge(<r3>, <r4>), edge(<r4>, <r5>), edge(<r5>, <r6>),
  )
}

// A valuation: a truth value for each atom.  Each of `values` is a pair
// (formula, value).  With a `name`, the
// table is labelled by it, as `interpretation` labels a state σ.
#let valuation-table(values, name: none) = {
  let body = table(
    columns: 2,
    stroke: none,
    inset: (x: 0.8em, y: 0.3em),
    align: center + horizon,
    table.header[*Atom*][*Value*],
    table.hline(stroke: 0.6pt + luma(160)),
    ..values.map(((body, v)) => (body, truth(v))).flatten(),
    table.hline(stroke: 0.6pt + luma(160)),
  )
  if name == none { body } else {
    grid(columns: 2, column-gutter: 0.6em, align: horizon,
      text(fill: luma(120))[#name :], body)
  }
}

// The red that frames the component the search removes, and the line of
// the derivation that refutes it.
#let removal-red = rgb("#d62728")

// The green of what is kept: the states the sieve chooses, and the fair
// component the search ends with.
#let sieve-green = rgb("#2ca02c")

// A state graph: its states, each a rounded box named χᵢ, and where each
// can step.  By default that of ¬ (□ ◇ p ⇒ ◇ □ p): two states, each with an
// arrow in, as a model may start in either, and each able to step
// anywhere; χ₁ is the state where p holds, χ₂ the one where it does not.
// Another graph gives
// state i its grid place `places.at(i - 1)`, its `edges` as pairs (i, j)
// or triples (i, j, args), args how fletcher draws the edge (a step to
// itself bows up unless args say otherwise), and the states in `starts` an
// arrow in.  The states listed in `removed` and their edges are faded, to
// show the search removing them one slide at a time.  The edges listed in
// `highlight` are drawn thicker in the accent colour (or in
// `highlight-colour`), to trace a run:
// ("start", i) is the arrow into χᵢ, ("loop", i) its step to itself, and
// ("step", i, j) the step from χᵢ to χⱼ.  With `sets`, a list of pairs
// (states, colour), each state is drawn instead as a box whose floor is a
// strip of one slot per set, in the order listed: in the set's colour where
// the state is in that set, empty where it is not.  The
// slots keep their places from state to state, so a gap reads as a set the
// state misses.  The states listed in `marked` are framed together in red,
// to point at the component the search has just removed; with `marked`
// given, even empty, every state has room for a frame, so that the drawing
// keeps its size from page to page.  Each list of states in `components`,
// a strongly connected component, is framed in dashed grey, and the states
// in `fair`, the fair component the search ends with, in green (both with
// `marked` given).
#let state-graph(removed: (), highlight: (), highlight-colour: accent, sets: none, marked: none,
    components: (), fair: (),
    places: ((0, 0), (1, 0)),
    edges: ((1, 1), (2, 2), (1, 2, (bend: 25deg)), (2, 1, (bend: 25deg))),
    starts: (1, 2), spacing: (5em, 0em)) = {
  let grey = luma(120)
  let faded = luma(205)
  let col(i) = if i in removed { faded } else { grey }
  let line(id, colour) = if id in highlight { 1.8pt + highlight-colour } else { 1pt + colour }
  let state(i) = {
    let out = i in removed
    let stroke = 1.2pt + if out { faded } else { accent }
    let fill = if out { none } else { accent.transparentize(90%) }
    let name = text(size: 1.2em, fill: if out { faded } else { black }, $chi_#i$)
    // A rounded box, its name centred, or with sets above the strip.  The
    // box clips the strip to its rounded corners; a thin rule parts the
    // strip from the name and the slots from each other.
    let (width, radius) = (2.6em, 6pt)
    let rule = 0.6pt + luma(190)
    let slot(k, (states, colour)) = box(width: width / sets.len(), height: 0.5em,
      fill: if i not in states { white } else if out { faded } else { colour },
      stroke: (top: rule, left: if k > 0 { rule } else { none }))
    node(places.at(i - 1), name: label("s" + str(i)), shape: rect, corner-radius: radius,
      inset: 0pt, stroke: stroke, fill: fill,
      box(width: width, height: 2.2em, clip: true, radius: radius, if sets == none {
        align(center + horizon, name)
      } else {
        place(center + top, dy: 0.35em, name)
        place(bottom + left, stack(dir: ltr, ..sets.enumerate().map(((k, entry)) => slot(k, entry))))
      }))
  }
  let step(i, j, args) = edge(label("s" + str(i)), label("s" + str(j)), "-|>",
    stroke: line(("step", i, j), if i in removed or j in removed { faded } else { grey }),
    ..args)
  let loop(i, args) = edge(label("s" + str(i)), "-|>", bow: top, size: 1.6em,
    stroke: line(("loop", i), col(i)), ..args)
  // An arrow in from below (cetz's y grows upwards): a model may start in
  // the state.
  let start(i) = edge((rel: (0em, -3.4em), to: label("s" + str(i))), label("s" + str(i)),
    "-|>", stroke: line(("start", i), col(i)))
  let parts(e) = if e.len() == 2 { (..e, (:)) } else { e }
  let loops = edges.map(parts).filter(((i, j, _)) => i == j)
  let steps = edges.map(parts).filter(((i, j, _)) => i != j)
  diagram(
    spacing: spacing,
    ..range(1, places.len() + 1).map(state),
    ..loops.map(((i, _, args)) => loop(i, args)),
    ..starts.map(start),
    ..steps.map(((i, j, args)) => step(i, j, args)),
    // After the states, as fletcher needs for a frame round them: an
    // invisible one round them all, which holds the room, and the red one.
    ..if marked != none {
      // Over the edges (fletcher puts a frame under them), and wide enough to
      // cross an arrow clear of its head.
      let frame(states, stroke) = node(enclose: states.map(i => label("s" + str(i))),
        inset: 0.9em, corner-radius: 10pt, stroke: stroke, snap: false, layer: 1)
      let dashed = (paint: luma(120), thickness: 1.2pt, dash: "dashed")
      (frame(range(1, places.len() + 1), 1.8pt + rgb(0, 0, 0, 0)),
       ..components.map(c => frame(c, dashed)),
       ..if fair.len() > 0 { (frame(fair, 1.8pt + sieve-green),) },
       ..if marked.len() > 0 { (frame(marked, 1.8pt + removal-red),) })
    },
  )
}

// A formula's atoms in a row, each boxed.
#let atom-row(atoms) = stack(dir: ltr, spacing: 1.2em,
  ..atoms.map(a => box(a, inset: (x: 0.55em, y: 0.45em), radius: 4pt,
    stroke: 1pt + luma(140))))

// Every valuation of the atoms `labels`, in a row of boxes like a lasso's
// states, counting up in binary with the first atom the highest bit.  Each
// of `rules`, a triple (i, j, b), says that where atom i is true atom j has
// the value b.  With `removed`, the valuations breaking a rule are emptied
// to faint dashed outlines, keeping their places, and the rest, the states,
// stay as they were.  Before that, the valuations listed in
// `marked`, each as its list of values, have a dotted frame in the accent
// colour and a light tint of it.  After it, those listed in `chosen` are
// framed and tinted green, each with a green arrow pointing down at it, and
// each state is named under it by its number in `names`, a dictionary from
// its values as a string of T and F.
#let valuation-sieve(labels, rules, removed: false, marked: (), chosen: (), names: (:)) = {
  let n = labels.len()
  let (width, height) = (1.15em, 1.35em)
  let value(k, i) = calc.rem(calc.div-euclid(k, calc.pow(2, n - 1 - i)), 2) == 1
  let breaks(k, (i, j, b)) = value(k, i) and value(k, j) != b
  let valuation(k) = {
    let state = rules.all(rule => not breaks(k, rule))
    let cells = stack(dir: ttb, ..range(n).map(i =>
      box(width: width, height: height, align(center + horizon, truth(value(k, i))))))
    let values = range(n).map(i => value(k, i))
    let key = values.map(v => if v { "T" } else { "F" }).join()
    let name = if removed and state and key in names {
      place(bottom + center, dy: 1.5em, text(size: 0.85em, $chi_#names.at(key)$))
    }
    if removed and values in chosen {
      box(radius: 3pt, stroke: 1.4pt + sieve-green, fill: sieve-green.transparentize(82%), {
        cells
        place(top + center, dy: -2em, text(size: 1.5em, fill: sieve-green, sym.arrow.b))
        name
      })
    } else if not removed and values in marked {
      box(radius: 3pt, stroke: (paint: accent, thickness: 1.4pt, dash: "dotted"),
        fill: accent.transparentize(85%), cells)
    } else if not removed or state {
      box(radius: 3pt, stroke: 0.6pt + luma(140), { cells; name })
    } else {
      box(radius: 3pt, stroke: (paint: luma(215), thickness: 0.6pt, dash: "dashed"),
        hide(cells))
    }
  }
  let label(body) = box(height: height, align(right + horizon, body))
  stack(dir: ltr, spacing: 0.25em,
    stack(dir: ttb, ..labels.map(label)),
    h(0.4em),
    ..range(calc.pow(2, n)).map(valuation))
}

// Where the search stands at `page` of its pages (see `elimination-page`),
// `steps` the components it removes in order: the number of steps done, and
// the step whose component is framed (counted from 0), or none.  Page 0 is
// the graph; page 2k − 1 frames the component of step k (counted from 1),
// and page 2k has it done; past them all every step is done.
#let elimination-stage(steps, page) = {
  let k = calc.min(calc.div-euclid(page + 1, 2), steps.len())
  let done = if page > 0 and calc.even(page) { k } else { k - 1 }
  let done = if page > 2 * steps.len() { steps.len() } else { calc.max(done, 0) }
  let framed = if calc.odd(page) and page < 2 * steps.len() { k - 1 } else { none }
  (done, framed)
}

// The search on a state graph, two pages per removal: the framed component
// in red, still in colour, and the components of the steps done faded.  The
// rest of the arguments are `state-graph`'s, the graph drawn.
#let elimination-page(steps, page, ..graph) = {
  let (done, framed) = elimination-stage(steps, page)
  state-graph(
    removed: steps.slice(0, done).flatten(),
    marked: if framed != none { steps.at(framed) } else { () },
    ..graph)
}

// The pages of a search removing `steps`: the graph, then two per removal.
#let elimination-pages(steps) = 2 * steps.len() + 1

// What the derivation has reached at `page` of a search removing `steps`,
// in the tab of `example-box`.  With the removed states listed as done, the
// most recent first, it holds ⊢ ¬ β_done, β written out as the disjunction
// of the χᵢ (the slide does not name β); on a page that frames a component
// C, under it in red, its refutation ⊢ ¬ β_C.  A simplification: the proof
// carries ⊢ □ ¬ β_done and refutes most components under it as a
// hypothesis, so that no refutation is copied.  Page 0 has no tab.
#let derivation-tab(steps, page) = {
  let (done, framed) = elimination-stage(steps, page)
  let chis(states) = states.map(i => $chi_#i$).join($or$)
  let beta(states) = if states.len() == 1 { chis(states) } else { $(#chis(states))$ }
  let removed = steps.slice(0, done).rev().flatten()
  let lines = ()
  if done > 0 { lines.push($der not beta(removed)$) }
  if framed != none {
    lines.push(text(fill: removal-red, $der not beta(steps.at(framed))$))
  }
  if lines.len() > 0 { example-box(align(left, stack(dir: ttb, spacing: 0.5em, ..lines))) }
}

// Two fairness sets, for the state graphs made by hand, in the colours of
// the two sets the running example's fair loop had to meet: green and blue.
#let fairness-colours = (set-colours.green, set-colours.blue)

// A search that ends in a lasso, on a state graph made by hand, unrelated
// to the talk's example.  A model starts in χ₁, which steps into the cycle
// χ₂ ⇄ χ₃, which meets both sets (green at χ₂, blue at χ₃), and to χ₄.  The
// cycle steps out to the sink χ₅ and to χ₆; χ₄ and χ₆ step to themselves,
// each meeting one set and missing the other.  The search removes those
// three (`lasso-search-steps`); the cycle is then terminal and fair, and
// a page past the search's traces the lasso it gives: in at χ₁, then round
// χ₂, χ₃.
#let lasso-search-steps = ((5,), (4,), (6,))

// The graph's strongly connected components: the cycle, and each other
// state alone.
#let lasso-search-components = ((1,), (2, 3), (4,), (5,), (6,))

// With `components`, the components are framed, and with `fair` the cycle
// left at the end, which is fair (see `state-graph`).
#let lasso-search-graph(page: 0, components: false, fair: false) = elimination-page(lasso-search-steps, page,
  components: if components { lasso-search-components } else { () },
  fair: if fair { (2, 3) } else { () },
  highlight: if page >= elimination-pages(lasso-search-steps) {
    (("start", 1), ("step", 1, 2), ("step", 2, 3), ("step", 3, 2))
  } else { () },
  sets: (((2, 5, 6), fairness-colours.at(0)), ((3, 4), fairness-colours.at(1))),
  places: ((0, 1), (1, 1), (2, 1), (0, 0), (3, 1), (2, 0)),
  edges: ((4, 4), (6, 6), (1, 2), (1, 4), (2, 3, (bend: 25deg)), (3, 2, (bend: 25deg)),
    (3, 5), (3, 6)),
  starts: (1,),
  spacing: (5em, 3.5em))

// A search that removes everything, on another state graph made by hand.
// Two cycles in a row, χ₃ ⇄ χ₄ → χ₅ ⇄ χ₆, each meeting one set and missing
// the other (green holds χ₁, χ₂, χ₃ and blue χ₂, χ₆); above them χ₁, a step
// to itself, and χ₂, a sink in both sets.  The search removes a terminal
// component at each of `elimination-steps`: the sink, which its sets cannot
// save, χ₁, then each cycle once what it steps to is gone.
#let elimination-steps = ((2,), (1,), (5, 6), (3, 4))

#let elimination-tab(page: 0) = derivation-tab(elimination-steps, page)

// The graph's strongly connected components: the two cycles, and χ₁ and χ₂
// alone.
#let elimination-components = ((1,), (2,), (3, 4), (5, 6))

// With `components`, the components are framed (see `state-graph`).
#let elimination-graph(page: 0, components: false) = elimination-page(elimination-steps, page,
  components: if components { elimination-components } else { () },
  sets: (((1, 2, 3), fairness-colours.at(0)), ((2, 6), fairness-colours.at(1))),
  places: ((0, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1)),
  edges: ((1, 1), (3, 1), (3, 4, (bend: 25deg)), (4, 3, (bend: 25deg)), (4, 5),
    (5, 6, (bend: 25deg)), (6, 5, (bend: 25deg)), (6, 2)),
  starts: (3,),
  spacing: (5em, 3.5em))
