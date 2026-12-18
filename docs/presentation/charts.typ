// The history charts of the Results section, drawn from the tables
// tools/repo-history/plot.py writes to docs/history/slides (rerun collect.py
// and plot.py to bring them up to date).  Time there is in days since
// Monday 9 November, where the code-size chart starts.  The plots use lilaq;
// the two charts of dots are plain grids.

#import "@preview/lilaq:0.6.0" as lq

#import "style.typ": accent

// The parts of the code: the proof path, the display, tests and benchmarks.
#let proof-colour = rgb("#257de0")
#let display-colour = accent
#let tests-colour = rgb("#00b894")
#let ink = rgb("#23373b")
#let muted = rgb("#6b7b7e")
#let rule-colour = rgb("#e3e6e6")
#let undone-colour = rgb("#c5cdcf")

#let history-table(name) = {
  let (header, ..rows) = csv("../history/slides/" + name + ".csv")
  rows.map(r => header.zip(r).to-dict())
}
#let num(s) = if s == "" { none } else { float(s) }

// 12345 as "12,345".
#let thousands(n) = {
  let s = str(calc.round(calc.abs(n)))
  let groups = ()
  while s.len() > 3 {
    groups.insert(0, s.slice(s.len() - 3))
    s = s.slice(0, s.len() - 3)
  }
  groups.insert(0, s)
  groups.join(",")
}

// Mondays from the origin on, labelled with their dates.
#let origin = datetime(year: 2026, month: 11, day: 9)
#let mondays(last) = range(0, calc.floor(last) + 1, step: 7).map(d =>
  (d, (origin + duration(days: d)).display("[day padding:none] [month repr:short]")))

// The look shared by the plots: no frame but the x axis, light grid lines
// across (none down), the slide's ink for text.
#let chart-style(body) = {
  set text(size: 0.8em, fill: ink)
  show: lq.set-diagram(
    xaxis: (subticks: none, mirror: false, stroke: rule-colour),
    yaxis: (subticks: none, mirror: false, stroke: none),
  )
  show: lq.set-grid(stroke: 0.6pt + rule-colour)
  show: lq.cond-set(lq.grid.with(kind: "x"), stroke: none)
  show: lq.set-tick(stroke: 0pt)
  show lq.selector(lq.tick-label): set text(fill: muted)
  show: lq.set-legend(stroke: none, fill: none)
  body
}

#let size = (width: 18cm, height: 9cm)

// The span of the plots over time, from the origin to the last commit, the
// same in every plot.
#let history-xlim = (0, num(history-table("code-size").last().day))

// The main turns of the project, each a dotted line from the x axis up to
// `top` with its label above, at `label-at`.
#let event-marks(top, label-at) = {
  let events = history-table("events").map(e =>
    (num(e.day), e.label.split("|").join(linebreak())))
  (
    ..events.map(((d, label)) => lq.vlines(d, max: top, stroke: (paint: ink, thickness: 0.6pt, dash: "dotted"))),
    ..events.map(((d, label)) => lq.place(d, label-at, align: bottom,
      text(fill: muted, size: 0.85em, align(center, label)))),
  )
}

// Lines of Agda code (no comments or blank lines) by part, commit by
// commit, stacked, with the main turns of the project marked.
#let code-size-chart() = {
  show: chart-style
  let rows = history-table("code-size")
  let x = rows.map(r => num(r.day))
  let p = rows.map(r => num(r.proof))
  let pd = rows.map(r => num(r.proof) + num(r.display))
  let all = rows.map(r => num(r.proof) + num(r.display) + num(r.tests))
  let top = calc.max(..all)
  let last = rows.last()
  let ends = (
    (num(last.proof) / 2, [Proof path]),
    (num(last.proof) + num(last.display) / 2, [Display]),
    (num(last.proof) + num(last.display) + num(last.tests) / 2, [Tests and benchmarks]),
  )
  lq.diagram(
    ..size,
    xlim: history-xlim,
    ylim: (0, top * 1.22),
    margin: 0%,
    ylabel: [Lines of Agda code],
    xaxis: (ticks: mondays(x.last())),
    yaxis: (ticks: range(0, calc.ceil(top) + 1000, step: 1000).map(v => (v, thousands(v)))),
    lq.fill-between(x, p, step: end, fill: proof-colour),
    lq.fill-between(x, p, y2: pd, step: end, fill: display-colour),
    lq.fill-between(x, pd, y2: all, step: end, fill: tests-colour),
    lq.plot(x, p, step: end, stroke: 1.2pt + white, mark: none),
    lq.plot(x, pd, step: end, stroke: 1.2pt + white, mark: none),
    ..event-marks(top * 1.02, top * 1.04),
    ..ends.map(((y, label)) => lq.place(x.last(), y, align: left + horizon,
      pad(left: 0.4em, label), clip: false)),
  )
}

// Agda lines added (up) and deleted (down) per day; the initial import is
// left out, being off the scale.
#let churn-chart() = {
  show: chart-style
  let rows = history-table("churn")
  let x = rows.map(r => num(r.day))
  let added = rows.map(r => num(r.added))
  let deleted = rows.map(r => -num(r.deleted))
  let big = rows.sorted(key: r => num(r.deleted)).last()
  let low = calc.min(..deleted)
  let high = calc.max(..added)
  lq.diagram(
    ..size,
    ylabel: [Agda lines per day],
    xaxis: (ticks: mondays(x.last())),
    yaxis: (format-ticks: (ticks, ..args) => ticks.map(v => thousands(v))),
    xlim: (x.first() - 1, x.last() + 1),
    legend: (position: top + right),
    ylim: (low * 1.08, high * 1.4),         // room for the legend above the bars
    lq.bar(x, added, fill: proof-colour, width: 0.7, label: [Lines added]),
    lq.bar(x, deleted, fill: display-colour, width: 0.7, label: [Lines deleted]),
    lq.hlines(0, stroke: 0.6pt + ink),
    // Beside the day's deletions, in their colour, pointing at the bar.
    lq.place(num(big.day) + 0.5, -num(big.deleted) * 0.9, align: left + horizon,
      text(fill: display-colour)[#sym.arrow.l Two of the three procedures deleted]),
  )
}

// Rule applications in decide's proof of each valid Figure 11 formula, at
// each commit probed; □ p ⇒ p stands out.  Labelled at their right ends and
// with the project's turns marked, as the code-size chart is.
#let proof-sizes-chart() = {
  show: chart-style
  let rows = history-table("proof-sizes")
  let formulas = rows.map(r => r.formula).dedup()
  let series(f) = rows.filter(r => r.formula == f)
  let other = formulas.filter(f => f != "axT")
  let t = series("axT")
  let tx = t.map(r => num(r.day))
  let ty = t.map(r => num(r.size))
  let top = calc.max(..ty)
  // The other formulas' last sizes; their label goes midway, on the log
  // scale, between the smallest and the largest.
  let ends = other.map(f => num(series(f).last().size))
  let middle = calc.sqrt(calc.min(..ends) * calc.max(..ends))
  lq.diagram(
    ..size,
    yscale: "log",
    ylabel: [Proof size (rule applications)],
    xaxis: (ticks: mondays(history-xlim.last())),
    yaxis: (format-ticks: (ticks, ..args) => ticks.map(v => thousands(v))),
    ylim: (auto, top * 30),
    xlim: history-xlim,
    ..event-marks(top * 3, top * 3.5),
    ..other.map(f => {
      let s = series(f)
      lq.plot(s.map(r => num(r.day)), s.map(r => num(r.size)),
        stroke: 0.9pt + proof-colour.transparentize(60%),
        mark-size: 3pt, color: proof-colour.transparentize(55%))
    }),
    lq.plot(tx, ty, stroke: 2pt + display-colour, mark-size: 6pt, color: display-colour,
      z-index: 3),
    lq.place(tx.first(), ty.first(), align: bottom, pad(bottom: 0.4em, thousands(ty.first()))),
    lq.place(tx.last(), ty.last(), align: left + horizon, clip: false,
      pad(left: 0.5em)[#thousands(ty.last()) #h(0.4em) $square p => p$]),
    lq.place(tx.last(), middle, align: left + horizon, clip: false,
      pad(left: 0.5em)[Other valid formulas]),
  )
}

// A dot of the given colour, the unit of the two dot charts.
#let dot(colour, d: 0.42em) = box(circle(radius: d / 2, fill: colour, stroke: none))

// Per version: a dot per Figure 11 formula, filled if decided within 3
// minutes, and the time for all 46, hatched up to the limit where the run
// was stopped there.
#let speed-chart() = {
  set text(size: 0.8em, fill: ink)
  let rows = history-table("speed")
  let limit = 180
  let scale = 200        // seconds across the bar column
  let bar-width = 7.5cm
  let at(s) = s / scale * bar-width
  let dots(n) = {
    let row(from) = range(from, from + 23).map(k =>
      dot(if k < n { proof-colour } else { undone-colour }, d: 0.5em)).join(h(0.25em))
    stack(dir: ttb, spacing: 0.3em, row(0), row(23))
  }
  let hatched = tiling(size: (6pt, 6pt),
    place(line(start: (0%, 100%), end: (100%, 0%), stroke: 0.7pt + rgb("#9fabae"))))
  let bar(r) = box(width: bar-width, height: 1.3em, {
    let s = num(r.seconds)
    if s == none {
      place(horizon, rect(width: at(limit), height: 100%, fill: undone-colour, stroke: none))
      place(horizon, rect(width: at(limit), height: 100%, fill: hatched, stroke: none))
    } else {
      place(horizon, rect(width: at(s), height: 100%, fill: proof-colour, stroke: none))
      place(horizon, dx: at(s) + 0.4em, [#calc.round(s) s])
    }
  })
  let axis = box(width: bar-width, height: 1.6em, {
    place(top, line(length: 100%, stroke: 0.6pt + rule-colour))
    for (s, label) in ((0, [0 s]), (60, [60 s]), (120, [120 s]), (180, [3 min])) {
      place(top, dx: at(s), line(length: 3pt, angle: 90deg, stroke: 0.6pt + muted))
      place(top, dx: at(s) - 2cm, dy: 0.4em, box(width: 4cm, align(center, text(fill: muted, label))))
    }
  })
  let limit-line = place(dx: at(limit), dy: -0.6em,
    line(length: rows.len() * 2.6em + 0.6em, angle: 90deg, stroke: (paint: muted, thickness: 0.7pt, dash: "dashed")))
  grid(
    columns: 3, column-gutter: 1.2em, row-gutter: 1.3em, align: horizon,
    [], [], limit-line,
    ..rows.map(r => (align(right, text(size: 1.2em, r.date)), dots(num(r.decided)), bar(r))).flatten(),
    [], align(center, [Formulas decided (of 46)]), stack(spacing: 0.3em, axis, align(center, [Time for all 46])),
  )
}

// The lasso of each invalid Figure 11 formula, a dot in the row of its
// length, from 0 at the bottom to the longest at the top, at the first
// version that refuted all 24 and today.
#let lasso-chart() = {
  set text(size: 0.8em, fill: ink)
  let known = history-table("lassos")
  let none-of(n) = (length: str(n), before: "0", after: "0")
  let rows = range(int(known.first().length)).map(none-of) + known
  let widest = calc.max(..rows.map(r => calc.max(num(r.before), num(r.after))))
  let gap = 0.42em
  let d = 0.7em
  let panel-width = widest * (d + gap) + 1em
  let row(n) = box(width: panel-width, height: d, {
    place(horizon, line(length: 100%, stroke: 0.6pt + rule-colour))
    place(horizon, range(int(n)).map(_ => dot(proof-colour, d: d)).join(h(gap)))
  })
  grid(
    columns: 4, column-gutter: 1.2em, row-gutter: 0.6em, align: horizon,
    grid.cell(rowspan: rows.len() + 1, rotate(-90deg, reflow: true, [Lasso length])),
    [], text(size: 1.2em)[Before], text(size: 1.2em)[After],
    ..rows.rev().map(r => (
      align(right, text(size: 1.1em, fill: muted, r.length)), row(num(r.before)), row(num(r.after))
    )).flatten(),
  )
}
