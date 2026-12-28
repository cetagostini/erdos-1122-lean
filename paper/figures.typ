// Drawing helpers adapted from cetagostini/erdos-66-lean (Apache-2.0).
// Replaced the plots with computed increments and a prime-pair matrix for Problem 1122.
// Coordinates are in points, measured from the top left of each drawing.
#let ink = rgb("19394c")
#let blue = rgb("006975")
#let rust = rgb("a3431f")
#let muted = rgb("4a5d67")
#let faint = rgb("c6d3d8")
#let guide = 0.45pt + faint
#let axis = 0.7pt + muted
#let dashed = (paint: muted, thickness: 0.6pt, dash: "dashed")

#let panel(w, h, draw) = block(width: w * 1pt, height: h * 1pt, breakable: false, above: 0pt, below: 0pt, draw())
#let point(x, y) = (x * 1pt, y * 1pt)
#let at(x, y, item) = place(top + left, dx: x * 1pt, dy: y * 1pt, item)
#let segment(x, y, u, v, stroke: guide) = at(0, 0, line(start: point(x, y), end: point(u, v), stroke: stroke))
#let tile(x, y, w, h, fill, stroke: none) = at(x, y, rect(width: w * 1pt, height: h * 1pt, fill: fill, stroke: stroke))
#let disc(x, y, r, color) = at(x - r, y - r, circle(radius: r * 1pt, fill: color))
#let mark(x, y, r, color) = tile(x - r, y - r, 2 * r, 2 * r, color)
#let note(x, y, body, width: 40, color: ink, size: 9pt) = at(x - width / 2, y - 7,
  block(width: width * 1pt, height: 14pt, above: 0pt, below: 0pt,
    align(horizon + center, text(size: size, fill: color, body))))

#let even(n) = int(calc.rem(n, 2) == 0)

#let step-panel(count, y, levels, draw) = panel(236, 132, () => {
  let x(n) = 38 + 180 * (n - 1) / (count - 1)
  for (t, label, stroke) in levels {
    segment(29, y(t), 224, y(t), stroke: stroke)
    note(14, y(t), label, width: 27, size: 8.5pt)
  }
  segment(29, 15, 29, 112, stroke: axis)
  segment(29, 112, 224, 112, stroke: axis)
  for n in range(1, count + 1) {
    segment(x(n), 112, x(n), 115, stroke: axis)
    note(x(n), 124, str(n), width: 10.5, size: 8pt)
  }
  note(22, 8, $Delta f(n)$, width: 42)
  note(230, 124, $n$, width: 10)
  draw(x)
})

#let bump() = {
  let f(n) = calc.ln(n) + even(n) / 2
  let y(t) = 82 - 52 * t
  step-panel(16, y, (
    (1, $+1$, guide), (1 / 2, $+1\/2$, guide), (0, $0$, axis), (-1 / 2, $-1\/2$, dashed),
  ), x => {
    for n in range(1, 17) {
      let end = y(f(n + 1) - f(n))
      let down = even(n) == 1
      let color = if down { rust } else { blue }
      segment(x(n), y(0), x(n), end, stroke: 0.9pt + color)
      if down { mark(x(n), end, 1.8, color) } else { disc(x(n), end, 2, color) }
    }
    disc(128, 8, 2, blue)
    note(149, 8, [Odd $n$], width: 34, size: 8.5pt)
    mark(177, 8, 1.8, rust)
    note(201, 8, [Even $n$], width: 40, size: 8.5pt)
  })
}

#let period() = {
  // Use twice the function values to count the increments exactly.
  let twice-f(n) = 2 * int(calc.rem(n, 3) == 0 and calc.rem(n, 9) != 0) + even(n)
  let steps = range(1, 19).map(n => twice-f(n + 1) - twice-f(n))
  for (k, expected) in ((-3, 2), (-1, 7), (1, 7), (3, 2)) {
    assert(steps.filter(s => s == k).len() == expected, message: "Unexpected increment count in one period.")
  }
  let y(t) = 63 - 28 * t
  step-panel(steps.len(), y, (
    (3 / 2, $+3\/2$, guide), (3 / 4, $+3\/4$, dashed), (0, $0$, axis),
    (-3 / 4, $-3\/4$, dashed), (-3 / 2, $-3\/2$, guide),
  ), x => {
    for (i, k) in steps.enumerate() {
      let u = x(i + 1)
      let end = y(k / 2)
      let spike = calc.abs(k) == 3
      let color = if not spike { muted } else if k > 0 { blue } else { rust }
      segment(u, y(0), u, end, stroke: if spike { 1.35pt + color } else { 0.65pt + color })
      if not spike { disc(u, end, 1.35, color) }
      else if k > 0 { disc(u, end, 2.6, color) }
      else { mark(u, end, 2.35, color) }
    }
    disc(117, 8, 1.35, muted)
    note(137, 8, $plus.minus 1\/2$, width: 30, size: 8.5pt)
    disc(174, 8, 2.6, blue)
    mark(184, 8, 2.35, rust)
    note(205, 8, $plus.minus 3\/2$, width: 30, size: 8.5pt)
  })
}

#let kernel() = panel(236, 136, () => {
  let limit = 30
  let primes = range(2, limit + 1).filter(n =>
    range(2, calc.floor(calc.sqrt(n)) + 1).all(d => calc.rem(n, d) != 0))
  let cell = 10.7
  let x(j) = 34 + cell * (j + 0.5)
  let y(i) = 24 + cell * (i + 0.5)
  let sample(u, v, over) = {
    if over { mark(u, v, 4.25, blue) }
    else { tile(u - 4.25, v - 4.25, 8.5, 8.5, rgb("fbefe7"), stroke: 0.65pt + rust) }
  }
  let mid = (primes.len() - 1) / 2
  note(x(mid), 7, $q$, width: 12)
  note(8, y(mid), $p$, width: 12)
  for (i, p) in primes.enumerate() {
    note(23, y(i), str(p), width: 14, size: 8.5pt)
    note(x(i), 17, str(p), width: cell, size: 8.5pt)
    for (j, q) in primes.enumerate() {
      sample(x(j), y(i), p * q > limit)
    }
  }
  note(193, 52, [Product], width: 64, color: muted)
  sample(166, 68, true)
  note(202, 68, $p q > #limit$, width: 55)
  sample(166, 85, false)
  note(202, 85, $p q <= #limit$, width: 55)
})
