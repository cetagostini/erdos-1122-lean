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

// Number of distinct prime factors, by trial division.
#let omega(n) = {
  let m = n
  let count = 0
  let d = 2
  while d * d <= m {
    if calc.rem(m, d) == 0 {
      count += 1
      while calc.rem(m, d) == 0 { m = calc.quo(m, d) }
    }
    d += 1
  }
  if m > 1 { count += 1 }
  count
}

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

// Both the paired steps and the full period use this same score in half units.
#let three(n) = int(calc.rem(n, 3) == 0 and calc.rem(n, 9) != 0)
#let twice-f(n) = 2 * three(n) + even(n)

#let period() = {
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

// How the two cases of the proof combine.
#let roadmap() = panel(236, 106, () => {
  let box(x, y, w, h, body, color) = {
    tile(x, y, w, h, color.lighten(85%), stroke: 0.7pt + color)
    at(x, y, block(width: w * 1pt, height: h * 1pt, inset: 3pt, {
      set par(justify: false, leading: 0.45em)
      align(horizon + center, text(size: 8.3pt, fill: ink, body))
    }))
  }
  let arrow(x, y, u, v) = {
    segment(x, y, u, v, stroke: 0.8pt + muted)
    let (dx, dy) = (u - x, v - y)
    let len = calc.sqrt(dx * dx + dy * dy)
    let (ex, ey) = (dx / len, dy / len)
    segment(u, v, u - 5 * ex + 2.6 * ey, v - 5 * ey - 2.6 * ex, stroke: 0.8pt + muted)
    segment(u, v, u - 5 * ex - 2.6 * ey, v - 5 * ey + 2.6 * ex, stroke: 0.8pt + muted)
  }
  box(2, 2, 112, 24, [Every sum diverges], blue)
  box(122, 2, 112, 24, [One sum is finite], rust)
  box(2, 36, 112, 30, [§4. A fixed share of drops above any threshold], blue)
  box(122, 36, 112, 30, [§5. A mismatch at a prime power forces drops], rust)
  box(38, 80, 160, 24, [§6. Only logarithms pass every test], ink)
  arrow(58, 26, 58, 35)
  arrow(178, 26, 178, 35)
  arrow(58, 66, 92, 79)
  arrow(178, 66, 144, 79)
})

#let shortavg() = panel(236, 112, () => {
  let N = 100
  let H = 10
  let w = range(1, N + 1).map(omega)
  let center = range(2, N + 1).filter(p => omega(p) == 1 and range(2, p).all(d => calc.rem(p, d) != 0)).map(p => 1 / p).sum()
  let avg(n) = w.slice(n - H, n).sum() / H
  let x(n) = 36 + 186 * (n - 1) / (N - 1)
  let y(t) = 88 - 20 * t
  for t in range(0, 4) {
    segment(29, y(t), 224, y(t), stroke: guide)
    note(19, y(t), str(t), width: 14, size: 8.5pt)
  }
  segment(29, 22, 29, 94, stroke: axis)
  segment(29, 94, 224, 94, stroke: axis)
  for n in (1, 25, 50, 75, 100) {
    segment(x(n), 94, x(n), 97, stroke: axis)
    note(x(n), 104, str(n), width: 18, size: 8pt)
  }
  note(236, 104, $n$, width: 10)
  segment(29, y(center), 224, y(center), stroke: dashed)
  for n in range(1, N + 1) { disc(x(n), y(w.at(n - 1)), 1.05, blue) }
  for n in range(H, N) {
    segment(x(n), y(avg(n)), x(n + 1), y(avg(n + 1)), stroke: 1.15pt + rust)
  }
  disc(36, 9, 1.6, blue)
  note(57, 9, $ω(n)$, width: 30, size: 8.5pt)
  segment(84, 9, 98, 9, stroke: 1.15pt + rust)
  note(135, 9, [average of last 10], width: 70, size: 8.5pt)
  segment(178, 9, 192, 9, stroke: dashed)
  note(213, 9, [center], width: 34, size: 8.5pt)
})

// The same two errors, cut off in different orders.
#let clipping() = panel(236, 68, () => {
  for (i, label, first, second, result, color) in (
    (0, $G$, [add: $3-2=1$], [clip 1], $1$, blue),
    (1, $Z$, [clip: $2$ and $-2$], [add $2-2$], $0$, rust),
  ) {
    let y = 18 + i * 32
    note(12, y, label, width: 20, color: color, size: 10pt)
    tile(27, y - 11, 80, 22, color.lighten(88%))
    note(67, y, first, width: 80)
    note(118, y, $arrow.r$, width: 20, color: muted)
    tile(129, y - 11, 59, 22, color.lighten(88%))
    note(158, y, second, width: 59)
    note(199, y, $arrow.r$, width: 20, color: muted)
    disc(221, y, 11, color)
    note(221, y, result, width: 18, color: white, size: 10pt)
  }
})

// The two changes have the same midpoint. The short half-unit segment reverses.
#let partners() = panel(236, 92, () => {
  let x(t) = 68 + 96 * t
  for (t, label) in ((0, $0$), (0.5, $+1\/2$), (1, $+1$), (1.5, $+3\/2$)) {
    segment(x(t), 18, x(t), 69, stroke: if t == 1 { dashed } else { guide })
    note(x(t), 9, label, width: 38)
  }
  for (i, n) in (5, 14).enumerate() {
    let y = 30 + 26 * i
    let rise = three(n + 1) - three(n)
    let change = (twice-f(n + 1) - twice-f(n)) / 2
    note(26, y, $#n arrow.r #(n + 1)$, width: 50)
    segment(x(0), y - 3, x(rise), y - 3, stroke: 3pt + blue)
    segment(x(rise), y - 3, x(rise), y + 3, stroke: 1pt + muted)
    let tip = x(change)
    let shoulder = if change > rise { tip - 6 } else { tip + 6 }
    segment(x(rise), y + 3, tip, y + 3, stroke: 2pt + rust)
    for dy in (-4, 4) {
      segment(shoulder, y + 3 + dy, tip, y + 3, stroke: 1.6pt + rust)
    }
  }
  segment(15, 82, 28, 82, stroke: 3pt + blue)
  note(67, 82, [from prime 3], width: 73)
  segment(125, 82, 138, 82, stroke: 2pt + rust)
  note(180, 82, [from parity], width: 75)
})

// Variance bookkeeping of §4.7 in units of κM/32.
#let budget() = panel(236, 100, () => {
  let u = 13.4
  let x0 = 60
  let row(y, parts) = {
    let s = 0
    for (len, fill, label) in parts {
      tile(x0 + s * u, y, len * u - 0.8, 16, fill)
      note(x0 + (s + len / 2) * u, y + 8, label, width: len * u, color: white, size: 8.5pt)
      s += len
    }
  }
  note(30, 34, [upper bound], width: 58, size: 8.5pt)
  note(30, 66, [lower bound], width: 58, size: 8.5pt)
  note(x0 + 4 * u, 15, [clipping], width: 60, size: 8.5pt, color: blue)
  note(x0 + 9 * u, 15, [drops], width: 26, size: 8pt, color: rust)
  note(x0 + 10.9 * u, 15, [MS], width: 22, size: 8pt, color: muted)
  row(26, ((8, blue, [8]), (2, rust, [2]), (1, muted, [1])))
  row(58, ((12, ink, [12]),))
  for k in (11, 12) {
    segment(x0 + k * u, 22, x0 + k * u, 80, stroke: dashed)
  }
  segment(x0, 84, x0 + 12.6 * u, 84, stroke: axis)
  for k in (0, 11, 12) {
    segment(x0 + k * u, 84, x0 + k * u, 87, stroke: axis)
    note(x0 + k * u, 94, str(k), width: 14, size: 8pt)
  }
})

// Cutoffs Y on a logarithmic scale of log Y. Each move multiplies log Y by at most 7/8.
#let cutoffs() = panel(236, 108, () => {
  let x(t) = 218 + 30 * t
  let step = calc.log(8 / 7, base: 2)
  let base = 68
  segment(x(-6.45), base, x(0.2), base, stroke: axis)
  for i in range(0, 34) {
    let t = -i * step
    segment(x(t), base - 3, x(t), base + 3, stroke: 0.5pt + muted)
  }
  note(x(-3.1), 12, [prime ranges $(Y^(1\/4), Y]$], width: 140, size: 8.5pt)
  for (j, (i, color, label)) in ((0, blue, $X$), (11, rust, $Y_(11)$), (22, ink, $Y_(22)$)).enumerate() {
    let t = -i * step
    tile(x(t - 2), 28, 60, 13, color.lighten(65%), stroke: 0.7pt + color)
    segment(x(t), 41, x(t), base, stroke: (paint: color, thickness: 0.6pt, dash: "dotted"))
    disc(x(t), base, 2.6, color)
    note(x(t), base + 13, label, width: 26, size: 8.5pt)
  }
  note(x(-3.1), 99, [$log Y$ on a logarithmic scale; each move goes left], width: 200, size: 8pt, color: muted)
})

// Read from the right: a full block must end at or beyond 2h.
#let windows() = panel(236, 55, () => {
  let cell = 21
  let x(i) = 3 + i * cell
  for (a, b, label, color) in (
    (0, 5, [5 left over], muted), (5, 8, [next 3], blue), (8, 11, [last 3], blue)
  ) {
    for i in range(a, b) {
      tile(x(i), 4, cell - 2, 20, color.lighten(if a == 0 { 86% } else { 75% }))
      note(x(i) + 9.5, 14, str(i + 1), width: 18, color: ink, size: 9.5pt)
    }
    let pen = 0.8pt + color
    segment(x(a), 31, x(b) - 2, 31, stroke: pen)
    for t in (x(a), x(b) - 2) { segment(t, 28, t, 31, stroke: pen) }
    note((x(a) + x(b)) / 2 - 1, 43, label, width: x(b) - x(a), color: color)
  }
})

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
