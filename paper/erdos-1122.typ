// Layout adapted from cetagostini/erdos-66-lean (Apache-2.0).
// Changed the title block, section layout and source attachment for Problem 1122.
#import "figures.typ" as plots
#let title = [Large descents of additive functions]
#let repo = "https://github.com/cetagostini/erdos-1122-lean"
#let source(path, body) = link(repo + "/blob/main/" + path, body)
#let checked = "e170e62cb2ad71a7db0f547ed955b65b4540d57d"
#let proof(path, body) = link(repo + "/blob/" + checked + "/" + path, body)
#let gu = "https://hexagonmath.org/pdf/2612.00417v1"
#let earlier = "https://zenodo.org/records/22652136"
#let goldbach = "https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/99902c2bc14b6f097f42b8fc63f0ecc4a78bc697/lean/Conjectures/Erdos"
#let ink = plots.ink
#let gray = rgb("505b61")
#let rule = 0.45pt + rgb("9eabb0")
#let bib(..ns) = text(fill: ink, "[" + ns.pos().map(str).join(", ") + "]")
#let square = box(inset: (left: 3pt), $□$)
// The running head names the first section that starts on the page, or else the section in progress.
#let running = context {
  set text(size: 8.6pt, fill: gray)
  let page = here().page()
  if page > 1 {
    let sections = query(heading.where(level: 1))
    let starting = sections.filter(s => s.location().page() == page)
    let earlier = sections.filter(s => s.location().page() < page)
    let current = if starting.len() > 0 { starting.first().body } else if earlier.len() > 0 { earlier.last().body } else { title }
    [Erdős Problem 1122 #h(1fr) #current]
    v(3pt)
    line(length: 100%, stroke: rule)
  }
}
#set document(title: title, author: "Carlos Trujillo",
  description: "Two Lean 4 proofs of Erdős Problem 1122, one by descent through prime multiples. AI-generated mathematics and exposition.",
  keywords: ("Erdős Problem 1122", "additive arithmetic functions", "lower density", "Lean 4"))
#set page(paper: "a4", columns: 2, margin: (x: 17mm, top: 20mm, bottom: 18mm),
  header: running, footer: align(center, text(9pt, context counter(page).display())))
#set columns(gutter: 19pt)
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.59em, spacing: 0.8em)
#set heading(numbering: "1.1.")
#show heading: set text(font: "Libertinus Serif", fill: ink, size: 13.5pt, weight: "bold", hyphenate: false)
#show heading: set block(above: 16pt, below: 10pt, sticky: true)
#show heading.where(level: 2): set text(size: 11.8pt)
#show heading.where(level: 2): set block(above: 13pt, below: 8pt)
#set figure(kind: image, gap: 5pt)
#set figure.caption(separator: [. ])
#show figure: set block(above: 9pt, below: 10pt)
#show figure.caption: set text(size: 9.3pt, fill: ink)
#show figure.caption: set par(justify: false, leading: 0.46em)
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill: ink)
#show raw: set text(font: ("DejaVu Sans Mono", "New Computer Modern Math", "Libertinus Serif"))

#place(top + center, float: true, scope: "parent", clearance: 12pt)[
  #align(center)[
    #text(size: 19pt, weight: "bold")[#title]
    #v(3pt)
    #text(size: 12.2pt, style: "italic")[A lower-density criterion for Erdős Problem 1122]
    #v(3pt)
    #text(size: 10pt)[January 2027]
  ]
  #v(6pt)
  #block(inset: (x: 13pt))[
    #set align(left)
    #set text(size: 10.5pt)
    *Abstract.* Gu proved that if the fraction of downward steps of an additive function tends to zero, the function is a nonnegative multiple of the logarithm. We give an elementary proof of this result (#link(<descent>)[§9]). By passing to multiples of carefully chosen primes, we avoid the short-interval theorem of Matomäki and Radziwiłł.

    A second argument proves more: the fraction need only come arbitrarily close to zero at arbitrarily large cutoffs. If we count only drops larger than a threshold and repeat the test for every positive threshold, negative multiples also qualify. Lean 4 verifies both arguments.
  ]
  #v(5pt)
  #line(length: 100%, stroke: rule)
]

= Introduction

The number 12 is 3 times 4. If $f$ is additive, that tells us exactly what to write at 12:
$ f(12)=f(3)+f(4). $
It tells us nothing directly about the next value, $f(13)$. Erdős's question concerns just such pairs of neighbors.

An _additive function_ assigns a real number to each positive integer. It satisfies $f(a b)=f(a)+f(b)$ whenever $a$ and $b$ have no common prime factor. That is why we split 12 into 3 and 4 rather than 2 and 6. The natural logarithm obeys this rule and never goes down.

Count a _descent_ whenever $f(n+1)<f(n)$. In 1946 Erdős #bib(1,15) asked whether the proportion of descents can tend to zero unless $f$ is a multiple of the logarithm. Gu #bib(2) proved it cannot.

Count the descents in the first $X$ steps and divide by $X$. For _natural density zero_, this fraction must eventually stay below one in a hundred, then one in a thousand, and so on. For _lower density zero_, it need only fall below each positive tolerance at arbitrarily large cutoffs.

*Theorem A.* An additive function has descents of lower density zero exactly when
$ f(n)=c log n quad "for all" n≥1, quad c≥0. $
In particular, this weak assumption rules out even a single descent.

*Why two proofs?* From a million entries keep the 200,000 at multiples of 5. Subtract $f(5)$ from each. The entry at 15 becomes $f(3)$, the one at 20 becomes $f(4)$, and so on. Only at multiples of 25 can this rule fail.

In #link(<descent>)[§9] we choose a prime in place of 5 so that the shorter list keeps nearly all the spread of the rescaled, bounded values. We can repeat the step because descents are rare at _every_ large cutoff. Lower density alone gives no such guarantee. For that case we use short averages (§1.2).

#colbreak()
*How large are the drops?* Count only drops larger than $δ$. If these have lower density zero for _every_ $δ>0$, then $f(n)=c log n$ for some real $c$, and conversely. Each threshold may use different cutoffs.

*Why allow negative slopes?* The function $-log n$ goes down at every step. But the drop, $log(1+1/n)$, shrinks to zero. Only finitely many drops exceed any fixed positive threshold.

*Why test every threshold?* Add half a unit to $log n$ at each even integer. The result is additive: at most one of two coprime factors can be even. From 2 to 3 the value falls from about 1.19 to 1.10. The extra half disappears, but the logarithm itself rises. The same thing happens at every even step.

#figure(plots.bump(),
  alt: "The first sixteen differences alternate in sign. At the even steps they approach minus one half from above.",
  caption: [Eight of the first sixteen steps go down. The drops approach the dashed line but never reach half a unit. A test set at one half misses them all.],
) <fig-bump>

Write $Δ f(n)=f(n+1)-f(n)$. For $δ≥0$, let $D_(δ)(X)$ count the steps starting at $1≤n≤X$ with $Δ f(n) < -δ$. Then $D=D_0$ counts all descents.

*Corollary B.* If $D(X)/X$ tends to zero, then $f=c log$ with $c≥0$. The conclusion also holds for lower logarithmic density zero, which weights step $n$ by $1/n$.

*Corollary C* (Hildebrand #bib(6)). If $Δ f(n)$ tends to zero on a set of density one, then $f=c log$.


#pagebreak(weak: true)
== The test at primes

The split $12=3×4$ illustrates a general rule: the values at prime powers determine the whole function. Start with the primes alone. How well does a proposed logarithm $c log n$ fit them?

At each prime, square the error and cap it at one. Give the result weight $1/p$, since one integer in $p$ is divisible by $p$. Add these contributions:
$ Σ_(f)(c)=sum_p frac(min{(f(p)-c log p)^2,1},p). $

For the function in @fig-bump, take $c=1$. The only even prime is 2. Its error is one half, so the entire sum is one quarter times one half, or $1/8$.

In general, as we include more primes the running total either approaches a finite number (_converges_) or grows without bound (_diverges_).

*Theorem E.* Suppose this sum diverges for every slope. There is then an absolute fraction $ε_0>0$ such that, for every fixed $δ>0$,
$ D_(δ)(X)>ε_0 X quad "for all sufficiently large" X. $
The starting point can depend on the function and the threshold. The fraction cannot. Applying E to $-f$ gives the same guarantee for rises.

If the sum is finite for some slope, even one wrong value at a prime power can force drops. Their frequency, however, can be much smaller.

*Theorem F.* Exactly one of the following holds.

- *I.* $f=c log$ with $c≥0$. There are no descents.
- *II.* Some $Σ_(f)(c)$ converges and I fails. The lower density of descents is positive, but can be arbitrarily small as $f$ varies.
- *III.* Every $Σ_(f)(c)$ diverges. Theorem E applies.

The even steps in @fig-bump illustrate case II. In case III, no fixed threshold can hide all the drops.

#figure(plots.roadmap(),
  alt: "If no slope gives a finite sum, Theorem E forces frequent large drops. If a slope does, Section 5 detects any mismatch at a prime power.",
  caption: [The prime test decides which argument to use.],
) <fig-roadmap>

#colbreak()
== Why rare drops force a logarithm

*When every sum diverges.* Consider a sequence that stays between $-2$ and $2$. If its upward steps add up to 10, its downward steps must add up to at least 6. Otherwise the endpoints would be more than four units apart.

So for a bounded sequence, knowing how far it falls also tells us how far it can rise. Our function need not be bounded. We divide by a growing scale, subtract a fitted logarithm and cut off the result at two fixed heights. Small drops now cost very little. Even the largest drop costs at most the distance between the two heights.

If large drops are rare, the sequence moves little on average. Most values then lie near the average of their neighbors. But why should averages taken in different places agree?

Cutting off the sum can destroy the product rule. Gu's idea is to cut off each prime's contribution _before_ adding. The resulting sequence stays close to the first in mean square, and its short averages cluster around one common value (§2).

Together these facts leave little room for the values to spread out. Yet the errors at the primes force a definite spread (§3). Section 4 shows that the two bounds are incompatible.

*When one sum is finite.* Subtract the logarithm that gave the finite sum. If anything remains, some prime power must account for it. To see its effect, keep just a finite list of prime powers. The resulting pattern repeats.

Pair two steps so that the chosen prime makes the same contribution to both, while the other contributions cancel. For example, a rise of one might be partly offset by a loss of half a unit. On the other step the same half unit helps instead. The average rise is still one. Section 5 constructs these pairs and shows why the omitted terms cannot hide them all.

#pagebreak(weak: true)
= Short averages

Count the distinct prime factors of each integer. The counts at 10, 11 and 12 are 2, 1 and 2. Their average is $5/3$. Sliding a longer window along the list smooths out much of the jumping.

#figure(plots.shortavg(),
  alt: "The counts jump between zero and three. Their ten-term averages stay closer to the dashed line near 1.8.",
  caption: [Each dot counts the distinct prime factors of one integer. The line averages the last ten counts. In this example averaging cuts the mean squared distance from the dashed line to about a tenth.],
) <fig-shortavg>

Give each prime $p≤X$ a value $v_p$. Count each prime divisor once. For $X≥3$, this gives $z_(v)(12)=v_2+v_3$, even though 2 occurs twice. The sum and its center are
$ z_(v)(n)=sum_(p divides n,p≤X) v_p, quad μ_v=sum_(p≤X) v_p/p. $
Such a sum is _strongly additive_. The center comes from the frequency $1/p$ of multiples of $p$.

*Short-interval estimate (MS).* Fix bounds on $|v_p|$ and $sum_(p≤X) v_p^2/p$. Choose a positive tolerance. For every sufficiently large window length $H$, the mean squared distance of the moving averages from $μ_v$ is at most that tolerance once $X$ is large enough. The same cutoffs work for all allowed weights.

Lean starts with _one_ good length, proved by luo-xiaohui #bib(16) following Gu #bib(2). The three numbers after 8 are also the three ending at 11. This change of viewpoint lets us take blocks from the right.

#figure(plots.windows(),
  alt: "The integers 1 through 11. The last two blocks have length three. The first five terms form the remainder.",
  caption: [If the good length were 3, we could remove two blocks from 11 terms. We leave 5, since a block ending at 5 is too close to the start for the estimate.],
) <fig-windows>

The remainder has less than twice the good length. Its share shrinks as the window grows. Appendix A gives the exact bound and a second derivation from Mangerel's theorem #bib(3).

#colbreak()
= A lower bound for the variance

The moving averages can stay near the center even when individual values are far from it. We measure the spread of those values by the mean squared distance of $z_v$ from $μ_v$.

Suppose divisibility by different primes were independent. Each prime would contribute its own variance to the total. For 5 and 7 this model predicts that one integer in 35 is divisible by both.

Up to 30 we see multiples of 5 and multiples of 7, but no multiple of both. The same problem arises for every pair of distinct primes whose product exceeds the cutoff.

#figure(plots.kernel(),
  alt: "Rows and columns are primes up to thirty. Pairs with product greater than thirty form a staircase in the large-prime corner.",
  caption: [Pairs of primes at $X=30$. The region $p q>30$ accounts for the main correction to independence. Lemma 3.1 treats the diagonal separately.],
) <fig-kernel>

For logarithmic weights the missing pairs can cancel almost all the predicted variance. Compare 29 and 30. One is prime and the other has three prime factors. Yet the weights for 30 add up to
$ log 2+log 3+log 5=log 30, $
nearly the same as $log 29$. This identity works for every integer with no repeated prime factor.

*Theorem 3.4* (cf. Hildebrand #bib(10), Lemma 1). For uniformly bounded weights, the mean square is at least a fraction of the independent prediction, less the contribution along the logarithm and an error tending uniformly to zero.

Appendix B gives the precise inequality. The fraction tends to $1-sqrt(π^2/6-1)$. Lean proves the weaker eventual fraction $1/20$, which suffices. In the next section we fit a logarithm first, so that little of the remaining error points in this direction.

#pagebreak(weak: true)
= Why large drops must occur

Assume every prime sum diverges. Fix a threshold $δ>0$. We prove Theorem E by asking how much spread would remain if too few drops crossed this threshold. Appendices C and D give the estimates.

== Choosing the scale

If we divide by too large a number, we can make every error look small. Following Gu #bib(2), we adjust the scale $s_X$ so that even the best fit at primes up to $X$ leaves a prescribed small error $M$, including a penalty for the slope. Write the best slope as $c_X$ and the remaining errors as
$ u_p=f(p)/s_X-c_X log p. $
As $X$ grows, $s_X$ tends to infinity and $c_X$ tends to zero. The choice of slope also limits how much of the error can look like a logarithm (D.1).

== Two ways to cut off

To _clip_ a number, keep it between $-K$ and $K$ by replacing anything outside by the nearer endpoint. Write $φ_K$ for this operation. Let $a$ be the prime center of the errors of size at most one.

For $G$, subtract the fitted logarithm and $a$ from the rescaled value, then clip. For $Z$, clip each prime error separately, sum over distinct prime divisors, then subtract $a$. With $v_p=φ_(K)(u_p)$ and $z=z_v$,
$ G(n)&=φ_(K)(f(n)/s_X-c_X log n-a), \
  Z(n)&=z(n)-a. $

#figure(plots.clipping(),
  alt: "Adding three and minus two before clipping gives one. Clipping each to the range from minus two to two first gives two minus two, or zero.",
  caption: [Two distinct primes, errors 3 and $-2$, clip limit 2 and center 0. The order changes the answer.],
) <fig-clipping>

== How close are they?

$G$ is bounded, so we can control its movement. $Z$ is a strongly additive sum minus a constant, so §§2–3 apply. To use both facts we must control the difference between them.

Gu's comparison #bib(2), Lemma 5.1, does this in mean square. Appendix C counts how many prime divisors have errors larger than one in magnitude: none, one or several. Taking $K$ large and then $M$ small makes the mean squared difference a small fraction of $M$ for large $X$.

#colbreak()
== Rare drops keep $G$ steady

Between $-K$ and $K$ a drop costs at most $2K$. The drops we do not count cost at most $δ/s_X$ each before the logarithmic correction. That correction contributes at most $|c_X|log X$ in total.

As in §1.2, a bound on falls also bounds rises. If a short stretch has little movement, the last value is close to the average of that stretch. Each step belongs to at most $H$ stretches of length $H$. This bounds the mean square distance between $G$ and its moving average in terms of the proportion of counted drops (D.2).

== How little spread is possible?

Start at $Z(n)$. Move to $G(n)$, replace it by its short average, then switch back to the short average of $Z$. The first and last moves cost little by §4.3. The middle move costs little if drops are rare.

By (MS) the last average lies close in mean square to the common center $μ_v-a$. Adding the four errors bounds the spread of $z$ around $μ_v$ from above.

== How much spread is necessary?

Clipping leaves the small prime errors intact. Even the large ones retain at least one unit of magnitude. The choice of slope in §4.1 makes the logarithmic correction in Theorem 3.4 small. So the prime errors still force a positive amount of spread (D.3).

== The contradiction

Put $κ=1-sqrt(π^2/6-1)$. Choose $K$ large, then $M$ small, then $H$ by (MS). The estimates in D.4 give an absolute $ε_0>0$. If $D_(δ)(X)≤2ε_0 X$ at arbitrarily large cutoffs, the same mean square would have incompatible limiting bounds:

#figure(plots.budget(),
  alt: "The upper bound is eight units for clipping, two for the drops and one for short averages, for a total of eleven. The lower bound is twelve.",
  caption: [Each unit is $κ M\/32$. The upper bound allows at most 11 units. The prime errors require at least 12.],
) <fig-budget>

Thus $D_(δ)(X)>ε_0 X$ eventually. The choices of $K,M,H$ and $ε_0$ do not depend on $f$ or $δ$.#square

*Variable thresholds.* The same bound holds for nonnegative $δ_X$ with $δ_X/s_X→0$. The scale depends on $f$. This extension is not formalized.

#pagebreak(weak: true)
= How one prime power forces drops

Now suppose the sum is finite at slope $c$. Subtract that logarithm: $g=f-c log$. If $g$ is nonzero, some prime power must have a nonzero value.

*Theorem R.* Suppose $Σ_(f)(c)$ is finite. If drops larger than $δ$ have lower density zero for every $δ>0$, then $f=c log$ with this same $c$.

This also follows from the difference law #bib(1,6). Counting residues gives a sharper statement.

*Proposition (local bound).* Suppose $a=|g(p^j)|>0$ for a prime $p$ and $j≥1$. For each $0<δ<a$, the rises larger than $δ$ and the drops larger than $δ$ each have lower density at least
$ frac(p-1,2p^(j+1)). $
Pairing residue classes gives the factor $1/2$ (cf. #bib(6,13)). Section 7 gives equality.

#figure(plots.partners(),
  alt: "On the steps from five to six and fourteen to fifteen, the contribution from three rises by one. The parity contribution rises by half on one step and falls by half on the other.",
  caption: [Give one point for a multiple of 3 but not 9, and half a point for an even number. Both steps gain one point from 3. Parity adds half a point to the first step and takes it from the second.],
) <fig-partners>

== Periodic approximation

For the rule in @fig-partners we only need the remainders after division by 9 and by 2. Those remainders repeat every 18 steps.

For a general $g$, choose integers $y≥p$, $k>j$. For each prime $q≤y$, let $q^l$ be its highest power dividing $n$. Keep $L_(q)(n)=g(q^l)$ if $l<k$, and put zero otherwise. This depends only on the remainder modulo $q^k$. The pattern repeats with period $W$, where
$ W=product_(q≤y) q^k, quad L=sum_(q≤y)L_q, quad R=g-L. $
Reflection replaces the step $(n,n+1)$ by $(-n-1,-n)$. Changing signs preserves divisibility, so this swaps the two values of each $L_q$ and reverses the change.

== Reflection in residue classes

Take $p=y=3$ and $k=2$, so $W=36$. Why pair 5 with 14? They agree modulo 9, and $5+14+1=20$ is divisible by 4. Thus 14 is the reflection of 5 modulo 4. The model omits the half point at multiples of 4, but neither step in @fig-partners touches one.

Take steps where $p^j$ divides $n+1$ but $p^(j+1)$ does not. Their proportion is $1/p^j-1/p^(j+1)$. Since $p$ cannot divide $n$, the change at $p$ is $g(p^j)$.

Keep $n$ fixed modulo $p^k$ and replace it by $-1-n$ modulo every other $q^k$ in $W$. The Chinese remainder theorem gives a unique partner $ι n$ modulo $W$. Pairing twice returns to $n$. All other primes cancel, so
$ Δ L(n)+Δ L(ι n)=2 g(p^j). $
At least one step in each pair has the sign of $g(p^j)$ and size at least $a$. A step paired with itself has exactly that change. Reflecting at all primes gives just as many steps with the opposite sign.

== The remaining primes

The omitted terms $R$ can be large. We only need their changes to be small on most steps. For fixed $η>0$, the upper density of steps with $|Δ R|>η$ tends to zero as $y,k→∞$. Appendix D proves this with the fourth moment bound of Lemma 2.3.

Take $η=(a-δ)/3$. For large $n$ the change of $c log n$ is smaller than $η$. Outside the exceptional steps the remainder costs at most another $η$. So each selected change keeps its sign and has size at least $a-2η>δ$. Take lower densities with the period fixed, then let $y,k$ tend to infinity. This proves the local bound, and hence Theorem R.#square

= Proofs of Theorems A and F

Suppose drops above each positive threshold have lower density zero. Theorem E rules out divergence at every slope. For a slope where the sum converges, Theorem R gives $f=c log$. Conversely $c log(1+1/n)→0$, so each positive threshold is exceeded only finitely often. Counting all descents excludes exactly the negative slopes. This proves A.

For F, divergence at every slope gives case III. Otherwise A separates cases I and II. Section 7 shows why case II has no uniform positive bound.

*Corollaries B and C.* Let $A$ be the set of descents. If $D(t)≥b t$ eventually, partial summation gives
$ sum_(n≤X,n∈A) 1/n &= D(X)/X+integral_1^X D(t)/t^2 dif t \
                     &≥ b log X-O(1). $
Divide by $log X$ and take lower limits. The lower logarithmic density is at least the lower natural density, so A gives B. In C, all but finitely many drops above any fixed positive threshold lie outside the given set of density one. Apply A again.#square

#pagebreak(weak: true)
= Sharpness and examples

*Small positive densities.* Replace the even numbers in @fig-bump by the multiples of a prime $p$. Add $t>log(1+1/p)$ at those multiples:
$ f(n)=log n+t bold(1)_(p divides n). $
With $p=101$ and $t=1/2$, there is just one drop every 101 steps. In general the extra $t$ disappears at each multiple of $p$. The rising logarithm recovers part of this loss, so the density of descents is $1/p$ but none exceeds $t$. Only $p$ contributes to $Σ_(f)(1)$. Taking $p$ large proves the claim in case II. For a related completely additive example see Mangerel #bib(3), §1.2.1.

*Equality in the local bound.* Take $c=0$ and
$ f(n)=bold(1)_(3∥ n)+1/2 bold(1)_(2 divides n). $
Give one point to multiples of 3 that are not multiples of 9. Give half a point to even numbers. Here $f(3)=1$ and the prime sum converges. A change exceeds $3/4$ in size only when the two contributions move together. Compare the two steps in @fig-partners with the full period below.

#figure(plots.period(),
  alt: "Over one period of eighteen steps there are jumps of three halves at five and eleven, drops of three halves at six and twelve, and fourteen changes of magnitude one half.",
  caption: [At threshold $3/4$ we count only the rises at $5,11$ and the drops at $6,12$. Each density is $2/18=1/9$, exactly the bound in §5 for $p=3$, $j=1$. The same holds for $1/2≤δ<1$.],
) <fig-period>

*Dependence on $f$.* Count only the distinct prime factors above $Y≥2$. Each prime sum diverges since its capped numerator is eventually one, yet $D(Y)=0$. Thus the cutoff in Theorem E must depend on $f$.

#colbreak()
= What Lean checks

Lean checks a proof for all inputs, not a sample of numerical cases. It proves (MS), Theorems A, E, F and R, and Corollaries B and C. For (MS) it uses the blocks in @fig-windows. It neither assumes nor proves Mangerel's theorem.

The #proof("Challenge.lean")[statement file] imports only Mathlib. The #proof("Solution.lean")[solution] imports #proof("Erdos1122/MainTheorems.lean")[the proofs]. The ten declarations are in `Erdos1122.Main`.

#block[
  #set text(size: 9pt)
  #set par(justify: false, leading: 0.5em)
  #table(columns: (1fr, auto), stroke: none, inset: (x: 2pt, y: 3.1pt),
    table.hline(stroke: rule), [*Declaration*], [*Result*], table.hline(stroke: rule),
    [`meanSquare`], [(MS)],
    [`erdos_1122`], [Problem 1122, §9],
    [`corollaryB`], [B, with $c≥0$],
    [`theoremA`], [A],
    [`theoremA_nonneg`], [A, all descents],
    [`theoremE`], [E],
    [`theoremF`], [F],
    [`theoremF_caseII_arbitrarily_small`], [§7, case II],
    [`theoremA_every_delta_needed`], [@fig-bump],
    [`theoremR`], [R], table.hline(stroke: rule))
]

Row two uses the #proof("Erdos1122/Descent/Proof.lean")[prime-multiple proof] of §9. At a positive integer cutoff $b$, Formal Conjectures #bib(14) counts $D(b-1)/b$, independent of $f(0)$. It asks only for a real slope. Both proofs give more: `Descent.natural_density` proves $c≥0$ without (MS), and row three proves the same result using (MS).

Lean also proves the lower and logarithmic density forms of B, Lemma 2.2 and Theorem 3.4. It uses $σ≤19/20$ for large $X$ and proves (MS) without the rate in Lemma 2.5. An earlier deduction of (MS) from the real case of Theorem 2.4 remains for comparison; none of the ten declarations uses it.

The proof of R in Lean uses reflection but does not give the sharp factor in §5. The variable threshold, equality example and delayed cutoff also belong only to the written proof.

Both proofs use Gu's normalization and clipping, the variance estimate and Theorem R. Of the 25 modules in `Intervals/`, §9 uses just two, for counting residue classes and estimating small-prime sums.

The #link(repo + "/actions/runs/53196077113")[Palomar preflight] for #link(repo + "/tree/" + checked)[commit `e170e62`] passed. Lean 4.37.1, con-ron and NanoDa accepted all ten proofs with only `propext`, `Classical.choice` and `Quot.sound` permitted. This checks the formal implications, not the exposition or priority.

#pagebreak(weak: true)
= A second proof for natural density <descent>

We now prove Erdős's original result without (MS). The key is to shorten the list without losing its spread. The assumption that descents are rare at _every_ large cutoff lets us do this repeatedly.

Suppose $D(X)=o(X)$ and every prime sum diverges. Freeze the scale, slope and prime errors of §4.1 at one large $X$. Allow the center $a$ to move:
$ G_(a)(n)=φ_(K)(f(n)/s_X-c_X log n-a). $
At the original center the variance is at least $κ M\/8-o(1)$ by §§4.3 and 4.6. We show that this much spread cannot persist.

*Keep every $p$th entry.* In the example on page 1, every fifth entry of the shorter list was exceptional. For a general prime $p$, whenever $p$ does not divide $m$,
$ G_(a)(p m)=G_(a-u_p)(m). $

We cannot insist on 5. We need a prime for which the selected entries have nearly the same mean _and_ mean square as the full list. Then the variance hardly changes. Because the list moves little on average, counting multiples gives such a prime $Y^(1\/8)<p≤Y^(1\/4)$ at each cutoff $Y$ we use (E.2–3). At most a fraction $1/p$ of the selected entries have $p$ dividing $m$.

#figure(plots.cutoffs(),
  alt: "The ranges of large primes at the initial cutoff and after eleven and twenty-two moves are disjoint.",
  caption: [Each step reduces $Y$ to $Y/p$. Even at the slowest rate, after 11 moves the new cutoff is below the old $Y^(1\/4)$. No prime appears in two colored ranges.],
) <fig-cutoffs>

The ranges share a total capped error of at most $M$. Among $k$ disjoint ranges, one carries at most $M/k$. There the smaller primes have little correlation with $G_a$, and the larger ones carry little error. For small $M$ and large fixed $k$, E.5 bounds the variance by $κ M\/32+o(1)$, contradicting the starting bound.

So some prime sum converges. Theorem R gives $f=c log$, since large drops are descents. A negative slope descends at every step, so $c≥0$.#square

*How Lean checks it.* The #proof("Erdos1122/Descent/Chain.lean")[formal proof] adds up the cost instead. If the spread persists, each fresh range costs at least a fixed positive amount. Eventually the total exceeds $M$. See #link(<appendix-e>)[Appendix E] for the estimates.

#colbreak()
= Sources, authorship and review

#block[
  #set text(size: 10.4pt)
  *Earlier results.* Erdős #bib(1), p. 3, posed both density questions. His Theorems VII and IX concern bounded prime values. For such values with $sum_p f(p)^2/p=∞$, the joint Gaussian assertion in IX, stated without proof, gives density $1/2$ for drops above each fixed threshold. Theorem E imposes no size restriction.

  Kátai #bib(7) studied logarithmically weighted averages of $|Δ f|$ and cited an earlier interval criterion of Wirsing. Both control changes of either sign. Mangerel #bib(3), Corollary 1.7, proved rigidity for completely additive functions under a prime-tail condition and $D(X)≪X/(log X)^(2+α)$, $α>0$.

  Gu #bib(2) proved the natural-density result for all additive functions. Mangerel #bib(4), Theorem 3.1, applies a variant of Gu's argument along a subsequence. Applied to $exp f$, it gives convergence of some $Σ_(f)(c)$ if drops above a fixed positive threshold have logarithmic density zero: each local maximum with the corresponding factor entails such a drop. Yu #bib(5) assumes an additional concentration bound.

  The earliest unconditional Lean proof of Problem 1122 we found is luo-xiaohui's #bib(16), dated 4 December 2026. It builds on kingsznhone's analytic library for Problem 1201, which credits OpenAI's Lean developments #bib(18), a `MertensClassical` development credited to PrimeNumberTheoremAnd #bib(20) and Chojecki's application #bib(19) of Matomäki and Radziwiłł #bib(17). We port its good-length estimate, not its final argument.

  We use Gu's normalization and truncation. Our alternative to Ruzsa's estimate #bib(8) draws on #bib(10,11,12). The Plasma AI review #bib(13) also gives the matrix argument, a direct proof of summability and the tail estimate. We claim no priority for these methods, for Problem 1122 or for its formal proof.
]
#block[
  #set text(size: 10.4pt)
  *Authorship.* Carlos Trujillo directed the work and is responsible for this release. AI agents in Oh My Pi developed the arguments, wrote the new Lean code and prepared the text and figures. No independent human peer review is claimed.

  Claude Opus 5.5 and GPT-6.2 Sol produced and reviewed the initial development. GPT-6.1 Terra audited the process. GPT-6.3 Astra led the publication revision, including the local bound. GPT-6.3 Astra and GPT-6.2 Sol added the port of #bib(16), the two window lemmas and §9, then formalized §9. Claude Opus 5.5 integrated the earlier results into this paper. Most Lean lines come from #bib(16), whose commits name no model; #bib(18) credits an unnamed OpenAI model. The #source("formalization.yaml")[metadata] records the roles and limitations.
]

#pagebreak(weak: true)
#heading(numbering: none)[References]
#block[
  #set text(size: 10.1pt)
  #set par(justify: false, leading: 0.54em)
  #set enum(numbering: "[1]", spacing: 7pt)
  + P. Erdős. #link("https://users.renyi.hu/~p_erdos/1946-06.pdf#page=3")[On the distribution function of additive functions]. _Ann. of Math._ (2) *47* (1946), 1–20. Conjectures on p. 3; Theorems IX and X on p. 17. #link("https://doi.org/10.2307/1969031")[doi:10.2307/1969031].
  + Q. Gu. #link(earlier)[Almost everywhere monotone additive functions]. Zenodo v2 (September 2026), credited there to Anonymous. Includes the original Lean archive. #link(gu)[Revised paper], Hexagon 2612.00417v1 (December 2026). Lemma numbers refer to Zenodo.
  + A. P. Mangerel. #link("https://doi.org/10.1007/s11139-022-00623-y")[Additive functions in short intervals, gaps and a conjecture of Erdős]. _Ramanujan J._ *59* (2022), 1023–1090. See #link("https://arxiv.org/pdf/2108.12351v1#page=2")[Theorem 1.1 and Remark 1.2].
  + A. P. Mangerel. #link("https://arxiv.org/abs/2610.08424v2")[On Sárközy's local extrema conjectures]. arXiv:2610.08424v2 (2026), §1.1, Theorem 3.1, Lemma 3.7 and Appendix A.
  + Y. Yu. #link("https://doi.org/10.5281/zenodo.24730845")[Erdős Problem 1122: a concentration bound and a subsequence rigidity criterion]. Zenodo (December 2026).
  + A. Hildebrand. #link("https://doi.org/10.1090/S0002-9947-1988-0965752-X")[An Erdős–Wintner theorem for differences of additive functions]. _Trans. Amer. Math. Soc._ *310* (1988), 257–276, Theorem 1 and corollary.
  + I. Kátai. #link("https://doi.org/10.5486/PMD.1978.25.3-4.10")[On additive functions]. _Publ. Math. Debrecen_ *25* (1978), 251–257.
  + I. Z. Ruzsa. #link("https://doi.org/10.1007/978-3-0348-5438-2_50")[On the variance of additive functions]. In _Studies in Pure Mathematics_, Birkhäuser (1983), 577–586.
  + P. D. T. A. Elliott. #link("https://doi.org/10.4153/CJM-1980-068-0")[High-power analogues of the Turán–Kubilius inequality, and an application to number theory]. _Canad. J. Math._ *32* (1980), 893–907.
  + A. Hildebrand. #link("https://doi.org/10.1007/BF01214818")[An asymptotic formula for the variance of an additive function]. _Math. Z._ *183* (1983), 145–170.
  + J. Kubilius. #link("https://doi.org/10.1007/BF00968593")[Estimating the second central moment for strongly additive arithmetic functions]. _Lithuanian Math. J._ *23* (1983), 61–69.
  + J. Kubilius. #link("https://doi.org/10.1007/BF00966361")[Estimating the second central moment for any additive arithmetic functions]. _Lithuanian Math. J._ *23* (1984), 183–189.
  #colbreak()
  #set enum(start: 13)
  + Plasma AI. #link("https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/arithmetic_functions/E1122/claims/evidence/verify/whole_claim/report.md")[Adversarial review of Problem 1122]. GPT-6 review of Gu's written proof, 22 December 2026.
  + The Formal Conjectures Authors. #link("https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1122.lean")[Problem 1122] and #link("https://github.com/google-deepmind/formal-conjectures/blob/4266d98adf3e3ffbebdf6ae441395ca64205cc0a/FormalConjecturesForMathlib/Data/Set/Density.lean")[density definitions], Google DeepMind, Apache-2.0.
  + T. F. Bloom. #link("https://www.erdosproblems.com/1122")[Erdős Problem 1122]. Accessed 28 December 2026.
  + luo-xiaohui and kingsznhone. #link(goldbach)[`P1122.lean` and `P1201.lean`], goldbach-proofs, revision 99902c2b (December 2026), Apache-2.0. We use `weak_mangerel_short_interval`.
  + K. Matomäki and M. Radziwiłł. #link("https://annals.math.princeton.edu/2016/183-3/p06")[Multiplicative functions in short intervals]. _Ann. of Math._ (2) *183* (2016), 1015–1056.
  + OpenAI. #link("https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6")[Mathematical manuscripts and proof artifacts], Lean library, revision 3344da59.
  + P. Chojecki. #link("https://www.ulam.ai/research/erdos1201.pdf")[A note on Erdős Problem 1201]. 30 April 2026.
  + A. Kontorovich, T. Tao and contributors. #link("https://github.com/AlexKontorovich/PrimeNumberTheoremAnd")[PrimeNumberTheoremAnd], Lean project. Credited in `P1201.lean` for `MertensClassical`; no revision given upstream.
]

#heading(numbering: none)[Reproducibility]
#block[
  #set text(size: 10pt)
  The attached `erdos-1122-lean.zip` contains the #link(repo)[Lean project], licences, workflow and paper sources. Extract with `pdfdetach -saveall erdos-1122.pdf`. Unzip and run `lake exe cache get`, then `lake build` with Lean 4.37.1. The manifest pins Mathlib at `58f6e1ab`. `CampaignCheck.lean` checks the unconditional types and axioms. Run `python3 paper/build.py` with Typst 0.15.1 to rebuild this PDF.
]
#text(size: 10pt)[The paper and project are licensed under #source("LICENSE")[Apache-2.0]. The #source("LICENSES/README.md")[material from Gu's archive] retains #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0].]
#v(6pt)
#let digest = sys.inputs.at("source-digest")
#text(size: 8.6pt, fill: gray)[Supplement SHA-256 \ #raw(digest.slice(0, 32)) \ #raw(digest.slice(32))]
#set page(columns: 1, margin: (x: 20mm, top: 20mm, bottom: 18mm))
#set par(leading: 0.63em, spacing: 0.95em)
#include "estimates.typ"

#pdf.attach("/erdos-1122-lean.zip", read("/.lake/paper/erdos-1122-lean.zip", encoding: none),
  mime-type: "application/zip", relationship: "supplement",
  description: "Lean project, verification workflow and report, licences and Typst paper sources")
