// Layout adapted from cetagostini/erdos-66-lean (Apache-2.0).
// Changed the title block, section layout and source attachment for Problem 1122.
#import "figures.typ" as plots
#let title = [Large descents of additive functions]
#let repo = "https://github.com/cetagostini/erdos-1122-lean"
#let source(path, body) = link(repo + "/blob/main/" + path, body)
#let checked = "3751e724821109afaa7b18ed9098a7466267789b"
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
  description: "AI-generated mathematics and exposition. Lean 4 proof with no analytic hypothesis.",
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
    #text(size: 10pt)[December 2026]
  ]
  #v(6pt)
  #block(inset: (x: 13pt))[
    #set align(left)
    #set text(size: 10.5pt)
    *Abstract.* A descent occurs when a function takes a smaller value at the next integer. Erdős asked whether an additive function must be a multiple of the logarithm if the proportion of descents tends to zero. Gu proved that it must. We show that it suffices for the proportion to tend to zero along a subsequence. Counting all descents gives exactly the nonnegative multiples of the logarithm. Counting only drops above a threshold, and imposing the condition for every positive threshold, gives all real multiples. For other functions we bound the frequency of descents by examining their values at primes and prime powers. Lean checks the main theorems using only its standard axioms. For Erdős's original question we also give a second, more elementary proof.
  ]
  #v(5pt)
  #line(length: 100%, stroke: rule)
]

= Introduction

A real additive function obeys a rule about products: $f(a b)=f(a)+f(b)$ whenever the positive integers $a$ and $b$ have no common prime factor. A descent, by contrast, compares two neighbors: $f(n+1)<f(n)$. We study what the frequency of these descents tells us about $f$.

The logarithm satisfies the product rule and never decreases. In 1946 Erdős #bib(1,15) asked whether the only real additive functions whose descents have density zero are multiples of the logarithm. Gu #bib(2) proved that they are.

Count the descents up to $X$ and divide by $X$. Density zero means that for any tolerance, however small, this proportion stays below it from some point on. For _lower density zero_, the proportion need only fall below that tolerance at arbitrarily large values of $X$. We do not assume that it stays there.

*Theorem A.* An additive function has descents of lower density zero if and only if $f(n)=c log n$ for every $n≥1$, with $c≥0$.

There is a second form of the result. Fix a positive threshold $δ$ and count only drops of more than $δ$. If these have lower density zero for _every_ $δ>0$, then $f(n)=c log n$ for some real $c$, and conversely. The cutoffs may depend on $δ$.

The difference in sign comes from a simple example. The function $-log n$ decreases at every step, but the size of the drop is $log(1+1/n)$, which tends to zero. Only finitely many drops exceed any fixed positive threshold.

#colbreak()
The word _every_ is necessary. Add one half to $log n$ at each even integer. The result is additive because at most one of two coprime factors can be even. At an even step the extra half disappears, while the logarithm increases by less than half. At the next step both terms increase.

#figure(plots.bump(),
  alt: "The first sixteen differences alternate in sign. At the even steps they approach minus one half from above.",
  caption: [Each point shows the change from $n$ to $n+1$. Half the steps are descents, but none exceeds $1/2$ in size.],
) <fig-bump>

Write $Δ f(n)=f(n+1)-f(n)$. For $δ≥0$, let
$ D_(δ)(X)=hash {1≤n≤X:Δ f(n) < -δ}. $
Thus $D=D_0$ counts all descents. The condition in the second part of Theorem A is
$ liminf_(X→∞) frac(D_(δ)(X),X)=0 quad "for every" δ>0. $

Two consequences connect the theorem to the original questions in #bib(1).

*Corollary B.* If $D(X)=o(X)$, then $f=c log$ with $c≥0$. The conclusion still holds if the descents have lower logarithmic density zero, where each integer $n$ has weight $1/n$.

*Corollary C* (Hildebrand #bib(6)). If $Δ f(n)→0$ on a set of density one, then $f=c log$.

Lean checks these results and those of §1.1 using only its standard axioms (§8). Section 9 gives a second, more elementary proof of the natural-density case of B.

#pagebreak(weak: true)
== The test at primes

Additivity lets us recover $f$ from its values on prime powers. For example, $f(12)=f(4)+f(3)$. We begin with the primes alone. For a proposed slope $c$, compare $f(p)$ with $c log p$ by forming the sum
$ Σ_(f)(c)=sum_p frac(min{(f(p)-c log p)^2,1},p). $
The weight $1/p$ is the proportion of integers divisible by $p$. We cap the squared error at one, so even a large error contributes at most $1/p$. In @fig-bump, for example, the slope $c=1$ fits every prime except 2. The sum then has just one nonzero term.

If the sum diverges for every slope, we can give a lower bound for the frequency of large descents.

*Theorem E.* There is an absolute $ε_0>0$ such that if $Σ_(f)(c)=∞$ for every $c∈ℝ$, then for each $δ>0$,
$ D_(δ)(X)>ε_0 X quad (X≥X_(0)(f,δ)). $
Raising $δ$ may postpone the point from which the bound holds, but it does not lower $ε_0$. Changing $f$ does not lower it either, as long as every prime sum diverges. Applying the theorem to $-f$ gives the same bound for rises.

Convergence leaves a different possibility. A single prime power can still disagree with the proposed logarithm. Section 5 shows how this forces descents, even if they occur much less often than in Theorem E.

*Theorem F.* Exactly one of the following holds.

- *I.* $f=c log$ with $c≥0$. There are no descents.
- *II.* Some $Σ_(f)(c)$ converges and I fails. The lower density of descents is positive, but can be arbitrarily small as $f$ varies.
- *III.* Every $Σ_(f)(c)$ diverges. Theorem E applies.

In case II, a fixed threshold may miss every descent. In case III, every fixed threshold eventually detects a positive fraction of the steps. @fig-roadmap shows how the two cases of the proof combine.

#figure(plots.roadmap(),
  alt: "Two columns of boxes. Left: every prime sum diverges, leading to Section 4, Theorem E. Right: some prime sum converges, leading to Section 5, Theorem R. Both lead to Section 6, Theorems A and F.",
  caption: [The structure of the proof.],
) <fig-roadmap>

#colbreak()
== Outline of the proof

Suppose first that every prime sum diverges. We argue by contradiction. If large descents are too rare, we will obtain two incompatible estimates for the spread of the same sequence.

In a bounded sequence, the total rise and the total fall differ only by the change between the first and last terms. This change cannot exceed the width of the range. So a bound on the downward movement also controls the change in either direction.

To use this observation we rescale $f$, subtract a logarithm and cut off values outside a fixed interval. The scale grows, so ordinary drops become small. Even a very large drop now costs at most the width of the interval. If there are few such drops, most terms are close to the average of their neighbors.

There is a difficulty: cutting off values can destroy additivity. Following Gu, we also cut off the contributions of the primes _before_ adding them. This second sequence is additive. Its short averages lie close to a common value by the estimate (MS) of §2. The two sequences agree closely enough in mean square to force the second one to have small variance.

But we chose the scale to retain a fixed amount of variation at the primes. Section 3 explains why this variation must still be visible on the integers. Section 4 compares the bounds. Their difference gives the constant in Theorem E.

If a prime sum converges, we use a different argument. Subtract the corresponding logarithm. For most integers we can approximate the remaining changes by keeping only finitely many prime powers. This gives a periodic sequence, so we can count changes over one period.

Suppose a particular prime power contributes a positive change. Pair each step with another at which that contribution stays the same and all others change sign. The average of the two changes is exactly the contribution we kept. At least one of the two must be as large as that average. Reversing the steps gives the other sign. Section 5 shows that the omitted primes cannot erase this effect.

#pagebreak(weak: true)
= Short averages

The next two estimates concern the same sum over prime divisors. We use both in §4, and Appendices A and B give the proofs. All logarithms are natural, and $p,q$ denote primes.

Assign a real number $v_p$ to each prime $p≤X$. Let
$ z_(v)(n)=sum_(p divides n,p≤X) v_p, quad μ_v=sum_(p≤X) v_p/p. $
We count each prime once, so $z_(v)(12)=v_2+v_3$ for $X≥3$. Such a function is called _strongly additive_. For instance, assigning weight one to each prime counts the distinct prime divisors. Since $p$ occurs once every $p$ integers, its average contribution is close to $v_p/p$. Summing these contributions explains the choice of center $μ_v$.

Write $𝔼_X F=X^(-1) sum_(1≤n≤X) F(n)$. The average of $F$ over the $H$ integers ending at $n$ is
$ A_H F(n)=1/H sum_(0≤j<H) F(n-j) quad (n≥H). $

Single values of $z_v$ jump around, but its short averages stay close to the center. @fig-shortavg shows this for the number of distinct prime factors. We need a bound on the _square_ of the distance, since we will compare variances.

#figure(plots.shortavg(),
  alt: "Dots at heights zero to three show the number of distinct prime factors of n up to one hundred. A jagged line of averages over the last ten integers rises slowly from about one to about two, close to a dashed center line at about 1.8.",
  caption: [The number of distinct prime factors $ω(n)$ (dots), its averages over the last ten integers (line) and the center $sum_(p≤100)1\/p≈1.8$ (dashed). Their mean squared distance from the center is about a tenth of that of single values.],
) <fig-shortavg>

*Short-interval estimate (MS).* Fix $Λ,V≥0$ and $η>0$. For every sufficiently large integer $H$ there exists $X_0$ such that, for all $X≥X_0$ and all $|v_p|≤Λ$ with $sum_(p≤X) v_p^2/p≤V$,
$ 1/X sum_(H≤n≤X) abs(A_H z_(v)(n)-μ_v)^2≤η. $

The order of choice matters. The length $H$ depends only on the two bounds and the accuracy, not on $X$ or on the values $v_p$. This is what lets one constant serve every function in Theorem E.

Appendix A proves (MS) in two ways: from Mangerel's theorem #bib(3), and from one good length proved in Lean by luo-xiaohui #bib(16), following Gu #bib(2).

#colbreak()
= A lower bound for the variance

We measure the spread of $z_v$ by its mean squared distance from $μ_v$. If divisibility by different primes were independent, the variance would be
$ norm(v)^2=sum_(p≤X) v_p^2 w_p, quad w_p=frac(1-1/p,p). $
Indeed, the indicator of divisibility by $p$ has variance $w_p$ in this model.

For integers up to $X$, two distinct primes cannot occur together if their product exceeds $X$. For example, up to 30 the primes 5 and 7 each occur, but no integer contains both.

#figure(plots.kernel(),
  alt: "Rows and columns are primes up to thirty. Pairs with product greater than thirty form a staircase in the large-prime corner.",
  caption: [Pairs of primes at $X=30$. The region $p q>30$ accounts for the main correction to independence. Lemma 3.1 treats the diagonal separately.],
) <fig-kernel>

The missing pairs can cancel almost all of the predicted variance for weights proportional to $log p$. To see why the logarithm is special, note that the sum of $log p$ over the distinct primes dividing $n$ equals $log n$ when $n$ is squarefree. Thus very different sets of prime divisors can give nearly the same sum when their products are close.

We measure the part of $v$ along $λ_p=log p$ using the weighted inner product $chevron.l v,λ chevron.r=sum_(p≤X) v_p λ_p w_p$. Away from that direction, a fixed fraction of the variance survives.

*Theorem 3.4* (cf. Hildebrand #bib(10), Lemma 1). For fixed $K≥1$, uniformly for $|v_p|≤K$,
$ 𝔼_X abs(z_v-μ_v)^2 &≥ (1-σ) norm(v)^2 \
                      &quad - (chevron.l v,λ chevron.r^2)/norm(λ)^2 - o(1), $
where $σ=σ(X)$ tends to $sqrt(π^2/6-1)<1$. In §4 the choice of slope makes the subtracted term small.
= Proof of Theorem E

Fix $δ>0$ and suppose every $Σ_(f)(c)$ diverges. Suppose also that drops larger than $δ$ are rare along some sequence of cutoffs. We bound the variance of one sequence from above and from below, and the two bounds collide (@fig-budget). The steps are: choose a scale, cut off large values in two ways, and compare. Appendix D gives the routine details.

== Choosing the scale

Divide $f$ by a scale $s>0$ and fit a logarithm at the primes, as in §1.1. Following Gu #bib(2), we take the slope $c$ that minimizes
$ Φ_(X,s)(c)=c^2+sum_(p≤X) frac(min{(f(p)/s-c log p)^2,1},p). $
The term $c^2$ keeps the slope bounded. Let $W_(X)(s)$ be the minimum. It does not increase with $s$, and it tends to $0$ as $s→∞$. For fixed $s$ it tends to infinity with $X$, because every prime sum diverges.

Fix a level $0<M<1/4$. For each large $X$ choose the scale $s_X$ with $W_(X)(s_X)=M$, a best slope $c_X$ and the errors
$ u_p=f(p)/s_X-c_X log p. $
Then $s_X→∞$ and $c_X→0$. At the minimum,
$ sum_(p≤X) frac(min{u_p^2,1},p) &= M-c_X^2, \
  sum_(p≤X, abs(u_p)<1) frac(u_p log p,p) &= c_X. $
The first identity says that the primes keep a fixed amount of error. The second is the condition for a minimum. It says that little of this error points along the logarithm.

== Two ways to cut off

Let $φ_(K)(t)$ equal $t$ on $[-K,K]$ and the nearer endpoint outside, where $K≥2$. By the first identity, the primes with $|u_p|>1$ form a set $T$ with $sum_(p∈T)1/p≤M$. Center the other errors at $a=sum_(p≤X,p∉T) u_p/p$, and put $v_p=φ_(K)(u_p)$, $z=z_v$ and $μ=μ_v$. We compare
$ G(n)&=φ_(K)(f(n)/s_X-c_X log n-a), \
  Z(n)&=z(n)-a. $
$G$ cuts off the whole value. It is bounded, so descents control its movement. $Z$ cuts off the error of each prime before adding. It is a strongly additive function minus a constant, so §§2–3 apply to it.

== Comparing the two

Clipping before or after adding can give different values. Take $K=2$, $a=0$ and $n=p q$ with $u_p=3$ and $u_q=-2$. Then $G(n)=1$, but $Z(n)=2-2=0$. Gu's comparison #bib(2), Lemma 5.1, shows that the two sequences are close in mean square:
$ limsup_X 𝔼_X abs(G-Z)^2 ≤ C_1 B, $
where
$ B=M/K^2+M^2 log(2/M)+K^2 M^2. $
The three terms come from integers with no prime factor in $T$, with one, and with several. Appendix C gives the proof. Taking $K$ large and then $M$ small makes $B$ a small fraction of $M$.

== Rare drops keep $G$ steady

$G$ stays in $[-K,K]$. In such a sequence the total rise and the total fall differ by at most $2K$, so a bound on the falls bounds all movement. After rescaling, a drop not counted by $D_(δ)(X)$ is at most $δ/s_X$, and the logarithm adds at most $|c_X|log(1+1/n)$. A counted drop costs at most $2K$. So the total variation of $G$ up to $X$ is at most
$ 2K+4K D_(δ)(X)+2δ X/s_X+2|c_X|log X. $
The last two terms are $o(X)$, since $s_X→∞$.

Over $H$ consecutive steps, $G$ moves by at most the variation in that stretch, and never by more than $2K$. So the square of the move is at most $2K$ times that variation. Each step lies in at most $H$ stretches, so
$ 1/X sum_(H≤n≤X) abs(G-A_H G)^2 ≤ 8K^2 H frac(D_(δ)(X),X)+o(1). $
When large drops are rare, $G$ stays close to its short averages.

== Upper bound for the variance

Split the distance of $z$ from its center into four pieces. For $H≤n≤X$ the shift $a$ cancels in
$ z-μ = & (Z-G)+(G-A_H G) \
        & +A_(H)(G-Z)+(A_H z-μ). $
The comparison of §4.3 controls the first and third pieces, and §4.4 the second. The last is the error in (MS), which applies because $|v_p|≤K$ and $sum_(p≤X) v_p^2/p≤K^2 M$. Suppose $D_(δ)(X_j)≤ε X_j$ along a sequence $X_j→∞$. Then
$ limsup_j 𝔼_(X_j) abs(z-μ)^2 ≤ 8C_1 B+32K^2 H ε+4η, $
where $η$ is the accuracy in (MS). Only the middle term depends on the descents.

== Lower bound for the variance

Theorem 3.4 bounds the variance from below by $(1-σ)norm(v)^2$, minus the squared part of $v$ along the logarithm. Clipping keeps small errors, since $|φ_(K)(u)|≥min{|u|,1}$. So the first identity of §4.1 gives $norm(v)^2≥(M-c_X^2)\/2$. The second identity makes the part along the logarithm small: its square is at most $2K^2 M^2$ in the limit. With $κ=1-limsup_X σ>0$,
$ liminf_X 𝔼_X abs(z-μ)^2 ≥ κ M/2-2K^2 M^2. $
This is why we chose the slope by minimizing in §4.1.

== Choice of parameters

Choose $K$ large, then $M$ small, then the length $H$ from (MS) with $η=κ M\/128$; Appendix D gives the exact conditions. Finally put
$ ε_0=frac(κ M,1024 K^2 H). $
Suppose that $D_(δ)(X)≤2ε_0 X$ for arbitrarily large $X$. Then the upper bound is at most $11κ M\/32$, while the lower bound is at least $12κ M\/32$ (@fig-budget). This contradiction proves Theorem E. The choices of $K$, $M$ and $H$ do not depend on $f$ or $δ$, so neither does $ε_0$.#square

#figure(plots.budget(),
  alt: "Two horizontal bars. The upper bar is split into segments of length eight, two and one, ending at eleven. The lower bar has length twelve.",
  caption: [The bounds of §4.7 in units of $κ M\/32$. If large drops are rare, the cutoff error, the drops and (MS) allow at most 11 units of variance. The primes force at least 12.],
) <fig-budget>

*Remark (variable thresholds).* The estimate in §4.4 needs only $δ/s_X→0$. So for any nonnegative $δ_X=o(s_X)$ we get $D_(δ_X)(X)>ε_0 X$ for all large $X$. The scale $s_X$ depends on $f$. This extension is not part of the formal comparison.

= Rigidity in the convergent case

Suppose $Σ_(f)(c)<∞$ and put $g=f-c log$. If $g$ is nonzero, it must be nonzero at some prime power, since every integer is a product of coprime prime powers. This discrepancy forces both rises and descents.

*Theorem R.* If drops larger than $δ$ have lower density zero for every $δ>0$, then $f=c log$ with this same $c$.

This also follows from the difference law #bib(1,6). Counting residues gives a sharper statement.

*Proposition (local bound).* Suppose $a=|g(p^j)|>0$ for a prime $p$ and $j≥1$. For each $0<δ<a$, the rises larger than $δ$ and the drops larger than $δ$ each have lower density at least
$ frac(p-1,2p^(j+1)). $
Pairing residue classes gives the factor $1/2$ (cf. #bib(6,13)). Section 7 gives equality.

== Periodic approximation

Choose integers $y≥p$, $k>j$. For $q≤y$ prime, let $q^l$ be the highest power dividing $n$. Keep $L_(q)(n)=g(q^l)$ if $l<k$, and put zero otherwise. This depends only on $n$ modulo $q^k$. Write
$ W=product_(q≤y) q^k, quad L=sum_(q≤y)L_q, quad R=g-L. $
Reflection replaces the step $(n,n+1)$ by $(-n-1,-n)$. Changing signs preserves divisibility, so this swaps the two values of each $L_q$ and reverses the change.

== Reflection in residue classes

Consider steps where $p^j$ divides $n+1$ but $p^(j+1)$ does not. Their proportion is $1/p^j-1/p^(j+1)$. Since $p$ cannot divide $n$, the change at $p$ is $g(p^j)$.

Keep $n$ fixed modulo $p^k$ and replace it by $-1-n$ modulo every other $q^k$ in $W$. The Chinese remainder theorem gives a unique partner $ι n$ modulo $W$. Pairing twice returns to $n$. All other primes cancel, so
$ Δ L(n)+Δ L(ι n)=2 g(p^j). $
At least one step in each pair has the sign of $g(p^j)$ and size at least $a$. A step paired with itself has exactly that change. Reflecting at all primes gives just as many steps with the opposite sign.

== The remaining primes

The omitted terms $R$ can be large. We only need their changes to be small on most steps. For fixed $η>0$, the upper density of steps with $|Δ R|>η$ tends to zero as $y,k→∞$. Appendix D proves this with the fourth moment bound of Lemma 2.3.

Take $η=(a-δ)/3$. For large $n$ the change of $c log n$ is smaller than $η$. Outside the exceptional steps the remainder costs at most another $η$. So each selected change keeps its sign and has size at least $a-2η>δ$. Take lower densities with the period fixed, then let $y,k$ tend to infinity. This proves the local bound, and hence Theorem R.#square

= Proofs of Theorems A and F

Suppose drops above each positive threshold have lower density zero. Theorem E rules out divergence at every slope. For a slope where the sum converges, Theorem R gives $f=c log$. Conversely $c log(1+1/n)→0$, so each positive threshold is exceeded only finitely often. Counting all descents excludes exactly the negative slopes. This proves A.

For F, divergence gives case III. Otherwise A separates case I from case II. Section 7 shows why case II has no uniform positive bound.

*Corollaries B and C.* Let $A$ be the set of descents. If $D(t)≥b t$ eventually, partial summation gives
$ sum_(n≤X,n∈A) 1/n &= D(X)/X+integral_1^X D(t)/t^2 dif t \
                     &≥ b log X-O(1). $
Divide by $log X$ and take lower limits. The lower logarithmic density is at least the lower natural density, so A gives B. In C, all but finitely many drops above any fixed positive threshold lie outside the given set of density one. Apply A again.#square

= Sharpness and examples

*Small positive densities.* Replace the even numbers in @fig-bump by the multiples of a prime $p$. Add $t>log(1+1/p)$ at those multiples:
$ f(n)=log n+t bold(1)_(p divides n). $
The extra $t$ disappears precisely at steps starting at a multiple of $p$. The logarithm recovers part of this loss, so each drop is smaller than $t$. Thus the descent density is $1/p$, yet $D_(t)(X)=0$. Only $p$ contributes to $Σ_(f)(1)$. Taking $p$ large proves the assertion in case II. For a related completely additive example see Mangerel #bib(3), §1.2.1.

*Equality in the local bound.* Take $c=0$ and
$ f(n)=bold(1)_(3∥ n)+1/2 bold(1)_(2 divides n). $
The first term is one at multiples of 3 that are not multiples of 9. The second adds half at even integers. Here $f(3)=1$ and the prime sum converges. A change exceeds $3/4$ in size only when the two terms change in the same direction (@fig-period).

#figure(plots.period(),
  alt: "Over one period of eighteen steps there are jumps of three halves at five and eleven, drops of three halves at six and twelve, and fourteen changes of magnitude one half.",
  caption: [The rises at $5,11$ and drops at $6,12$ give density $2/18=1/9$ in each direction, exactly the bound in §5 for $p=3$, $j=1$.],
) <fig-period>

*Dependence on $f$.* Count only the distinct prime factors above $Y≥2$. Each prime sum diverges since its capped numerator is eventually one, yet $D(Y)=0$. Thus the cutoff in Theorem E must depend on $f$.

= Formalization in Lean 4

Lean proves (MS), Theorems A, E, F and R, and Corollaries B and C. For (MS) it passes from one good length to every sufficiently large length (Appendix A). Lean neither assumes nor proves Mangerel's theorem. The argument of §9 is not formalized.

The #proof("Challenge.lean")[statement file] imports only Mathlib. The #proof("Solution.lean")[solution] imports #proof("Erdos1122/MainTheorems.lean")[the proofs]. The ten declarations are in `Erdos1122.Main`.

#block[
  #set text(size: 9pt)
  #set par(justify: false, leading: 0.5em)
  #table(columns: (1fr, auto), stroke: none, inset: (x: 2pt, y: 3.1pt),
    table.hline(stroke: rule), [*Declaration*], [*Result*], table.hline(stroke: rule),
    [`meanSquare`], [(MS)],
    [`erdos_1122`], [Problem 1122],
    [`corollaryB`], [B, with $c≥0$],
    [`theoremA`], [A],
    [`theoremA_nonneg`], [A, all descents],
    [`theoremE`], [E],
    [`theoremF`], [F],
    [`theoremF_caseII_arbitrarily_small`], [§7, case II],
    [`theoremA_every_delta_needed`], [@fig-bump],
    [`theoremR`], [R], table.hline(stroke: rule))
]

Row two is the Formal Conjectures statement #bib(14). It assumes natural density zero and asks only for a real slope. Its density at a positive integer cutoff $b$ is $D(b-1)/b$, independent of $f(0)$. Row three adds $c≥0$. Lean checks both directions of A and the mutual exclusion of the cases in F.

Lean also proves the lower and logarithmic density forms of B, Lemma 2.2 and Theorem 3.4. It uses $σ≤19/20$ for large $X$ and proves (MS) without the rate in Lemma 2.5. An earlier deduction of (MS) from the real case of Theorem 2.4 remains for comparison; none of the ten declarations uses it.

The proof of R in Lean uses reflection but does not give the sharp factor in §5. The variable threshold, equality example and delayed cutoff also belong only to the written proof.

Of 103 modules, 51 come from Gu's archive, including the fourth-moment proof, and three others adapt his code. The 25 modules in `Intervals/` port the good-length estimate of #bib(16) and its analytic inputs; they hold 73% of the lines. Two short modules reverse and subdivide the averages.

The #link(repo + "/actions/runs/52485005028")[Palomar preflight] for #link(repo + "/tree/" + checked)[commit `3751e72`] passed. Lean 4.37.1, con-ron and NanoDa accepted all ten proofs with only `propext`, `Classical.choice` and `Quot.sound` permitted. This checks the formal implications, not the exposition or priority.

= A second proof for natural density

Both proofs of (MS) rest on deep estimates for short intervals. For Erdős's original question there is a more elementary route. It uses one feature of natural density: if descents have density zero, they are rare at _every_ large cutoff, not only along a sequence. Lean does not check this argument. Appendix E gives the details.

Suppose $D(X)=o(X)$ and every $Σ_(f)(c)$ diverges. Fix the scale $s_X$, slope $c_X$ and errors $u_p$ of §4.1 at one large $X$. For a real offset $a$ let
$ G_(a)(n)=φ_(K)(f(n)/s_X-c_X log n-a). $
Write $"Var"_Y$ for the variance over $1≤n≤Y$. With $K$ and $M$ as in §4.7, at the offset of §4.2, the comparison in §4.3 and the lower bound in §4.6 give $"Var"_X G_a≥κ M\/8-o(1)$. Neither step uses (MS). We show that this variance cannot persist.

*Small primes and slowly varying sequences.* With the scale fixed, $G_a$ falls by more than $|c_X|log(1+1/n)$ only at descents. So its total variation up to $Y$ is $o(Y)$, for all $Y$ between $X^β$ and $X$, where $β>0$ is fixed. A sequence that moves so little hardly notices divisibility by small primes. Take a range of primes $p≤Y^(1\/4)$ whose weights $1/p$ add up to a bounded amount. The primes in it on whose multiples the mean or mean square of $G_a$ changes noticeably carry little total weight. This holds because every $p$ consecutive integers contain exactly one multiple of $p$, and because different small primes behave almost independently by the Chinese remainder theorem. A single prime can still be an exception.

*Moving down by one prime.* If $p$ divides $n=p m$ but not $m$, then $f(n)=f(p)+f(m)$, and so
$ G_(a)(p m)=G_(a-u_p)(m). $
Thus $G_a$ on the multiples of $p$ up to $Y$ looks like $G_(a-u_p)$ on all integers up to $Y\/p$, with a new offset. The primes between $Y^(1\/8)$ and $Y^(1\/4)$ carry a fixed weight, so one of them makes both the mean and the mean square on its multiples nearly match. For that $p$,
$ "Var"_(Y\/p) G_(a-u_p)="Var"_Y G_a+o(1). $
The variance survives at the smaller cutoff.

*A quiet range of primes.* Repeating the move lowers the cutoff step by step, each time to between $Y^(3\/4)$ and $Y^(7\/8)$. At every eleventh cutoff $Y$, the primes in $(Y^(1\/4),Y]$ form a range that does not overlap the others (@fig-cutoffs). All primes together carry capped error at most $M$. So among $k$ such ranges, one carries at most $M\/k$.

#figure(plots.cutoffs(),
  alt: "A horizontal axis with many small ticks for successive cutoffs. Three colored bars above it, for the first, twelfth and twenty-third cutoffs, cover disjoint stretches.",
  caption: [Each move replaces $Y$ by $Y\/p$ with $Y^(1\/8)<p≤Y^(1\/4)$. Ticks show the slowest possible moves. Since $(7\/8)^(11)<1\/4$, the ranges $(Y^(1\/4),Y]$ at every eleventh cutoff are disjoint.],
) <fig-cutoffs>

*The contradiction.* At that cutoff, $G_a$ is essentially a clipped sum of the errors at the prime factors of $n$. The part from small primes does not correlate with $G_a$, by the first step. The quiet range carries little error, and primes with $|u_p|>1$ are rare. Appendix E turns this into $"Var"_Y G_a≤κ M\/32+o(1)$ when $M$ is small and $k$ is large. This contradicts the lower bound $κ M\/8$.

So some $Σ_(f)(c)$ converges. Drops larger than any $δ>0$ are descents, so Theorem R gives $f=c log$. A negative multiple of the logarithm descends at every step, hence $c≥0$.#square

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

  Claude Opus 5.5 and GPT-6.2 Sol produced and reviewed the initial development. GPT-6.1 Terra audited the process. GPT-6.3 Astra led the publication revision, including the local bound. A later round, run with GPT-6.3 Astra and GPT-6.2 Sol, added §9, the port of #bib(16) and the two window lemmas. Claude Opus 5.5 brought these results into this paper. Most Lean lines come from #bib(16), whose commits name no model; #bib(18) credits an unnamed OpenAI model. The #source("formalization.yaml")[metadata] records the roles and limitations.
]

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
