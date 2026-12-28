// Layout adapted from cetagostini/erdos-66-lean (Apache-2.0).
// Changed the title block, section layout and source attachment for Problem 1122.
#import "figures.typ" as plots
#let title = [Large descents of additive functions]
#let repo = "https://github.com/cetagostini/erdos-1122-lean"
#let source(path, body) = link(repo + "/blob/main/" + path, body)
#let gu = "https://hexagonmath.org/pdf/2612.00417v1"
#let earlier = "https://zenodo.org/records/22652136"
#let ink = plots.ink
#let gray = rgb("505b61")
#let rule = 0.45pt + rgb("9eabb0")
#let bib(..ns) = text(fill: ink, "[" + ns.pos().map(str).join(", ") + "]")
#let square = box(inset: (left: 3pt), $□$)
#let running(right) = context {
  set text(size: 8.6pt, fill: gray)
  if counter(page).get().first() > 1 {
    [Erdős Problem 1122 #h(1fr) #right]
    v(3pt)
    line(length: 100%, stroke: rule)
  }
}
#set document(title: title, author: "Carlos Trujillo",
  description: "AI-generated mathematics and exposition. Lean 4 reduction to Mangerel's short-interval theorem.",
  keywords: ("Erdős Problem 1122", "additive arithmetic functions", "lower density", "Lean 4"))
#set page(paper: "a4", columns: 2, margin: (x: 17mm, top: 20mm, bottom: 18mm),
  header: running(title), footer: align(center, text(9pt, context counter(page).display())))
#set columns(gutter: 19pt)
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.59em, spacing: 0.8em)
#set heading(numbering: "1.1.")
#show heading: set text(font: "Libertinus Serif", fill: ink, size: 13.5pt, weight: "bold")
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
    *Abstract.* A descent occurs when a function takes a smaller value at the next integer. Erdős asked whether an additive function must be a multiple of the logarithm if the proportion of descents tends to zero. Gu proved that it must. We show that it suffices for the proportion to tend to zero along a subsequence. Counting all descents gives exactly the nonnegative multiples of the logarithm. Counting only drops above a threshold, and imposing the condition for every positive threshold, gives all real multiples. For other functions we bound the frequency of descents by examining their values at primes and prime powers. The Lean proof assumes Mangerel's short-interval theorem.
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
)

Write $Δ f(n)=f(n+1)-f(n)$. For $δ≥0$, let
$ D_(δ)(X)=hash {1≤n≤X:Δ f(n) < -δ}. $
Thus $D=D_0$ counts all descents. The condition in the second part of Theorem A is
$ liminf_(X→∞) frac(D_(δ)(X),X)=0 quad "for every" δ>0. $

Two consequences connect the theorem to the original questions in #bib(1).

*Corollary B.* If $D(X)=o(X)$, then $f=c log$ with $c≥0$. The conclusion still holds if the descents have lower logarithmic density zero, where each integer $n$ has weight $1/n$.

*Corollary C* (Hildebrand #bib(6)). If $Δ f(n)→0$ on a set of density one, then $f=c log$.

#pagebreak(weak: true)
== The test at primes

Additivity lets us recover $f$ from its values on prime powers. For example, $f(12)=f(4)+f(3)$. We begin with the primes alone. For a proposed slope $c$, compare $f(p)$ with $c log p$ by forming the sum
$ Σ_(f)(c)=sum_p frac(min{(f(p)-c log p)^2,1},p). $
The weight $1/p$ is the proportion of integers divisible by $p$. We cap the squared error at one, so even a large error contributes at most $1/p$. In Figure 1, for example, the slope $c=1$ fits every prime except 2. The sum then has just one nonzero term.

If the sum diverges for every slope, we can give a lower bound for the frequency of large descents.

*Theorem E.* There is an absolute $ε_0>0$ such that if $Σ_(f)(c)=∞$ for every $c∈ℝ$, then for each $δ>0$,
$ D_(δ)(X)>ε_0 X quad (X≥X_(0)(f,δ)). $
For example, raising the threshold may delay the first cutoff at which the bound holds for good. It does not reduce the guaranteed fraction $ε_0$. Even changing $f$ leaves that fraction unchanged, as long as every prime sum still diverges. Applying the theorem to $-f$ gives the same bound for rises.

Convergence leaves a different possibility. A single prime power can still disagree with the proposed logarithm. Section 5 shows how this forces descents, even if they occur much less often than in Theorem E.

*Theorem F.* Exactly one of the following holds.

- *I.* $f=c log$ with $c≥0$. There are no descents.
- *II.* Some $Σ_(f)(c)$ converges and I fails. The lower density of descents is positive, but can be arbitrarily small as $f$ varies.
- *III.* Every $Σ_(f)(c)$ diverges. Theorem E applies.

In case II, a fixed threshold may miss every descent. In case III, every fixed threshold eventually detects a positive fraction of the steps.

#colbreak()
== Outline of the proof

Suppose first that every prime sum diverges. We argue by contradiction. If large descents are too rare, we will obtain two incompatible estimates for the spread of the same sequence.

In a bounded sequence, the total rise and the total fall differ only by the change between the first and last terms. This change cannot exceed the width of the range. So a bound on the downward movement also controls the change in either direction.

To use this observation we rescale $f$, subtract a logarithm and cut off values outside a fixed interval. The scale grows, so ordinary drops become small. Even a very large drop now costs at most the width of the interval. If there are few such drops, most terms are close to the average of their neighbors.

There is a difficulty: cutting off values can destroy additivity. Following Gu, we also cut off the contributions of the primes _before_ adding them. This second sequence is additive. Its short averages lie close to a common value by Mangerel's theorem. The two sequences agree closely enough in mean square to force the second one to have small variance.

But we chose the scale to retain a fixed amount of variation at the primes. Section 3 explains why this variation must still be visible on the integers. Section 4 compares the bounds. Their difference gives the constant in Theorem E.

If a prime sum converges, we use a different argument. Subtract the corresponding logarithm. For most integers we can approximate the remaining changes by keeping only finitely many prime powers. This gives a periodic sequence, so we can count changes over one period.

Suppose a particular prime power contributes a positive change. Pair each step with another at which that contribution stays the same and all others change sign. The average of the two changes is exactly the contribution we kept. At least one of the two must be as large as that average. Reversing the steps gives the other sign. Section 5 shows that the omitted primes cannot erase this effect.

#set page(columns: 2, header: running([Short averages and variance]))
= Short averages

The next two estimates concern the same sum over prime divisors. Short averages of this sum can be close to a common value even when the individual terms differ widely. We use both facts in §4. Appendices A and B give the proofs. All logarithms are natural, and $p,q$ denote primes.

Assign a real number $v_p$ to each prime $p≤X$. Let
$ z_(v)(n)=sum_(p divides n,p≤X) v_p, quad μ_v=sum_(p≤X) v_p/p. $
We count each prime once, so $z_(v)(12)=v_2+v_3$ for $X≥3$. Such a function is called _strongly additive_. For instance, assigning weight one to each prime counts the distinct prime divisors. Since $p$ occurs once every $p$ integers, its average contribution is close to $v_p/p$. Summing these contributions explains the choice of center $μ_v$.

Write $𝔼_X F=X^(-1) sum_(1≤n≤X) F(n)$. The average of $F$ over the $H$ integers ending at $n$ is
$ A_H F(n)=1/H sum_(0≤j<H) F(n-j) quad (n≥H). $

Mangerel's theorem controls how far a short average lies from the average over a much longer interval. We need a bound on the _square_ of this distance, since we will compare variances. Lemma 2.5 combines his estimate with a fourth moment bound that controls the effect of unusually large values.

*Short-interval estimate (MS).* Fix $Λ,V≥0$ and $η>0$. For every sufficiently large integer $H$ there exists $X_0$ such that, for all $X≥X_0$ and all $|v_p|≤Λ$ with $sum_(p≤X) v_p^2/p≤V$,
$ 1/X sum_(H≤n≤X) abs(A_H z_(v)(n)-μ_v)^2≤η. $

The order of choice matters. We choose the length $H$ using only the two bounds and the desired accuracy. Even if the prime values change with $X$, we can keep the same length. This is what allows one constant to work for every function in Theorem E.

#colbreak()
= A lower bound for the variance

We measure the spread of $z_v$ by its mean squared distance from $μ_v$. If divisibility by different primes were independent, the variance would be
$ norm(v)^2=sum_(p≤X) v_p^2 w_p, quad w_p=frac(1-1/p,p). $
Indeed, the indicator of divisibility by $p$ has variance $w_p$ in this model.

For integers up to $X$, two distinct primes cannot occur together if their product exceeds $X$. For example, up to 30 the primes 5 and 7 each occur, but no integer contains both.

#figure(plots.kernel(),
  alt: "Rows and columns are primes up to thirty. Pairs with product greater than thirty form a staircase in the large-prime corner.",
  caption: [Pairs of primes at $X=30$. The region $p q>30$ accounts for the main correction to independence. Lemma 3.1 treats the diagonal separately.],
)

The missing pairs can cancel almost all of the predicted variance for weights proportional to $log p$. To see why the logarithm is special, note that the sum of $log p$ over the distinct primes dividing $n$ equals $log n$ when $n$ is squarefree. Thus very different sets of prime divisors can give nearly the same sum when their products are close.

We measure the part of $v$ along $λ_p=log p$ using the weighted inner product $chevron.l v,λ chevron.r=sum_(p≤X) v_p λ_p w_p$. Away from that direction, a fixed fraction of the variance survives.

*Theorem 3.4* (cf. Hildebrand #bib(10), Lemma 1). For fixed $K≥1$, uniformly for $|v_p|≤K$,
$ 𝔼_X abs(z_v-μ_v)^2 &≥ (1-σ) norm(v)^2 \
                      &quad - (chevron.l v,λ chevron.r^2)/norm(λ)^2 - o(1), $
where $σ=σ(X)$ tends to $sqrt(π^2/6-1)<1$. In §4 we choose the logarithm to make the subtracted term small.
#set page(columns: 2, header: running([The uniform bound]))
= Proof of Theorem E

Fix $δ>0$ and suppose every $Σ_(f)(c)$ diverges. We choose a scale that preserves some variation at the primes. We then limit the size of each step so we can bound the total movement by counting descents.

== Normalization

Divide $f$ by $s>0$. Following Gu #bib(2), we choose the slope $c$ that minimizes
$ Φ_(X,s)(c)=c^2+sum_(p≤X) frac(min{(f(p)/s-c log p)^2,1},p). $
The sum measures the error at the primes. The extra term $c^2$ keeps the slope bounded.

Comparison with $c=0$ restricts the search to the compact interval $c^2≤sum_(p≤X) 1/p$. Thus the minimum $W_(X)(s)$ exists and varies continuously with $s$. Holding $s c$ fixed as $s$ grows shows that $W_X$ cannot increase. Taking $c=0$ gives $W_(X)(s)→0$ as $s→∞$.

For fixed $s$ the minimum tends to infinity with $X$. Otherwise we could find bounded minima along a sequence, with slopes converging to some $c^*$. Passing to the limit on each finite set of primes gives $Σ_(f)(s c^*)<∞$, a contradiction: rescaling a capped square costs at most a factor $max\{1,s^2\}$.

Fix $0<M<1/4$. For every large $X$ we can now choose $s_X$ with $W_(X)(s_X)=M$, and $s_X→∞$. Choose a minimizer $c_X$ and put $u_p=f(p)/s_X-c_X log p$. Then $c_X^2≤M$ and in fact $c_X→0$: a nonzero limit point $b$ would give $sum_p frac(min{(b log p)^2,1},p)≤M$, which is impossible.

The value and slope at the minimum give
$ sum_(p≤X) frac(min{u_p^2,1},p) &= M-c_X^2, \
  sum_(p≤X, abs(u_p)<1) frac(u_p log p,p) &= c_X. $
For the second identity, keep the smaller branch of each minimum at $c_X$. The resulting quadratic lies above $Φ$ and agrees with it there, so its derivative vanishes. At a tie both choices would work, yet switching one changes the derivative by $±2 (log p)/p$. Thus no $|u_p|$ equals one.

#colbreak()
== Two ways to truncate

Let $φ_(K)(t)$ equal $t$ on $[-K,K]$ and the nearer endpoint outside, where $K≥2$. We can truncate either the whole value or each prime contribution separately. The first choice gives a bounded sequence $G$. The second gives an additive sum $z$ to which (MS) applies.

Put $T=\{p≤X:|u_p|>1\}$. Since each such prime contributes $1/p$ to the sum in §4.1, their weights add up to at most $M$. Center the smaller terms at $a=sum_(p≤X,p∉T) u_p/p$. With $v_p=φ_(K)(u_p)$, $z=z_v$ and $μ=μ_v$, the two sequences are
$ G(n)&=φ_(K)(f(n)/s_X-c_X log n-a), \
  Z(n)&=z(n)-a. $

== Mean square comparison

The order in which we truncate matters. Two large prime contributions might cancel in the full sum. Cutting each one off first can change the result. Even small terms can add up to more than $K$.

Gu's comparison estimate #bib(2), Lemma 5.1, bounds the mean square difference:
$ limsup_X 𝔼_X abs(G-Z)^2 ≤ C_1 B, $
where
$ B=M/K^2+M^2 log(2/M)+K^2 M^2. $
Each term comes from a different way in which the two rules can disagree. After accounting for repeated prime factors, we group integers by the number of their prime divisors in $T$.

If none occurs, only the sum of small terms can exceed the cutoff. The fourth moment bound in Lemma 2.3 controls this error. If just one occurs, the small terms can shift its value across the cutoff. Restricting to multiples of that prime changes the range of summation, which accounts for the logarithmic factor. Two or more such primes occur together rarely: the sum of their pairwise weights is at most $M^2$.

Appendix C gives the calculation. For the proof of Theorem E, the point is that we can make $B$ as small as we wish compared with $M$. First take $K$ large to reduce the first term. With $K$ fixed, take $M$ small to reduce the other two.

#pagebreak(weak: true)
== Total variation and the descent count

Put $N=floor(X)$ and $t^-=max\{0,-t\}$. Outside the count $D_(δ)(X)$ a drop costs at most $δ/s_X$ after rescaling. Truncation cannot enlarge it, so allowing for the logarithm gives
$ (Δ G(n))^-≤δ/s_X+|c_X|log(1+1/n). $
Each counted step costs at most $2K$. Total variation is twice the total fall plus the net change. The latter is at most $2K$, so
$ sum_(1≤n<N) |Δ G(n)| ≤ & 2K+4K D_(δ)(X) \
  & +2δ X/s_X+2|c_X|log N. $
For fixed $H≥10$, the distance from $G(n)$ to the average of its last $H$ values is bounded by both $2K$ and the variation in that interval. Multiply the bounds to control the square. Each change enters at most $H$ intervals, so
$ frac(1,X) sum_(H≤n≤X) abs(G-A_H G)^2 \
  ≤8 K^2 H frac(D_(δ)(X),X)+o(1). $
Here $s_X→∞$, so the contribution from drops of size at most $δ$ vanishes after division by $X$.

== Upper bound for the variance

For $H≤n≤X$, compare the two sequences and then their averages. The shift $a$ cancels:
$ z-μ = & (Z-G)+(G-A_H G) \
        & +A_(H)(G-Z)+(A_H z-μ). $
Jensen's inequality bounds the mean square of the third term by that of $G-Z$ on the full range. Thus §4.3 controls the first and third terms, and §4.4 the second. For the last term, $|v_p|≤K$ and $sum_(p≤X) v_p^2/p≤K^2 M$. Its mean square is at most $η>0$ by (MS) for sufficiently large fixed $H$ and then large $X$.

For $n<H$ we have $|z(n)|≤K log_2 H$ and $|μ|=O_(K)(1+log log X)$, so these terms contribute $o(1)$ to the variance.

Suppose $D_(δ)(X_j)≤ε X_j$ along some sequence $X_j→∞$. Squaring the decomposition and using Cauchy–Schwarz gives
$ limsup_j 𝔼_(X_j) abs(z-μ)^2 \
  ≤ 8 C_1 B +32 K^2 H ε+4η. $
Only the middle term depends on the frequency of large descents.

#colbreak()
== Lower bound for the variance

Truncation preserves enough of the variation at the primes. With the weights of §3,
$ norm(v)^2≥1/2 sum_(p≤X) v_p^2/p ≥ 1/2 (M-c_X^2), $
since $|φ_(K)(u)|≥min\{|u|,1\}$. Theorem 3.4 allows one source of loss: the part along the logarithm. This is why we minimized over slopes in §4.1.

Outside $T$ the derivative identity gives the pairing with $log p$ using weights $1/p$. On $T$ we use $sum_(p∈T)1/p≤M$. Correcting the weights to $w_p$ gives
$ |chevron.l v,λ chevron.r| ≤ |c_X|+K M log X+K sum_p frac(log p,p^2). $
As $norm(λ)^2∼1/2 log^2 X$, the upper limit of the squared projection is at most $2 K^2 M^2$. Theorem 3.4 now gives
$ liminf_X 𝔼_X abs(z-μ)^2≥κ M/2-2 K^2 M^2, $
where $κ=1-limsup_X σ>0$ is absolute.

== Choice of parameters

The lower bound has a term proportional to $M$. We choose the parameters so that each error is smaller than a fixed share of this term. First take $K$ so large that $8 C_1/K^2≤κ/8$. Next take $M$ so small that
$ 8 C_1 (M log(2/M)+K^2 M)&≤κ/8, \
  2 K^2 M&≤κ/8. $
Put $η=κ M/128$ and choose $H$ by (MS) with bounds $K,K^2 M$. Finally set
$ ε_0=frac(κ M,1024 K^2 H). $
If $D_(δ)(X)≤2ε_0 X$ for arbitrarily large $X$, §4.5 along those cutoffs gives an upper limit at most
$ κ M(1/4+1/16+1/32)=11/32 κ M. $
But §4.6 gives a lower limit of at least $12κ M/32$ for the same variance. This rules out the proposed sequence of cutoffs. Since none of $K,M,H$ depended on $f$ or $δ$, the resulting bound is uniform.#square

*Remark (variable thresholds).* The error estimate in §4.4 requires only $δ/s_X→0$. Thus for any nonnegative $δ_X=o(s_X)$ we obtain $D_(δ_X)(X)>ε_0 X$ for all sufficiently large $X$. The scale $s_X$ depends on $f$. This extension is not part of the formal comparison.

#set page(columns: 2, header: running([Rigidity and the local bound]))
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

#colbreak()
== Estimation of the remainder

The omitted terms can be large. We only need their changes to be small on most steps. Fix $η>0$. We show that the upper density of $|Δ R|>η$ tends to zero as $y,k→∞$.

Separate large prime values from small ones:
$ B_y=\{q>y:|g(q)|>1\}, quad h(n)=sum_(q divides n, q>y, q∉B_y) g(q). $
The remainder equals $h$ at both ends of a step unless one endpoint contains a discarded prime power or a prime from $B_y$. Counting multiples at each endpoint bounds the upper density of these exceptions by
$ 2 sum_(q≤y) q^(-k)+2 sum_(q>y) q^(-2)+2 sum_(q∈B_y) 1/q. $
Comparison with $sum_q q^(-2)$ handles the first two sums. The last is a tail of the convergent prime sum.

For the remaining primes put
$ V_y=sum_(q>y,q∉B_y) g(q)^2/q → 0. $
If $|Δ h|>η$, at least one endpoint lies more than $η/2$ from any common center. Use the prime center at $floor(X)+1$ for both. Lemma 2.3 with $Λ=1$ and Markov's inequality bound the upper density by $O(η^(-4)(V_y^2+V_y))$, which tends to zero.

Take $η=(a-δ)/3$. For large $n$ the logarithm changes by less than $η$ in absolute value after multiplication by $c$. Outside the exceptional set the remainder costs at most another $η$. Thus each selected change keeps its sign and has size at least $a-2η>δ$. Take lower densities with the period fixed, then let $y,k$ tend to infinity. This proves the bound, and hence Theorem R.#square

= Proofs of Theorems A and F

Suppose drops above each positive threshold have lower density zero. Theorem E rules out divergence at every slope. For a slope where the sum converges, Theorem R gives $f=c log$. Conversely $c log(1+1/n)→0$, so each positive threshold is exceeded only finitely often. Counting all descents excludes exactly the negative slopes. This proves A.

For F, divergence gives case III. Otherwise A separates case I from case II. Section 7 shows why case II has no uniform positive bound.

#set page(header: running([Sharpness and formal verification]))
*Corollaries B and C.* Let $A$ be the set of descents. If $D(t)≥b t$ eventually, partial summation gives
$ sum_(n≤X,n∈A) 1/n &= D(X)/X+integral_1^X D(t)/t^2 dif t \
                     &≥ b log X-O(1). $
Divide by $log X$ and take lower limits. The lower logarithmic density is at least the lower natural density, so A gives B. In C, all but finitely many drops above any fixed positive threshold lie outside the given set of density one. Apply A again.#square

= Sharpness and examples

*Small positive densities.* Replace the even numbers in Figure 1 by the multiples of a prime $p$. Add $t>log(1+1/p)$ at those multiples:
$ f(n)=log n+t bold(1)_(p divides n). $
The extra $t$ disappears precisely at steps starting at a multiple of $p$. The logarithm recovers part of this loss, so each drop is smaller than $t$. Thus the descent density is $1/p$, yet $D_(t)(X)=0$. Only $p$ contributes to $Σ_(f)(1)$. Taking $p$ large proves the assertion in case II. For a related completely additive example see Mangerel #bib(3), §1.2.1.

*Equality in the local bound.* Take $c=0$ and
$ f(n)=bold(1)_(3∥ n)+1/2 bold(1)_(2 divides n). $
The first term is one at multiples of 3 that are not multiples of 9. The second adds half at even integers. Here $f(3)=1$ and the prime sum converges. A change exceeds $3/4$ in size only when the two terms change in the same direction.

#figure(plots.period(),
  alt: "Over one period of eighteen steps there are jumps of three halves at five and eleven, drops of three halves at six and twelve, and fourteen changes of magnitude one half.",
  caption: [The rises at $5,11$ and drops at $6,12$ give density $2/18=1/9$ in each direction, exactly the bound in §5 for $p=3$, $j=1$.],
)

*Dependence on $f$.* Count only the distinct prime factors above $Y≥2$. Each prime sum diverges since its capped numerator is eventually one, yet $D(Y)=0$. Thus the cutoff in Theorem E must depend on $f$.

#colbreak()
= Formalization in Lean 4

The written proof uses Mangerel's Theorem 1.1. In Lean we take its real case (M) as a hypothesis. Lean checks the passage from M to the short-average estimate (MS), denoted by S below, and from S to the main results. Three statements need neither input.

The #source("Challenge.lean")[statement file] imports only Mathlib. The #source("Solution.lean")[solution] imports #source("Erdos1122/MainTheorems.lean")[the proofs]. The ten declarations are in `Erdos1122.Main`.

#block[
  #set text(size: 9pt)
  #set par(justify: false, leading: 0.5em)
  #table(columns: (1fr, auto), stroke: none, inset: (x: 2pt, y: 3.1pt),
    table.hline(stroke: rule), [*Declaration*], [*Input*], table.hline(stroke: rule),
    [`meanSquare_of_mangerel`], [M],
    [`erdos_1122`], [M],
    [`corollaryB`], [S],
    [`theoremA`], [S],
    [`theoremA_nonneg`], [S],
    [`theoremE`], [S],
    [`theoremF`], [S],
    [`theoremF_caseII_arbitrarily_small`], [Neither],
    [`theoremA_every_delta_needed`], [Neither],
    [`theoremR`], [Neither], table.hline(stroke: rule))
]

Rows two and three give the Formal Conjectures statement #bib(14). It assumes natural density zero and asks only for a real slope. Its density at a positive integer cutoff $b$ is $D(b-1)/b$, independent of $f(0)$. Lean checks both directions of A and the mutual exclusion of the cases in F.

Lean also proves Corollary C, the sign and logarithmic density refinements of B, Lemma 2.2 and Theorem 3.4. It uses $σ≤19/20$ for large $X$ and proves (MS) without the rate in Lemma 2.5.

The proof of R in Lean uses reflection but does not give the sharp factor in §5. The variable threshold, equality example and delayed cutoff also belong only to the written proof.

Gu's archive supplies 51 of 76 modules, including the fourth-moment proof. Three of the other 25 adapt parts of his code. The comparison allows only `propext`, `Classical.choice` and `Quot.sound`. This tests the implications, not the analytic premise, the exposition or priority.

#set page(columns: 1, header: running([Sources and reproducibility]))
= Sources, authorship and review

#columns(2, gutter: 19pt)[
  #set text(size: 10.4pt)
  *Earlier results.* Erdős #bib(1), p. 3, posed both density questions. His Theorems VII and IX concern bounded prime values. For such values with $sum_p f(p)^2/p=∞$, the joint Gaussian assertion in IX, stated without proof, gives density $1/2$ for drops above each fixed threshold. Theorem E imposes no size restriction.

  Kátai #bib(7) studied logarithmically weighted averages of $|Δ f|$ and cited an earlier interval criterion of Wirsing. Both control changes of either sign. Mangerel #bib(3), Corollary 1.7, proved rigidity for completely additive functions under a prime-tail condition and $D(X)≪X/(log X)^(2+α)$, $α>0$.
  #colbreak()
  Gu #bib(2) proved the natural-density result for all additive functions. Mangerel #bib(4), Theorem 3.1, applies a variant of Gu's argument along a subsequence. Applied to $exp f$, it gives convergence of some $Σ_(f)(c)$ if drops above a fixed positive threshold have logarithmic density zero: each local maximum with the corresponding factor entails such a drop. Yu #bib(5) assumes an additional concentration bound.

  We use Gu's normalization and truncation. Our alternative to Ruzsa's estimate #bib(8) draws on #bib(10,11,12). The Plasma AI review #bib(13) also gives the matrix argument, a direct proof of summability and the tail estimate. We claim no priority for these methods or for Problem 1122.
]
#v(8pt)
#columns(2, gutter: 19pt)[
  #set text(size: 10.4pt)
  #set par(justify: false)
  *Authorship.* Carlos Trujillo directed the work and is responsible for this release. AI agents in Oh My Pi developed the arguments, wrote the new Lean code and prepared the text and figures. No independent human peer review is claimed.
  #colbreak()
  Claude Opus 5.5 and GPT-6.2 Sol produced and reviewed the initial development. GPT-6.1 Terra audited the process. GPT-6.3 Astra led the publication revision, including the local bound. The #source("formalization.yaml")[metadata] records the roles and limitations.
]

#heading(numbering: none)[References]
#columns(2, gutter: 19pt)[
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
  #colbreak()
  #set enum(start: 8)
  + I. Z. Ruzsa. #link("https://doi.org/10.1007/978-3-0348-5438-2_50")[On the variance of additive functions]. In _Studies in Pure Mathematics_, Birkhäuser (1983), 577–586.
  + P. D. T. A. Elliott. #link("https://doi.org/10.4153/CJM-1980-068-0")[High-power analogues of the Turán–Kubilius inequality, and an application to number theory]. _Canad. J. Math._ *32* (1980), 893–907.
  + A. Hildebrand. #link("https://doi.org/10.1007/BF01214818")[An asymptotic formula for the variance of an additive function]. _Math. Z._ *183* (1983), 145–170.
  + J. Kubilius. #link("https://doi.org/10.1007/BF00968593")[Estimating the second central moment for strongly additive arithmetic functions]. _Lithuanian Math. J._ *23* (1983), 61–69.
  + J. Kubilius. #link("https://doi.org/10.1007/BF00966361")[Estimating the second central moment for any additive arithmetic functions]. _Lithuanian Math. J._ *23* (1984), 183–189.
  + Plasma AI. #link("https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/arithmetic_functions/E1122/claims/evidence/verify/whole_claim/report.md")[Adversarial review of Problem 1122]. GPT-6 review of Gu's written proof, 22 December 2026.
  + The Formal Conjectures Authors. #link("https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1122.lean")[Problem 1122] and #link("https://github.com/google-deepmind/formal-conjectures/blob/4266d98adf3e3ffbebdf6ae441395ca64205cc0a/FormalConjecturesForMathlib/Data/Set/Density.lean")[density definitions], Google DeepMind, Apache-2.0.
  + T. F. Bloom. #link("https://www.erdosproblems.com/1122")[Erdős Problem 1122]. Accessed 28 December 2026.
]

#heading(numbering: none)[Reproducibility]
#block[
  #set text(size: 10pt)
  The attached `erdos-1122-lean.zip` contains the #link(repo)[Lean project], licences, workflow and paper sources. Extract with `pdfdetach -saveall erdos-1122.pdf`. Unzip and run `lake exe cache get`, then `lake build` with Lean 4.37.1. The manifest pins Mathlib at `58f6e1ab`. Run `python3 paper/build.py` with Typst 0.15.1 to rebuild this PDF.
]
#text(size: 10pt)[The paper and project are licensed under #source("LICENSE")[Apache-2.0]. The #source("LICENSES/README.md")[material from Gu's archive] retains #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0].]
#v(6pt)
#text(size: 8.6pt, fill: gray)[Supplement SHA-256 #h(4pt) #raw(sys.inputs.at("source-digest"))]
#set page(columns: 1, header: running([Proofs of the auxiliary estimates]), margin: (x: 20mm, top: 20mm, bottom: 18mm))
#set par(leading: 0.63em, spacing: 0.95em)
#include "estimates.typ"

#pdf.attach("/erdos-1122-lean.zip", read("/.lake/paper/erdos-1122-lean.zip", encoding: none),
  mime-type: "application/zip", relationship: "supplement",
  description: "Lean project, verification workflow, licences and Typst paper sources")
