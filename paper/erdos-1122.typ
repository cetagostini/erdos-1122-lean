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
    #v(4pt)
    Carlos Trujillo #h(8pt) · #h(8pt) December 2026
  ]
  #v(6pt)
  #block(inset: (x: 13pt))[
    #set align(left)
    #set text(size: 10.5pt)
    *Abstract.* A real additive function is a multiple of the logarithm if and only if, for each $δ>0$, its drops larger than $δ$ have lower density zero. Counting all drops instead singles out the nonnegative multiples. We adapt Gu's proof to obtain an absolute positive lower bound for the frequency of large drops when no logarithmic trend gives a convergent truncated prime sum. In the convergent case a discrepancy at one prime power forces both large rises and large drops, with a sharp local bound. Lean 4 checks the criterion and the uniform bound assuming a short-interval estimate, which it derives from a stated theorem of Mangerel. The local bound is a written refinement.
  ]
  #v(5pt)
  #line(length: 100%, stroke: rule)
]

#heading(numbering: none)[0. Which drops count?]

Add one half to $log n$ at every even integer. The resulting function
$ f(n)=log n+1/2 bold(1)_(2 divides n) $
is additive: $f(a b)=f(a)+f(b)$ for coprime positive integers. It drops at every even step, but never by as much as one half.

#figure(plots.bump(),
  alt: "The first sixteen differences alternate in sign. At the even steps they approach minus one half from above.",
  caption: [At even $n$ the change is $log(1+1/n)-1/2$. Counting only drops larger than $1/2$ misses every one.],
)

For any real additive $f$, put $Δ f(n)=f(n+1)-f(n)$ and, for $δ≥0$ and real $X≥1$,
$ D_(δ)(X)=hash {1≤n≤X:Δ f(n) < -δ}. $
Write $D=D_0$. Erdős #bib(1,15) asked whether $D(X)=o(X)$ forces $f=c log$. Gu #bib(2) proved that it does. What if the proportion merely comes arbitrarily close to zero?

*Theorem A.* The function $f$ is a real multiple of $log$ on all positive integers if and only if
$ liminf_(X→∞) frac(D_(δ)(X),X) = 0 quad "for every" δ>0. $
The coefficient can be taken nonnegative if and only if $liminf_(X→∞) D(X)/X=0$.

#colbreak()
The sequence of cutoffs may depend on $δ$. The sign distinction is necessary: $-log n$ decreases at every step, yet makes only finitely many drops larger than any fixed positive threshold.

*Corollary B.* The conclusion $f=c log$, $c≥0$, holds under Erdős's hypothesis and even when the descents have lower logarithmic density zero.

*Corollary C* (Hildebrand #bib(6)). If $Δ f(n)→0$ along a set of density one, then $f=c log$.

To see why a single threshold sometimes suffices, compare the values at primes with a logarithm. Put
$ Σ_(f)(c)=sum_p frac(min{(f(p)-c log p)^2,1},p). $

*Theorem E.* There is an absolute $ε_0>0$ such that if $Σ_(f)(c)=∞$ for every $c∈ℝ$, then for each $δ>0$,
$ D_(δ)(X)>ε_0 X quad (X≥X_(0)(f,δ)). $
The same bound holds for rises by applying the theorem to $-f$. Neither the function nor the threshold affects $ε_0$.

*Theorem F.* Exactly one case occurs:

- *I.* $f=c log$ with $c≥0$. There are no descents.
- *II.* Some $Σ_(f)(c)$ converges and I fails. The descents have positive lower density, which can be arbitrarily small.
- *III.* Every $Σ_(f)(c)$ diverges. Theorem E applies.

In II all drops can be smaller than a fixed threshold, as in the opening example. In III a positive fraction always exceeds it once $X$ is large enough.

#pagebreak(weak: true)
= Two ways to force a descent

== The divergent case

Suppose no logarithm makes the prime sum finite. Rescale $f$ until a small, fixed amount of the discrepancy remains. Subtract the best logarithmic trend and clip the residual to $[-K,K]$. The scale tends to infinity, so drops of bounded size now cost almost nothing. If large drops are also rare, the clipped sequence has little total variation and stays close to its short averages.

Clipping destroys additivity. Gu's key comparison is to clip the prime values instead and add them over the distinct prime divisors. Mangerel's theorem #bib(3) puts short averages of this second function close to a common center. It would follow that its variance is small.

But the variance cannot be that small. Two distinct primes $p,q$ cannot both divide an integer up to $X$ if $p q>X$. The corresponding missing pairs account for the principal correction to the independent model.

#figure(plots.kernel(),
  alt: "Rows and columns are primes up to thirty. Pairs with product greater than thirty form a staircase in the large-prime corner.",
  caption: [The kernel in §3 at $X=30$. The diagonal belongs to the matrix too; the exact count corrects for $p^2>X$ separately.],
)

The logarithm is the one direction we must subtract before the lower bound is useful. The minimizing slope controls this direction. Section 4 keeps the descent count in the variation estimate instead of discarding it as an error.

== The convergent case

Here the consecutive differences, unlike the values themselves, admit a periodic approximation outside a set of small density. Reflecting residue classes at all but one prime isolates its contribution. If $f$ differs from $c log$ at $p^j$, then at least half the appropriate residue classes exhibit that discrepancy in the chosen direction. Section 5 makes this quantitative.

#colbreak()
== Earlier results

Erdős #bib(1), p. 3, posed both the natural-density question and the density-one question of Corollary C. His Theorems VII and IX concern bounded prime values. The joint Gaussian assertion in IX, stated without proof, gives density $1/2$ for drops beyond each fixed threshold when $sum_p f(p)^2/p=∞$ and the prime values are bounded. Theorem E makes no size assumption, even on higher prime powers.

Kátai #bib(7) treated a lower limit of logarithmically weighted averages of $|Δ f|$ and cited an earlier interval criterion of Wirsing. These control both signs. Mangerel #bib(3), Corollary 1.7, proved rigidity for completely additive functions subject to a prime-tail condition and $D(X)≪X/(log X)^(2+α)$, $α>0$.

Gu's September proof #bib(2) treats all additive functions. Mangerel #bib(4) also runs a form of Gu's argument along a subsequence. His Theorem 3.1 applies to $exp f$: a local maximum with factor $e^δ$ gives a drop larger than $δ$. Thus logarithmic density zero of such drops gives convergence of some $Σ_(f)(c)$. This is a different averaging hypothesis. Yu #bib(5) gives a subsequence criterion with a concentration assumption and explicitly leaves the bare lower-density condition untreated.

We use Gu's normalization, clipping and short averages. In place of Ruzsa's estimate #bib(8) we give a variance argument related to Hildebrand #bib(10) and Kubilius #bib(11,12). A review hosted by Plasma AI #bib(13) already gives the kernel argument, a direct summability argument and the tail estimate below. We claim no priority for these methods or for Problem 1122.

== Notation

All logarithms are natural. Letters $p,q$ denote primes. We use $𝔼_X F=X^(-1) sum_(1≤n≤X) F(n)$ and
$ A_H F(n)=1/H sum_(0≤j<H) F(n-j) quad (n≥H). $
For coefficients on the primes up to $X$, put
$ z_(v)(n)=sum_(p divides n, p≤X) v_p, quad μ_v=sum_(p≤X) v_p/p. $
A _strongly additive_ function $z$ sums $z(p)$ over distinct prime divisors. Set $μ_(z)(Y)=sum_(p≤Y) z(p)/p$ and $φ_(K)(t)=max\{-K,min\{t,K\}\}$. Constants are absolute unless indicated.

#set page(columns: 1, header: running([Short intervals and variance]))
#include "estimates.typ"

#set page(columns: 2, header: running([The uniform bound]))
= Keeping the descent count

Assume every $Σ_(f)(c)$ diverges and fix $δ>0$. We prove Theorem E. The free parameters are $K≥2$, $0<M<1/4$ and an integer $H≥10$. The order in which we fix them will matter.

== Normalization

Following Gu #bib(2), minimize over $c∈ℝ$ the function
$ Φ_(X,s)(c)=c^2+sum_(p≤X) frac(min{(f(p)/s-c log p)^2,1},p). $
For $s>0$ the minimum $W_(X)(s)$ is attained. Comparing with $c=0$ restricts minimizers to the compact interval $c^2≤sum_(p≤X) 1/p$, so $W_X$ is continuous. Substituting $λ=s c$ shows that it is nonincreasing in $s$, and taking $c=0$ shows it tends to zero as $s→∞$.

At fixed $s$, $W_(X)(s)→∞$ as $X→∞$. Otherwise a sequence of minimizers at bounded cost would have a converging subsequence, say to $c^*$. Passing to the limit on each finite set of primes would give $Σ_(f)(s c^*)<∞$, since rescaling the truncated square costs at most a factor $max\{1,s^2\}$.

Thus for every large $X$ there is $s_X$ with $W_(X)(s_X)=M$, and $s_X→∞$. Choose a minimizer $c_X$ and put $u_p=f(p)/s_X-c_X log p$. Then $c_X^2≤M$ and in fact $c_X→0$: a nonzero limit point $b$ would give $sum_p frac(min{(b log p)^2,1},p)≤M$, which is impossible.

At this minimum we have
$ sum_(p≤X) frac(min{u_p^2,1},p) &= M-c_X^2, \
  sum_(p≤X, abs(u_p)<1) frac(u_p log p,p) &= c_X. $
For the second identity replace each minimum by its active branch at $c_X$. The resulting quadratic majorizes $Φ$ and agrees there, so has derivative zero. At a tie either branch would work, yet switching one changes the derivative by $±2 (log p)/p$. Hence no $|u_p|$ equals one.

== Two clippings

Let $T=\{p≤X:|u_p|>1\}$, so $sum_(p∈T) 1/p≤M$. Put $a=sum_(p≤X,p∉T) u_p/p$, $v_p=φ_(K)(u_p)$ and write $z=z_v$, $μ=μ_v$. Compare
$ G(n)&=φ_(K)(f(n)/s_X-c_X log n-a), \
  Z(n)&=z(n)-a. $
The first preserves order in its argument. In the second, (MS) applies to $z$.

== Cost of the comparison

We need Gu's estimate #bib(2), Lemma 5.1:
$ limsup_X 𝔼_X abs(G-Z)^2 &≤ C_1 B, \
  B &= M/K^2+M^2 log(2/M)+K^2 M^2. $
First replace $G$ by $G^*=φ_(K)(sum_(p divides n) u_p-a)$ for $n≤X$. The discrepancy inside the clipping is the sum over $p^k ∥ n$, $k≥2$, of
$ frac(f(p^k)-f(p),s_X)-c_X (k-1)log p. $
Outside a set of arbitrarily small upper density only finitely many such powers matter: remove multiples of $p^2$ for $p>P$ and of $p^(l+1)$ for $p≤P$. Their upper density is at most $sum_(p>P) p^(-2)+sum_(p≤P) p^(-l-1)$. Fix $P,l$ before sending $X$ to infinity. Each remaining term tends to zero; on the removed set clipping bounds the difference by $2K$. Thus $𝔼_X abs(G-G^*)^2→0$.

Write $S_(0)(n)=sum_(p divides n,p∉T)u_p$, $S=S_0-a$, and $w(n)=hash\{p∈T:p divides n\}$ for $n≤X$. If $w=0$ the error $|G^*-Z|$ is $(|S|-K)^+$; for $w=1$ it is at most $2|S|$ by the Lipschitz bound. For $w≥2$ it is at most $|S|+K(1+w)$. Squaring gives
$ abs(G^*-Z)^2 ≤ & S^2 bold(1)_(abs(S)>K)+6 S^2 bold(1)_(w≥1) \
  &+9 K^2 w(w-1). $
The first term has mean at most $2C_4 M/K^2$ by Lemma 2.3. Counting multiples of two distinct primes bounds $𝔼_X w(w-1)$ by $M^2$.

For $p∈T$ use $S_(0)(p m)=S_(0)(m)$. At $y=X/p$ the prime center changes by at most
$ (M sum_(y<q≤X) 1/q)^(1/2) $
by Cauchy–Schwarz. Lemma 2.2 therefore gives
$ 𝔼_X (S^2 bold(1)_(p divides n)) ≤ frac(2M,p) (C_2+sum_(y<q≤X) 1/q). $
Summing over $p∈T$ and applying Lemma 2.6 bounds the middle contribution by $O(M^2 log(2/M))+o(1)$. Combining the three estimates and restoring $G$ proves the comparison.#square

#pagebreak(weak: true)
== From drops to total variation

Put $N=floor(X)$. At the steps not counted by $D_(δ)(X)$, monotonicity and the Lipschitz bound for $φ_K$ give
$ (Δ G(n))^-≤δ/s_X+|c_X|log(1+1/n). $
At a counted step the cost is at most $2K$. Since $|t|=t+2t^-$, telescoping yields
$ sum_(1≤n<N) |Δ G(n)| ≤ & 2K+4K D_(δ)(X) \
  & +2δ X/s_X+2|c_X|log N. $
The distance from $G(n)$ to its backward average is at most $2K$ and at most the sum of absolute changes in that window. Multiply these bounds, then count each change in at most $H$ windows. Thus
$ frac(1,X) sum_(H≤n≤X) abs(G-A_H G)^2 \
  ≤8 K^2 H frac(D_(δ)(X),X)+o(1). $
The limit here is for fixed $H,K,M,f,δ$. The last two terms in the preceding variation estimate disappear after division by $X$. The term containing $D_δ$ is the one we keep.

== An upper bound for the variance

For $H≤n≤X$ split the centered sum as
$ z-μ = & (Z-G)+(G-A_H G) \
        & +A_(H)(G-Z)+(A_H z-μ). $
By Jensen, averaging cannot increase the normalized sum of squares over these windows. The first and third terms therefore cost at most $2 𝔼_X abs(G-Z)^2$ together before applying the four-term square bound. The $n<H$ contribute at most
$ H/X (K log_2 H+K sum_(p≤X) 1/p)^2=o(1) $
to the original variance. Also $|v_p|≤K$ and $sum_(p≤X) v_p^2/p≤K^2 M$. Extend $v$ by zero beyond $X$. Given $η>0$, (MS) bounds the fourth term's mean square by $η$ for every sufficiently large fixed $H$ and then all large $X$.

Along any sequence $X_j→∞$ with $D_(δ)(X_j)≤ε X_j$ we obtain
$ limsup_j 𝔼_(X_j) abs(z-μ)^2 \
  ≤ 8 C_1 B +32 K^2 H ε+4η. $
The coefficients and centers are those at $X_j$; the window length is the same throughout.

#colbreak()
== A lower bound for the same variance

With the weights of §3 we have
$ norm(v)^2≥1/2 sum_(p≤X) v_p^2/p ≥ 1/2 (M-c_X^2), $
since $|φ_(K)(u)|≥min\{|u|,1\}$. To control the logarithmic direction, split the pairing at $T$. Off $T$ use the derivative identity from §4.1, on $T$ use $sum_(p∈T)1/p≤M$, and correct the weights from $1/p$ to $(1-1/p)/p$. This gives
$ |chevron.l v,λ chevron.r| ≤ |c_X|+K M log X+K sum_p frac(log p,p^2). $
As $norm(λ)^2∼1/2 log^2 X$, the upper limit of the squared projection is at most $2 K^2 M^2$. Theorem 3.4 now gives
$ liminf_X 𝔼_X abs(z-μ)^2≥κ M/2-2 K^2 M^2, $
where $κ=1-limsup_X σ>0$. No constant here depends on the function or the size of the drop.

== Choosing the constants

First take $K$ so large that $8 C_1/K^2≤κ/8$. Next take $M$ so small that
$ 8 C_1 (M log(2/M)+K^2 M)&≤κ/8, \
  2 K^2 M&≤κ/8. $
Put $η=κ M/128$ and choose $H$ by (MS) with bounds $K,K^2 M$. Finally set
$ ε_0=frac(κ M,1024 K^2 H). $
If $D_(δ)(X)≤2ε_0 X$ for arbitrarily large $X$, §4.5 along those cutoffs gives an upper limit at most
$ κ M(1/4+1/16+1/32)=11/32 κ M. $
Section 4.6 gives a lower limit at least $12κ M/32$ along the full sequence. This contradiction proves the strict eventual inequality in Theorem E.#square

*How far can the threshold move?* The error in §4.4 uses only $δ/s_X→0$. Thus for any nonnegative $δ_X=o(s_X)$, with the normalization fixed as above, we still have $D_(δ_X)(X)>ε_0 X$ eventually. This is not a prescribed growth rate independent of $f$, nor is it part of the formal comparison.

#set page(columns: 2, header: running([A single prime power]))
= A discrepancy at one prime power

*Theorem R.* Suppose $Σ_(f)(c)<∞$. If for every $δ>0$ the drops larger than $δ$ have lower density zero, then $f(n)=c log n$ for all $n≥1$ with this same $c$.

This qualitative statement also follows from the symmetric difference law #bib(1,6). We prove a local estimate by counting residues. It makes the size of the obstruction explicit.

*Local bound (written only).* Put $g=f-c log$. If $a=|g(p^j)|>0$ for some prime $p$ and $j≥1$, then for each $0<δ<a$ each of the two sets
$ \{n: Δ f(n)>δ\}, quad \{n: Δ f(n) < -δ\} $
has lower density at least
$ frac(p-1,2p^(j+1)). $
Here and throughout this section $Σ_(f)(c)<∞$. The bound is sharp (§7). Its mechanism is the symmetry of the other prime contributions, also visible in the local factors of the difference law #bib(6,13).

== A finite model

Choose integers $y≥p$, $k>j$. For each prime $q≤y$ keep the value $g(q^l)$ at integers of exact $q$-adic valuation $l<k$, and put zero at multiples of $q^k$. Call this periodic function $L_q$. This includes the value $g(1)=0$ at units. Write
$ W=product_(q≤y) q^k, quad L=sum_(q≤y)L_q, quad R=g-L. $
The first difference $Δ L$ is periodic modulo $W$. Since $L_(q)(-n)=L_(q)(n)$, the reflection $n↦-1-n$ reverses the sign of $Δ L_(q)(n)$.

== Fixing one coordinate

On residues satisfying $p^j∥(n+1)$ we have $Δ L_(p)(n)=g(p^j)$. Their proportion is $(p-1)/p^(j+1)$. By the Chinese remainder theorem there is an involution $ι$ modulo $W$ given by
$ ι n &≡ n mod p^k, \
  ι n &≡ -1-n mod q^k quad (q≤y, q≠p). $
It preserves the selected residues. All contributions except the one at $p$ cancel in
$ Δ L(n)+Δ L(ι n)=2 g(p^j). $
At least half therefore have the sign of $g(p^j)$ and absolute difference at least $a$. A fixed point satisfies the same bound. Reflecting at _all_ primes gives the opposite sign with the same frequency.

#colbreak()
== Discarding the other primes

For any $η>0$ we claim that the upper density of $|Δ R|>η$ tends to zero as $y,k→∞$. Write
$ B_y=\{q>y:|g(q)|>1\}, quad h(n)=sum_(q divides n, q>y, q∉B_y) g(q). $
We have $R(n)=h(n)$ and $R(n+1)=h(n+1)$ unless one of the two integers is divisible by a discarded prime power or by a prime in $B_y$. Counting multiples up to $floor(X)+1$ bounds the upper density of the exceptions by
$ 2 sum_(q≤y) q^(-k)+2 sum_(q>y) q^(-2)+2 sum_(q∈B_y) 1/q. $
All three terms tend to zero. This uses summability in the last term and domination by $sum_q q^(-2)$ in the first.

For the remaining primes put
$ V_y=sum_(q>y,q∉B_y) g(q)^2/q → 0. $
Apply Lemma 2.3 at $floor(X)+1$ to $h$, whose prime values have modulus at most one. Use the _same_ center for $h(n)$ and $h(n+1)$. If $|Δ h|>η$, one of the two values is more than $η/2$ from it. Markov's inequality bounds the upper density by $O(η^(-4)(V_y^2+V_y))$. This proves the claim.

Choose $η=(a-δ)/3$. For large $n$ the term $c log(1+1/n)$ has modulus below $η$. Outside $|Δ R|>η$ a model difference at least $a$ thus gives $Δ f>δ$, and likewise for the negative sign. First take lower densities with the period fixed, then let $y,k$ tend to infinity. This proves the local bound. For Theorem R it forces $g$ to vanish on every prime power. Coprime additivity finishes the proof.#square

= Deductions

If every positive threshold gives lower density zero, Theorem E forces convergence for some $c$, and R gives $f=c log$. Conversely $c log(1+1/n)→0$. For $δ=0$, a negative slope makes every step a descent; a nonnegative slope makes none. This proves A. The alternatives in F partition the functions according to convergence and the sign condition. In II the lower density must be positive by A.

#pagebreak(weak: true)
For Corollary B let $A$ be the set of descents. If $D(t)≥b t$ eventually, partial summation gives
$ sum_(n≤X,n∈A) 1/n = D(X)/X+integral_1^X D(t)/t^2 dif t ≥ b log X-O(1). $
So the lower logarithmic density, the lower limit of the sum divided by $log X$, dominates the lower natural density. For C, each set counted by $D_δ$ with $δ>0$ lies outside the density-one sequence except for finitely many terms. Apply A in both cases.#square

= Sharpness

*Small positive densities.* For prime $p$ and $t>log(1+1/p)$, take
$ f(n)=log n+t bold(1)_(p divides n). $
Only multiples of $p$ start a descent. Its size there is $t-log(1+1/n)$, strictly less than $t$. Thus $D(X)=floor(X/p)$, while $D_(t)(X)=0$. This function is not logarithmic, yet $Σ_(f)(1)=frac(min{t^2,1},p)$. Letting $p$ grow proves the assertion in case II. Mangerel #bib(3), §1.2.1, gives a related completely additive example. Our choice $p=2$, $t=1/2$ gives Figure 1.

*Equality in the local bound.* Take $c=0$ and
$ f(n)=bold(1)_(3∥ n)+1/2 bold(1)_(2 divides n). $
The function is additive, its prime sum converges and $f(3)=1$. At threshold $3/4$, a change in the first indicator must be reinforced by the second to count.

#figure(plots.period(),
  alt: "Over one period of eighteen steps there are jumps of three halves at five and eleven, drops of three halves at six and twelve, and fourteen changes of magnitude one half.",
  caption: [The rises at $5,11$ and drops at $6,12$ give density $2/18=1/9$ in each direction, exactly the bound in §5 for $p=3$, $j=1$.],
)

*No uniform starting point.* For $Y≥2$ count only distinct prime factors larger than $Y$. This function has divergent $Σ_(f)(c)$ for every $c$: on large primes the truncated numerator is one. But no drop occurs up to $Y$. The cutoff in Theorem E must depend on $f$.

#colbreak()
= What Lean proves

The #source("Challenge.lean")[statement file] imports only Mathlib. The #source("Solution.lean")[solution] imports #source("Erdos1122/MainTheorems.lean")[the proofs]. The ten declarations selected for comparison lie in `Erdos1122.Main`. Here M denotes the real case of Mangerel's Theorem 1.1, and S denotes (MS).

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

M is an explicit premise, not a Lean theorem here. The first row derives S from M. The next two conclude the Formal Conjectures proposition #bib(14), with natural density zero and no sign in the conclusion. Its density at cutoff $b$ is $D(b-1)/b$ for positive integers $b$; the value $f(0)$ is irrelevant. Both equivalences in A include their converses. F includes mutual exclusion.

The further Lean results include Corollary C, the signed and lower-logarithmic-density versions of B, Lemma 2.2 and Theorem 3.4. Lean uses an eventual $σ≤19/20$ and proves the qualitative (MS), not the displayed rate in Lemma 2.5. It proves R by two reflections and a tail estimate, without the numerical lower bound of §5. The moving threshold, the equality example and the delayed cutoff are written arguments only.

Gu's archive supplies 51 of 76 modules, including the fourth-moment proof. Three of the other 25 adapt parts of his code. The comparison allows only `propext`, `Classical.choice` and `Quot.sound`. This tests the implications, not the analytic premise, the exposition or priority.

#set page(columns: 1, header: running([Sources and reproducibility]))
= Authorship and review

#columns(2, gutter: 19pt)[
  #set par(justify: false)
  Carlos Trujillo directed the work and is responsible for this release. AI agents in Oh My Pi developed the arguments, wrote the new Lean code and prepared the text and figures. No independent human peer review is claimed.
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

#heading(numbering: none)[Reproduction]
#block[
  #set text(size: 10pt)
  The attached `erdos-1122-lean.zip` contains the #link(repo)[Lean project], licences, workflow and paper sources. Extract with `pdfdetach -saveall erdos-1122.pdf`. Unzip and run `lake exe cache get`, then `lake build` with Lean 4.37.1. The manifest pins Mathlib at `58f6e1ab`. Run `python3 paper/build.py` with Typst 0.15.1 to rebuild this PDF.
]
#text(size: 10pt)[The paper and project are licensed under #source("LICENSE")[Apache-2.0]. The #source("LICENSES/README.md")[material from Gu's archive] retains #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0].]
#v(6pt)
#text(size: 8.6pt, fill: gray)[Supplement SHA-256 #h(4pt) #raw(sys.inputs.at("source-digest"))]
#pdf.attach("/erdos-1122-lean.zip", read("/.lake/paper/erdos-1122-lean.zip", encoding: none),
  mime-type: "application/zip", relationship: "supplement",
  description: "Lean project, verification workflow, licences and Typst paper sources")
