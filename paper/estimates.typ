#heading(numbering: none)[Appendix A. Estimates for short averages]

*Notation and exact statement of §2.* All logarithms are natural. Letters $p,q$ denote primes. Write
$ 𝔼_X F=X^(-1) sum_(1≤n≤X) F(n), quad A_H F(n)=1/H sum_(0≤j<H) F(n-j) quad (n≥H). $
Fix $Λ,V≥0$ and $η>0$. For every sufficiently large integer $H$ there exists $X_0$ such that, for all real $X≥X_0$ and all $|v_p|≤Λ$ with $sum_(p≤X) v_p^2/p≤V$,
$ 1/X sum_(H≤n≤X) abs(A_H z_(v)(n)-μ_v)^2≤η. $

The length is chosen before the cutoff and the weights. Mangerel's theorem controls the average absolute error. To pass to squares we use the fourth moment to control large errors. Lean takes the second route below, from one good length (@fig-windows).

*2.1. Prime sums.* Mertens' estimate is $sum_(p <= t) (log p)/p = log t + O(1)$ for $t >= 1$. Abel summation gives, uniformly for $2 <= y <= x$,
$ sum_(y < p <= x) 1/p = log ((log x)/(log y)) + O(1/(log y)), quad
  sum_(p <= x) (log p)^2/p = 1/2 log^2 x + O(log x). $
We also use $sum_(p <= x) 1/p = log log x + O(1)$ for $x >= 2$, and Chebyshev's bound $pi(x) << x/(log x)$.

*Lemma 2.2 (Turán–Kubilius, strongly additive).* For $X >= 1$ and real coefficients $v$, $bb(E)_X abs(z_v - mu_v)^2 <= C_2 sum_(p <= X) v_p^2/p$.

_Proof._ Split $v$ into positive and negative parts. It suffices to treat nonnegative coefficients $a$, at a cost of a factor of two. Put $S=sum_(p<=X) a_p^2/p$. Each prime $p$ occurs at most $X/p$ times and each pair of distinct primes at most $X/(p q)$ times. Thus $bb(E)_X z_a^2 <= S + mu_a^2$. Rounding down loses less than one multiple per prime, so $bb(E)_X z_a >= mu_a-X^(-1) sum_(p<=X) a_p$. Expanding the square now gives
$ bb(E)_X abs(z_a - mu_a)^2 <= S + (2 mu_a)/X sum_(p <= X) a_p
  <= S + 2S ((pi(X))/X sum_(p <= X) 1/p)^(1/2) << S, $
by Cauchy–Schwarz and 2.1. For $X<2$ the sums are empty. $square.stroked$

*Lemma 2.3 (fourth moment).* If $X >= 2$, $abs(v_p) <= Lambda$ and $sum_(p <= X) v_p^2/p <= V$, then $bb(E)_X abs(z_v - mu_v)^4 <= C_4 (V^2 + Lambda^2 V)$. For the general additive case see Elliott \[9\], Theorem 1.

_Proof._ Split $z_v-mu_v=s+t$ at $Y=X^(1/4)$. This choice lets us count products of four small primes directly. At the same time no integer up to $X$ contains four distinct primes larger than $Y$.

For the small primes, expand $s^4$. Each divisibility condition concerns a product $d$ of distinct primes. Replacing $X^(-1) floor(X/d)$ by $1/d$ gives the model in which each prime divides independently with probability $1/p$. The centered contribution at $p$ has second and fourth moments at most $v_p^2/p$ and $v_p^4/p$. A prime that appears only once gives zero by independence and centering. Only four equal primes or two pairs remain, for a total of at most $Lambda^2 V+3V^2$. Each tuple gives at most sixteen rounding errors of size at most $1/X$ before multiplication by the coefficients. Together these cost at most
$ 16/X (sum_(p <= Y) abs(v_p))^4 <= 16/X V^2 (sum_(p <= Y) p)^2 <= 16V^2. $
The sum $tau(n)$ over larger prime divisors has at most three terms. Hence $abs(tau(n))^4 <= 27 sum_(p divides n, p > Y) v_p^4$ and averaging gives $bb(E)_X abs(tau)^4<=27 Lambda^2 V$. Its center $nu=sum_(Y<p<=X) v_p/p$ satisfies $abs(nu)^4 <= V^2 (sum_(Y < p <= X) 1/p)^2 << V^2$ by Cauchy–Schwarz and 2.1. Apply $abs(a+b)^4 <= 8(abs(a)^4 + abs(b)^4)$ to $t=tau-nu$ and then to $s+t$. $square.stroked$

#pagebreak(weak: true)
*Theorem 2.4 (Mangerel \[3\], Theorem 1.1).* Let $g: bb(N) -> bb(C)$ be additive, $X$ real and $10 <= h <= X/100$ an integer. Write $d_(g)(X) = (2/X) sum_(X/2 < m <= X) g(m)$ and $cal(B)_(g)(X)^2 = sum_(p^k <= X) abs(g(p^k))^2/p^k$. There is an absolute $C_M$ such that
$ 2/X sum_(X/2 < n <= X) abs(A_h g(n) - d_(g)(X))
  <= C_M (sqrt((log log h)/(log h)) + (log X)^(-1/800)) cal(B)_(g)(X). $

Theorem 2.4 compares a short average with the mean on the upper half of the interval. We need one center for the whole interval. To obtain it we apply the theorem successively to the upper half, the next quarter and so on.

*Lemma 2.5 (mean square estimate; after Gu \[2\], Lemma 2.1).* For $Lambda,V >= 0$ and integers $H >= 10$, put
$ beta_H = C_M sqrt(2V) sqrt((log log H)/(log H)), quad
  Theta = C_4 (V^2 + Lambda^2 V), quad
  Psi_(Lambda,V)(H) = 2 beta_H^(2/3) Theta^(1/3). $
If $v^(X)$ is a family with $abs(v_p^(X)) <= Lambda$ and $sum_(p <= X) (v_p^(X))^2/p <= V$, write $z_X = z_(v^(X))$ and $mu_X = mu_(v^(X))$. Then
$ limsup_(X -> infinity) 1/X sum_(H <= n <= X) abs(A_H z_(X)(n) - mu_X)^2 <= Psi_(Lambda,V)(H), $
and $Psi_(Lambda,V)(H) -> 0$ as $H -> infinity$.

_Proof._ Put $F=A_H z_X-mu_X$. Each integer enters at most $H$ averages. Jensen's inequality and Lemma 2.3 therefore give $sum_(H<=n<=X) abs(F(n))^4 <= Theta X$. For any integer $r≥1$, Cauchy–Schwarz bounds the contribution from $n≤X 2^(-r)$ to the mean square by $2^(-r/2) Theta^(1/2)$. It remains to estimate the first $r$ intervals.

Consider $(Y/2,Y]$ for $Y=X 2^(-i)$, $0≤i<r$. For fixed $r,H$ and large $X$, Theorem 2.4 applies with $h=H$. Summing the powers of $1/p$ gives $cal(B)_(z_X)(Y)^2≤2V$ by strong additivity. The center on this interval differs from $μ_X$ for two reasons. Counting multiples rounds each endpoint, and the interval contains no prime above $Y$. Together these errors give
$ abs(d_(z_X)(Y)-mu_X) <= 2 Lambda pi(Y)/Y + Lambda sum_(Y<p<=X) 1/p = o(1) $
by 2.1, uniformly in the coefficients. Thus the mean of $|F|$ on this interval, with weight $2/Y$, is at most $beta_H+o(1)$. The fourth moment with the same weight is at most $2^(i+1) Theta$.

Hölder's inequality bounds the second moment by the first absolute moment to the power $2/3$ times the fourth moment to the power $1/3$. Multiplying by the interval's share $Y/(2X)$, its contribution is at most
$ 2^(-i-1) (beta_H+o(1))^(2/3) (2^(i+1) Theta)^(1/3). $
The weights $2^(-2(i+1)/3)$ form a geometric series with sum less than two. Take the upper limit as $X$ grows, then let $r$ tend to infinity to remove the omitted initial segment. $square.stroked$

*Deduction of (MS).* For every sufficiently large $H$ we have $Psi_(Lambda,V)(H)<eta$. The estimates are uniform in the coefficients, so the bound in §2 holds for all sufficiently large $X$. Equivalently, if it failed for arbitrarily large $H$, we could choose an unbounded sequence of violating cutoffs for each such $H$. Interleaving those sequences at distinct cutoffs contradicts the qualitative family limit in Gu \[2\], Lemma 2.1 (see also \[4\], Lemma A.4). The reverse implication follows directly from (MS).

#pagebreak(weak: true)
*Deduction of (MS) from one length.* Lean uses a theorem of luo-xiaohui \[16\], following Gu \[2\]. For fixed $Lambda,V,eta$ there is an integer $h>=1$ such that for every large integer $N$ and all admissible $v$,
$ 1/N sum_(h<=m<=N) abs(1/h sum_(j=1)^h z_(v)(m+j)-mu_v)^2<eta/2. $
Even when $m+j>N$, only primes up to $N$ enter $z_v$. The proof in \[16\] uses congruences up to $N^(1\/4)$ and the methods of Matomäki and Radziwiłł \[17\] for larger primes.

Take $N=floor(X)$. For $2h<=n<=N$, the $h$ integers ending at $n$ are those after $m=n-h$. They lie in $[1,N]$. These $m$ are distinct and $1/X<=1/N$, so
$ I_(X)(h)=1/X sum_(2h<=n<=X) abs(A_h z_(v)(n)-mu_v)^2<=eta/2. $
Now write $M_(X)(H)$ for the left side of (MS). For $k>=h$, split each average of length $h+k$ into the newest $h$ terms and the $k$ before them (@fig-windows). The square is convex, and shifting by $h$ turns the older part into an average of length $k$. Hence
$ (h+k)M_(X)(h+k)<=h I_(X)(h)+k M_(X)(k). $
The newest block ends at $n>=h+k>=2h$, so only $I_(X)(h)$ appears. Peel off blocks of length $h$ until the remaining length $r$ satisfies $h<=r<2h$. Each integer enters at most $r$ averages, so Jensen's inequality and Lemma 2.2 give $M_(X)(r)<=C_2 V$. Therefore
$ M_(X)(H)<=eta/2+(2h C_2 V)/H quad (H>=h). $
For $H>=h$ with $H>4h C_2 V\/eta$ this is below $eta$. The choice of $h$ is uniform in $v$, proving (MS) without Theorem 2.4. $square.stroked$

The next estimate controls the change in the center when we restrict to multiples of $p$. After dividing by $p$ the cutoff falls from $X$ to $X/p$, so primes above $X/p$ no longer contribute.

*Lemma 2.6 (prime tail; Gu \[2\], Lemma 3.1).* Let $0 < M <= 1/4$. For any set $cal(T)$ of primes at most $X$ with $sum_(p in cal(T)) 1/p <= M$,
$ sum_(p in cal(T)) 1/p sum_(X/p < q <= X) 1/q <= C_6 M log(2/M) + o(1), $
uniformly in $cal(T)$ for fixed $M$.

_Proof._ For $p≤X^(1-M)$, the lower endpoint $X/p$ is at least $X^M$. Thus 2.1 bounds the inner sum by $log(1/M)+O(1/(M log X))$. The outer weights sum to at most $M$ by hypothesis.

For larger $p$, interchange the sums. If $q>X^M$, the $p$-sum is at most $sum_(X^(1-M)<p≤X) 1/p≤2M+o(1)$ and the sum of $1/q$ on this range is $log(1/M)+o(1)$.

Finally, when $q≤X^M$ we must have $p>X/q$. By 2.1 the $p$-sum is at most $(2 log q+C)/(log X)$ for an absolute $C$. Multiplying by $1/q$ and summing gives at most $2M+o(1)$. $square.stroked$

#pagebreak(weak: true)
#heading(numbering: none)[Appendix B. Proof of the variance bound]

*Theorem 3.4 in full.* Write $N=floor(X)$, $P=\{p:p≤N\}$ and $lambda_p=log p$. The independent prediction in §3 is the sum of the individual variances:
$ w_p=frac(1-1/p,p), quad norm(v)^2=sum_(p in P) v_p^2 w_p, quad chevron.l v,lambda chevron.r=sum_(p in P) v_p lambda_p w_p. $
For fixed $K≥1$, uniformly for $|v_p|≤K$,
$ 𝔼_X abs(z_v-μ_v)^2 ≥ (1-σ) norm(v)^2 - (chevron.l v,lambda chevron.r^2)/norm(lambda)^2 - o(1), $
where $σ=σ(X)$ tends to $sqrt(π^2/6-1)<1$. We count the missing pairs in @fig-kernel and separate out the direction of the logarithm. The correction for missing pairs is
$ Q(v) = sum_(p,q in P, p q > N) (v_p v_q)/(p q). $
We count ordered pairs, including the diagonal to simplify the matrix calculation.

*Lemma 3.1 (second moment).* For fixed $K$ and $abs(v_p)≤K$, uniformly in the coefficients,
$ sum_(n<=N) (z_(v)(n)-mu_v)^2=N(norm(v)^2-Q(v))+E, quad E=o(N). $
_Proof._ The diagonal counts multiples of $p$. Off the diagonal we count multiples of $p q$, which gives zero for every missing pair. Write $floor(N/d)=N/d-theta_d$ with $0≤theta_d<1$. Expanding the square and collecting rounding errors gives
$ E = N sum_(p in P, p^2 > N) v_p^2/p^2 - sum_(p in P) v_p^2 theta_p
      - sum_(p != q, p q <= N) v_p v_q theta_(p q) + 2mu_v sum_(p in P) v_p theta_p. $
The first term restores the diagonal included in $Q$ and is $O(K^2 sqrt(N))$. The second and fourth together cost at most $K^2 pi(N)(1+2 sum_(p≤N) 1/p)=o(N)$. For the third, at least one of the two primes is at most $sqrt(N)$. Hence the number of ordered pairs is at most $2 sum_(p≤sqrt(N)) pi(N/p) << N (log log N)/(log N)$ by 2.1. $square.stroked$

We next measure how much of $Q$ remains after removing the logarithmic direction. Put
$ rho=Q(lambda)/norm(lambda)^2, quad "HS"^2=sum_(p,q in P,p q>N) 1/((p-1)(q-1)), quad sigma = ("HS"^2 - 2rho + 1)^(1/2). $

*Lemma 3.2 (spectral inequality).* For every $v$, $Q(v) <= (chevron.l v,lambda chevron.r^2)/norm(lambda)^2 + sigma norm(v)^2$.

_Proof._ Absorb the weights into the coordinates: $x_p=sqrt(w_p) v_p$ and $e_p=sqrt(w_p) lambda_p/norm(lambda)$. Then $e$ is a unit vector along the logarithm. In these coordinates the matrix of $Q$ is
$ T_(p q)=bb(1)_(p q>N)/sqrt((p-1)(q-1)), quad Q(v)=sum_(p,q) T_(p q) x_p x_q. $
The sum of the squared entries is $"HS"^2$, and the quadratic form at $e$ equals $rho$. Subtract the projection matrix with entries $e_p e_q$. Expanding the square shows that the sum of the squared entries left over is $"HS"^2-2rho+1=sigma^2$. By Cauchy–Schwarz the remaining form has absolute value at most $sigma sum_p x_p^2$. The projection accounts for the first term of the bound. $square.stroked$

*Lemma 3.3 (size of the remaining correction).* As $X -> infinity$, $rho -> 1$ and $"HS"^2 -> pi^2/6$. In particular $sigma_infinity := limsup_(X -> infinity) sigma = sqrt(pi^2/6-1) < 1$.

_Proof._ Mertens' estimate gives $sum_(N/p < q <= N) (log q)/q = log p + O(1)$ uniformly in $p$. Hence $Q(lambda) = sum_(p in P) (log p)^2/p + O(log N)$, while $norm(lambda)^2$ differs from that prime sum by $O(1)$. By 2.1 the prime sum is asymptotic to $1/2 log^2 N$, proving $rho -> 1$.

To evaluate $"HS"^2$, put $alpha_p=(log p)/(log N)$. The condition $p q>N$ is now $alpha_p+alpha_q>1$. Thus the pairs in @fig-kernel lie in a triangle in logarithmic coordinates. We first keep away from the axes by fixing $0<a<1/2$.

Give each $alpha_p$ with $N^a<p≤N$ mass $1/(p-1)$. These measures converge weakly on $[a,1]$ to $dif alpha/alpha$. Indeed, on each $(u,v] subset [a,1]$ the mass tends to $log(v/u)$ by 2.1 and $sum_(p > N^a) 1/(p(p-1)) = o(1)$; approximation by interval step functions then gives convergence for continuous test functions. The product measures converge as well, by approximation on rectangles. To integrate the indicator of $alpha+beta>1$, bound it above and below by continuous cutoffs that agree with it outside $abs(alpha+beta-1) <= epsilon$. The limiting product mass of this strip is at most $2 epsilon/a^2$. Letting $epsilon -> 0$, the pairs with $p,q > N^a$ therefore contribute in the limit
$ integral.double_(a <= alpha,beta <= 1, alpha+beta > 1) (dif alpha dif beta)/(alpha beta). $

It remains to bound the strips where a prime is at most $N^a$. For $p <= N^a$, the estimates in 2.1 and the replacement of $1/q$ by $1/(q-1)$ give
$ sum_(N/p < q <= N) 1/(q-1) = -log(1-alpha_p)+O(1/(log N))
  <= alpha_p/(1-a)+O(1/(log N)). $
By 2.1, $sum_(p <= t) (log p)/(p-1) = log t + O(1)$ and $sum_(p <= t) 1/(p-1) = O(1+log log t)$ for $t >= 2$. Summing against $1/(p-1)$ over $p <= N^a$ bounds that strip by $a/(1-a)+o(1)$. The other strip has the same bound. Letting $a$ decrease to zero thus gives the full limit
$ integral_0^1 (-log(1-alpha))/alpha dif alpha = sum_(k >= 1) 1/k^2 = pi^2/6, $
where the series follows by integrating the nonnegative power series for $-log(1-alpha)$. $square.stroked$

The kernel and its limit appear in Hildebrand \[10\], §4, and in the Plasma review \[13\]. The Lean proof uses a 30-bin upper bound instead and obtains $sigma <= 19/20$ for all sufficiently large $X$.

_Proof of Theorem 3.4._ Divide the identity of Lemma 3.1 by $X$ and use Lemma 3.2 to bound $Q$. The factor $N/X$ can be replaced by one at a cost of $o(1)$: the squared projection is at most $norm(v)^2$, Lemma 3.3 bounds $sigma$, and $norm(v)^2≤K^2 sum_(p≤X) 1/p=O_(K)(1+log log X)$. This gives the inequality in §3. $square.stroked$

#heading(numbering: none)[Appendix C. Comparison of the two truncations]

*The comparison in §4.3.* Let $K≥2$, $0<M<1/4$, $T=\{p≤X:|u_p|>1\}$, $a=sum_(p≤X,p∉T) u_p/p$ and $μ=μ_v$. The normalization in D.1 gives $sum_(p∈T) 1/p≤M$. With $G,Z$ as in §4.2, Gu's estimate \[2\], Lemma 5.1, is
$ limsup_X 𝔼_X abs(G-Z)^2 ≤ C_1 B, quad B=M/K^2+M^2 log(2/M)+K^2 M^2. $

We first account for higher prime powers. Count each prime only once, giving $G^*=φ_(K)(sum_(p divides n) u_p-a)$. Before truncation the difference is a sum over exact powers $p^k ∥ n$, $k≥2$, of
$ frac(f(p^k)-f(p),s_X)-c_X (k-1)log p. $
Omit multiples of $p^2$ for $p>P$ and of $p^(l+1)$ for $p≤P$. Their upper density is at most $sum_(p>P) p^(-2)+sum_(p≤P) p^(-l-1)$, as small as we wish. For fixed $P,l$ only finitely many terms remain, each tending to zero. On the omitted set the difference is at most $2K$ after truncation. Thus $𝔼_X abs(G-G^*)^2→0$.

Let $S_0$ sum the $u_p$ over primes outside $T$ dividing $n$, put $S=S_0-a$, and let $w$ count the prime divisors in $T$. For $w=0$ the error $|G^*-Z|$ is $(|S|-K)^+$. For $w=1$ it is at most $2|S|$ since truncation cannot increase distances. For $w≥2$ it is at most $|S|+K(1+w)$. Hence
$ abs(G^*-Z)^2 ≤ & S^2 bold(1)_(abs(S)>K)+6 S^2 bold(1)_(w≥1) \
  &+9 K^2 w(w-1). $
Lemma 2.3 bounds the first mean by $2C_4 M/K^2$. Counting pairs of distinct prime divisors gives $𝔼_X w(w-1)≤M^2$.

For the middle term we need to bound the small contributions on multiples of a prime $p∈T$. Write $n=p m$. Then $S_(0)(p m)=S_(0)(m)$ since $S_0$ omits $p$. At the shorter cutoff $y=X/p$ the prime center changes by at most
$ (M sum_(y<q≤X) 1/q)^(1/2) $
by Cauchy–Schwarz. Lemma 2.2 therefore gives
$ 𝔼_X (S^2 bold(1)_(p divides n)) ≤ frac(2M,p) (C_2+sum_(y<q≤X) 1/q). $
Summing over $T$ and using Lemma 2.6 bounds the middle term by $O(M^2 log(2/M))+o(1)$. Combining the three bounds and restoring $G$ gives the estimate in §4.3. $square.stroked$

#heading(numbering: none)[Appendix D. Details for §§4 and 5]

*D.1. The scale in §4.1.* For $s>0$ put
$ Φ_(X,s)(c)=c^2+sum_(p≤X) frac(min{(f(p)/s-c log p)^2,1},p), quad W_(X)(s)=min_(c in bb(R)) Φ_(X,s)(c). $
Choose $s_X$ so that $W_(X)(s_X)=M$ and a minimizing slope $c_X$. We justify these choices and prove
$ sum_(p≤X) frac(min{u_p^2,1},p)=M-c_X^2, quad sum_(p≤X, abs(u_p)<1) frac(u_p log p,p)=c_X. $

Comparison with $c=0$ restricts the minimum of $Φ_(X,s)$ to the compact interval $c^2<=sum_(p<=X) 1/p$. So the minimum $W_(X)(s)$ exists and varies continuously with $s$. For $s'>s$, replacing $c$ by $c s\/s'$ shows that $W_(X)(s')<=W_(X)(s)$. Taking $c=0$ gives $W_(X)(s)->0$ as $s->infinity$.

For fixed $s$, suppose $W_(X)(s)$ stayed bounded along a sequence of cutoffs. The minimizing slopes would then have a limit point $c^*$. Passing to the limit on each finite set of primes gives $Σ_(f)(s c^*)<infinity$, since rescaling a capped square costs at most a factor $max{1,s^2}$. This contradicts the hypothesis of Theorem E, so $W_(X)(s)->infinity$. Hence $s_X$ exists for large $X$, and $s_X->infinity$. Also $c_X^2<=M$, and in fact $c_X->0$: a nonzero limit point $b$ would give $sum_p min{(b log p)^2,1}\/p<=M$, which is impossible.

The first identity is the value of $Φ$ at the minimum. For the second, keep the smaller branch of each minimum at $c_X$. The resulting quadratic lies above $Φ$ and agrees with it at $c_X$, so its derivative vanishes there. At a tie, $|u_p|=1$, both branches would work, yet switching one changes the derivative by $plus.minus 2(log p)\/p$. So no tie occurs, and the vanishing derivative is the second identity.

*D.2. From drops to the upper bound (§§4.4–4.5).* Rises minus falls equal the endpoint change, at most $2K$. Twice the total fall plus $2K$ therefore bounds the total variation up to $X$:
$ "TV"(G) ≤ 2K+4K D_(δ)(X)+2δ X/s_X+2abs(c_X)log X. $
The last two terms are $o(X)$, also for $δ=δ_X=o(s_X)$ nonnegative. For fixed $H$, the squared change within a window is at most $2K$ times its variation. Each step occurs in at most $H$ windows. Thus
$ 1/X sum_(H≤n≤X) abs(G(n)-A_H G(n))^2 ≤ 8K^2 H frac(D_(δ)(X),X)+o(1). $
For $n≥H$ the shift $a$ cancels in
$ z-μ = (Z-G)+(G-A_H G)+A_(H)(G-Z)+(A_H z-μ). $
For $n<H$ we have $|z(n)|≤K log_2 H$ and $|μ|=O_(K)(1+log log X)$, contributing $o(1)$. Jensen bounds the third mean square by that of $G-Z$. Apply Appendix C to the first and third terms, and (MS) with tolerance $η$ to the last since $|v_p|≤K$ and $sum_(p≤X) v_p^2/p≤K^2 M$. If $D_(δ)(X_j)≤ε X_j$ along $X_j→∞$, Cauchy–Schwarz gives
$ limsup_j 𝔼_(X_j) abs(z-μ)^2 ≤ 8C_1 B+32K^2 H ε+4η. $

*D.3. The lower bound (§4.6).* Since $|φ_(K)(u)|≥min{|u|,1}$ and $1-1/p≥1/2$, D.1 gives $norm(v)^2≥(M-c_X^2)\/2$. Outside $T$, the second identity in D.1 gives the pairing of $v$ with $log p$ under the weights $1\/p$. On $T$ we use $sum_(p in T)1\/p<=M$. Correcting the weights to $w_p$,
$ |chevron.l v,lambda chevron.r| <= |c_X|+K M log X+K sum_p (log p)/p^2. $
Since $norm(lambda)^2 tilde 1/2 log^2 X$, the squared part along the logarithm has upper limit at most $2K^2 M^2$.
Thus Theorem 3.4 gives
$ liminf_X 𝔼_X abs(z-μ)^2 ≥ κ M/2-2K^2 M^2, quad κ=1-limsup_X σ>0. $

*D.4. The parameters.* First take $K≥2$ so large that $8C_1\/K^2<=kappa\/8$. Next take $0<M<1/4$ so small that
$ 8C_1 (M log(2/M)+K^2 M)<=kappa/8, quad 2K^2 M<=kappa/8. $
Then $8C_1 B<=kappa M\/4$ and $2K^2 M^2<=kappa M\/8$, and both conditions remain true if $M$ is made smaller. Put $eta=kappa M\/128$ and choose $H$ by (MS) with bounds $K$ and $K^2 M$. Set $ε_0=κ M\/(1024 K^2 H)$. With $epsilon=2epsilon_0$, the upper bound in D.2 is at most
$ kappa M(1/4+1/16+1/32)=11/32 kappa M, $
while D.3 gives at least $kappa M\/2-kappa M\/8=12/32 kappa M$.

*D.5. The remainder in §5.* Fix $eta>0$. Separate large prime values from small ones:
$ B_y=\{q>y:|g(q)|>1\}, quad h(n)=sum_(q divides n, q>y, q in.not B_y) g(q). $
The remainder equals $h$ at both ends of a step unless one endpoint contains a discarded prime power or a prime from $B_y$. Counting multiples at each endpoint bounds the upper density of these exceptions by
$ 2 sum_(q<=y) q^(-k)+2 sum_(q>y) q^(-2)+2 sum_(q in B_y) 1/q. $
Comparison with $sum_q q^(-2)$ handles the first two sums. The last is a tail of the convergent prime sum. For the remaining primes put $V_y=sum_(q>y,q in.not B_y) g(q)^2\/q$, which tends to zero. If $|Delta h|>eta$, at least one endpoint lies more than $eta\/2$ from any common center. Use the prime center at $floor(X)+1$ for both. Lemma 2.3 with $Lambda=1$ and Markov's inequality bound the upper density by $O(eta^(-4)(V_y^2+V_y))$, which tends to zero. $square.stroked$

#pagebreak(weak: true)
#heading(numbering: none)[Appendix E. The second proof for natural density] <appendix-e>

Here $bb(E)_Y$ and $"Var"_Y$ use the uniform probability on $1,...,floor(Y)$. This multiplies the average defined in Appendix A by $Y\/floor(Y)$. Fix $beta>0$. All $o(1)$ terms below are uniform for $X^beta<=Y<=X$, in the offset $a$ and in the weights.

*E.1. The starting variance.* Use only the inequalities for $K$ and $M$ at the start of D.4, before (MS) enters. We shrink $M$ once more in E.5. At the offset $a$ of §4.2, §4.6 and D.4 give $bb(E)_X abs(z-mu)^2>=3kappa M\/8-o(1)$, and §4.3 gives $bb(E)_X abs(G_a-Z)^2<=kappa M\/32+o(1)$. The mean of $z$ differs from $mu$ by $O(K pi(X)\/X)$, so $Z$ has variance at least $3kappa M\/8-o(1)$. The standard deviation changes by at most the root mean square of the difference, so
$ "Var"_X G_a>=(sqrt(3\/8)-sqrt(1\/32))^2 kappa M-o(1)>=kappa M\/8-o(1). $

*E.2. The test against small primes.* Let $|F|<=K_0$, and suppose the total variation of $F$ up to $Y$ is $o(Y)$. For weights with $|xi_p|<=L$ and $sum_p xi_p^2\/p<=V$, put
$ R_xi (n)=sum_(p<=Y^(1\/4)) xi_p (bold(1)_(p divides n)-1/p). $
We claim that $bb(E)_Y F R_xi=o(1)$. Let $tilde(R)(n)$ be the average of $R_xi$ over $n,...,n+H-1$. For two distinct primes and any two shifts, the simultaneous congruences select one class modulo the product, so each pair costs $O(1\/Y)$. For one prime $p$, write $H=ell p+r$ with $0<=r<p$; the window average of $bold(1)_(p divides n)-1\/p$ has mean square $r(p-r)\/(p^2 H^2)<=1\/(p H)$, again up to $O(1\/Y)$. There are at most $Y^(1\/2)$ pairs, so
$ bb(E)_Y tilde(R)^2<=V/H+O(L^2 Y^(-1\/2)). $
For fixed $H$, replacing $R_xi$ by $tilde(R)$ in the pairing with $F$ costs $o(1)$. The $O(H)$ terms near the ends use $|R_xi|<=2L Y^(1\/4)$. The rest pairs $R_xi$ with differences of $F$ over fewer than $H$ steps. Their mean square is at most $2K_0 H "TV"(F)\/floor(Y)=o(1)$, and Cauchy–Schwarz with $bb(E)_Y R_xi^2<=V+o(1)$ applies. So $|bb(E)_Y F R_xi|<=K_0 sqrt(V\/H)+o(1)$ for every $H$, which proves the claim. The claim is an average over primes: for a single $p$ the conditional mean of $F$ on the multiples of $p$ may still differ from $bb(E)_Y F$.

#pagebreak(weak: true)
*E.3. One move.* Let $I$ be the set of primes in $(Y^(1\/8),Y^(1\/4)]$. By Mertens' estimate, $sum_(p in I)1\/p->log 2$. With the threshold $0$ and the scale fixed, the argument of §4.4 bounds the variation of $G_a$ up to $Y$ by $2K+4K D(Y)+2|c_X|log Y=o(Y)$. The variation of $G_a^2$ is at most $2K$ times as large. For $j=1,2$ take weights on $I$ equal to the signs of $bb(E)_Y (G_a^j | p divides n)-bb(E)_Y G_a^j$. Since $p$ divides $n$ with probability $1\/p+O(1\/Y)$, E.2 gives
$ sum_(p in I) 1/p abs(bb(E)_Y (G_a^j | p divides n)-bb(E)_Y G_a^j)=o(1) quad (j=1,2). $
Add the two sums before choosing $p$: one prime $p in I$ makes both deviations $o(1)$. For $n=p m$ the conditional sample is uniform on $1<=m<=Y\/p$, and $G_a (p m)=G_(a-u_p)(m)$ unless $p$ divides $m$, which has probability at most $1\/p$. So $"Var"_(Y\/p)G_(a-u_p)="Var"_Y G_a+o(1)$. Matching only the mean square would not suffice, since the variance also depends on the mean.

*E.4. The chain of cutoffs.* After a move the cutoff lies in $[Y^(3\/4),Y^(7\/8)]$. Since $(7\/8)^11<1\/4$, every eleventh cutoff gives disjoint ranges $(Y^(1\/4),Y]$. Fix an integer $k>=1$ and make $11k$ moves, starting from $Y=X$ and the offset of §4.2. All cutoffs stay above $X^beta$ with $beta=(3\/4)^(11k)$, and the $o(1)$ errors add up over a bounded number of moves. The capped masses $sum min{u_p^2,1}\/p$ of the $k$ disjoint ranges add up to at most $M$. So at one of these cutoffs $Y$, the range $(Y^(1\/4),Y]$ has capped mass $A<=M\/k$, while $"Var"_Y G_a>=kappa M\/8-o(1)$ by E.1 and E.3.

*E.5. The final estimate.* At this $Y$, let $S_1$ and $S_2$ be the prime-centered sums of $u_p bold(1)_(|u_p|<=1)$ over the prime factors $p<=Y^(1\/4)$ and $Y^(1\/4)<p<=Y$ of $n$. Lemma 2.2 gives $bb(E)_Y S_1^2<=C M$ and $bb(E)_Y S_2^2<=C A$ for an absolute $C$. Let $mu'$ be the sum of the two centers, $b=φ_K (mu'-a)$, $U=G_a-b$ and $Z'=bb(E)_Y U^2$, so that $"Var"_Y G_a<=Z'$. Let $cal(E)$ be the event that some prime factor $p$ of $n$ has $|u_p|>1$.

Apply E.2 to $F=U^2$ with weight one on the primes $p<=Y^(1\/4)$ with $|u_p|>1$; their reciprocals add up to at most $M$. For larger primes use $U^2<=4K^2$ and the mass $A$. Hence
$ Z'_cal(E):=bb(E)_Y U^2 bold(1)_cal(E)<=M Z'+4K^2 A+o(1). $
Put $U_*=φ_K (sum_(p divides n)u_p-a)-b$. As in Appendix C, $bb(E)_Y abs(U-U_*)^2=o(1)$ uniformly in $Y$ and $a$. Outside $cal(E)$ the argument of the clip is $mu'-a+S_1+S_2$. Since $b=φ_(K)(mu'-a)$ and clipping is nondecreasing and 1-Lipschitz, $U_*^2<=U_(*) (S_1+S_2)$ there. Cauchy–Schwarz lets us return to $U$ at a cost of $o(1)$. E.2 with $F=U$ gives $bb(E)_Y U S_1=o(1)$. Splitting the remaining terms according to $cal(E)$ and applying Cauchy–Schwarz,
$ Z'<=Z'_cal(E)+sqrt(C M Z'_cal(E))+sqrt(C A Z')+o(1). $
Use $sqrt(C M Z'_cal(E))<=gamma M+C Z'_cal(E)\/(4gamma)$ and $sqrt(C A Z')<=Z'\/4+C A$. Take $gamma=kappa\/128$, shrink $M$ until $(1+C\/(4gamma))M<=1\/4$, and take $k$ with $2Q\/k<=kappa\/64$, where $Q=4K^2(1+C\/(4gamma))+C$. Then $Z'<=Z'\/2+gamma M+Q A+o(1)$, so
$ "Var"_Y G_a<=Z'<=2gamma M+2Q M\/k+o(1)<=kappa M\/32+o(1). $
This contradicts E.4. All choices precede $X->infinity$: first $K$, then $M$, then $k$. $square.stroked$
