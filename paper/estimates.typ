#heading(numbering: none)[Appendix A. Estimates for short averages]

Mangerel's theorem controls the average error in absolute value. A few very large errors could still dominate the average of the squares. To deduce (MS), we use Lemma 2.3 to control their contribution. Lemmas 2.2 and 2.6 will also be needed in Appendix C.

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

*Theorem 2.4 (Mangerel \[3\], Theorem 1.1).* Let $g: bb(N) -> bb(C)$ be additive, $X$ real and $10 <= h <= X/100$ an integer. Write $d_(g)(X) = (2/X) sum_(X/2 < m <= X) g(m)$ and $cal(B)_(g)(X)^2 = sum_(p^k <= X) abs(g(p^k))^2/p^k$. There is an absolute $C_M$ such that
$ 2/X sum_(X/2 < n <= X) abs(A_h g(n) - d_(g)(X))
  <= C_M (sqrt((log log h)/(log h)) + (log X)^(-1/800)) cal(B)_(g)(X). $

#pagebreak(weak: true)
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

*Deduction of (MS).* Choose $H$ large enough that $Psi_(Lambda,V)(H)<eta$. The estimates are uniform in the coefficients, so the bound in §2 holds for all sufficiently large $X$. Equivalently, if it failed for arbitrarily large $H$, we could choose an unbounded sequence of violating cutoffs for each such $H$. Interleaving those sequences at distinct cutoffs contradicts the qualitative family limit in Gu \[2\], Lemma 2.1 (see also \[4\], Lemma A.4). The reverse implication follows directly from (MS).

The next estimate controls the change in the center when we restrict to multiples of $p$. After dividing by $p$ the cutoff falls from $X$ to $X/p$, so primes above $X/p$ no longer contribute.

*Lemma 2.6 (prime tail; Gu \[2\], Lemma 3.1).* Let $0 < M <= 1/4$. For any set $cal(T)$ of primes at most $X$ with $sum_(p in cal(T)) 1/p <= M$,
$ sum_(p in cal(T)) 1/p sum_(X/p < q <= X) 1/q <= C_6 M log(2/M) + o(1), $
uniformly in $cal(T)$ for fixed $M$.

_Proof._ For $p≤X^(1-M)$, the lower endpoint $X/p$ is at least $X^M$. Thus 2.1 bounds the inner sum by $log(1/M)+O(1/(M log X))$. The outer weights sum to at most $M$ by hypothesis.

For larger $p$, interchange the sums. If $q>X^M$, the $p$-sum is at most $sum_(X^(1-M)<p≤X) 1/p≤2M+o(1)$ and the sum of $1/q$ on this range is $log(1/M)+o(1)$.

Finally, when $q≤X^M$ we must have $p>X/q$. By 2.1 the $p$-sum is at most $(2 log q+C)/(log X)$ for an absolute $C$. Multiplying by $1/q$ and summing gives at most $2M+o(1)$. $square.stroked$

#pagebreak(weak: true)
#heading(numbering: none)[Appendix B. Proof of the variance bound]

We prove Theorem 3.4 by counting the missing pairs in Figure 2 and separating out one direction, the logarithm. Write $N=floor(X)$, $P=\{p:p≤N\}$, and use the weights and inner product of §3. The correction for missing pairs is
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

To evaluate $"HS"^2$, put $alpha_p=(log p)/(log N)$. The condition $p q>N$ is now $alpha_p+alpha_q>1$. Thus the pairs in Figure 2 lie in a triangle in logarithmic coordinates. We first keep away from the axes by fixing $0<a<1/2$.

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

Keep the notation of §4.2. We first account for higher prime powers. Count each prime only once, giving $G^*=φ_(K)(sum_(p divides n) u_p-a)$. Before truncation the difference is a sum over exact powers $p^k ∥ n$, $k≥2$, of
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
