= Preliminary estimates

*2.1 Prime sums.* Mertens' estimate is $sum_(p <= t) (log p)/p = log t + O(1)$ for $t >= 1$. Abel summation gives, uniformly for $2 <= y <= x$,
$ sum_(y < p <= x) 1/p = log ((log x)/(log y)) + O(1/(log y)), quad
  sum_(p <= x) (log p)^2/p = 1/2 log^2 x + O(log x). $
We also use $sum_(p <= x) 1/p = log log x + O(1)$ for $x >= 2$, and Chebyshev's bound $pi(x) << x/(log x)$.

*Lemma 2.2 (Turán–Kubilius, strongly additive).* For $X >= 1$ and real coefficients $v$, $bb(E)_X abs(z_v - mu_v)^2 <= C_2 sum_(p <= X) v_p^2/p$.

_Proof._ Splitting $v$ into its positive and negative parts reduces the claim to nonnegative coefficients $a$ at the cost of a factor of two. Put $S = sum_(p <= X) a_p^2/p$. Since the count of multiples of $d$ is $floor(X/d)$, we have $bb(E)_X z_a^2 <= S + mu_a^2$ and $bb(E)_X z_a >= mu_a - X^(-1) sum_(p <= X) a_p$. Thus
$ bb(E)_X abs(z_a - mu_a)^2 <= S + (2 mu_a)/X sum_(p <= X) a_p
  <= S + 2S ((pi(X))/X sum_(p <= X) 1/p)^(1/2) << S, $
by Cauchy–Schwarz and §2.1. The claim is trivial for $X < 2$. $square.stroked$

*Lemma 2.3 (fourth moment).* If $X >= 2$, $abs(v_p) <= Lambda$ and $sum_(p <= X) v_p^2/p <= V$, then $bb(E)_X abs(z_v - mu_v)^4 <= C_4 (V^2 + Lambda^2 V)$. For the general additive case see Elliott \[9\], Theorem 1.

_Proof._ Put $Y = X^(1/4)$ and split $z_v - mu_v = s + t$ at $Y$. In the expansion of $s^4$, replace each divisibility average $X^(-1) floor(X/d)$ by $1/d$, where $d$ is the product of the distinct primes in the term. The resulting terms give the fourth moment of a sum of independent centered variables $v_p (B_p - 1/p)$, where $B_p$ is Bernoulli with parameter $1/p$. Their second and fourth moments are at most $v_p^2/p$ and $v_p^4/p$, respectively. Only single fourth moments and products of two second moments survive, giving a total at most $Lambda^2 V + 3V^2$. Expanding the four centered indicators costs at most $16/X$ per prime tuple, before multiplying by its coefficients. The total error is bounded by
$ 16/X (sum_(p <= Y) abs(v_p))^4 <= 16/X V^2 (sum_(p <= Y) p)^2 <= 16V^2. $
For $n <= X$ at most three distinct primes $p > Y$ divide $n$. Thus the uncentered large-prime sum $tau(n)$ satisfies $abs(tau(n))^4 <= 27 sum_(p divides n, p > Y) v_p^4$, giving $bb(E)_X abs(tau)^4 <= 27 Lambda^2 V$. Its center $nu = sum_(Y < p <= X) v_p/p$ satisfies $abs(nu)^4 <= V^2 (sum_(Y < p <= X) 1/p)^2 << V^2$ by §2.1. Apply $abs(a+b)^4 <= 8(abs(a)^4 + abs(b)^4)$ to $t = tau - nu$ and then to $s+t$. $square.stroked$

*Theorem 2.4 (Mangerel \[3\], Theorem 1.1).* Let $g: bb(N) -> bb(C)$ be additive, $X$ real and $10 <= h <= X/100$ an integer. Write $d_(g)(X) = (2/X) sum_(X/2 < m <= X) g(m)$ and $cal(B)_(g)(X)^2 = sum_(p^k <= X) abs(g(p^k))^2/p^k$. There is an absolute $C_M$ such that
$ 2/X sum_(X/2 < n <= X) abs(A_h g(n) - d_(g)(X))
  <= C_M (sqrt((log log h)/(log h)) + (log X)^(-1/800)) cal(B)_(g)(X). $

*Lemma 2.5 (uniform short-interval estimate in $ell^2$; after Gu \[2\], Lemma 2.1).* For $Lambda,V >= 0$ and integers $H >= 10$, put
$ beta_H = C_M sqrt(2V) sqrt((log log H)/(log H)), quad
  Theta = C_4 (V^2 + Lambda^2 V), quad
  Psi_(Lambda,V)(H) = 2 beta_H^(2/3) Theta^(1/3). $
If $v^(X)$ is a family with $abs(v_p^(X)) <= Lambda$ and $sum_(p <= X) (v_p^(X))^2/p <= V$, write $z_X = z_(v^(X))$ and $mu_X = mu_(v^(X))$. Then
$ limsup_(X -> infinity) 1/X sum_(H <= n <= X) abs(A_H z_(X)(n) - mu_X)^2 <= Psi_(Lambda,V)(H), $
and $Psi_(Lambda,V)(H) -> 0$ as $H -> infinity$.

_Proof._ Put $F = A_H z_X - mu_X$. Jensen's inequality and Lemma 2.3 give $sum_(H <= n <= X) abs(F(n))^4 <= Theta X$: each $m <= X$ occurs in at most $H$ windows. For an integer $r >= 1$, Cauchy–Schwarz bounds the contribution of $n <= X 2^(-r)$ to the normalized second moment by $2^(-r/2) Theta^(1/2)$.

For $Y = X 2^(-i)$, $0 <= i < r$, Theorem 2.4 applies with $h = H$ once $X$ is large. Strong additivity gives $cal(B)_(z_X)(Y)^2 <= 2V$ by summing the prime-power weights. Counting multiples on $(Y/2,Y]$ gives $abs(d_(z_X)(Y) - mu_(z_X)(Y)) <= 2 Lambda pi(Y)/Y$. Also $abs(mu_(z_X)(Y) - mu_X) <= Lambda sum_(Y < p <= X) 1/p = o(1)$ by §2.1. Hence the band's $2/Y$-normalized first absolute moment of $F$ is at most $beta_H + o(1)$, uniformly in the coefficients for fixed $r,H$. Its fourth moment with that normalization is at most $2^(i+1) Theta$. Hölder's inequality bounds the band's contribution to the $1/X$-normalized second moment by
$ 2^(-i-1) (beta_H + o(1))^(2/3) (2^(i+1) Theta)^(1/3). $
Take the limit superior in $X$, sum the band bounds using $sum_(i >= 0) 2^(-2(i+1)/3) < 2$, and let $r -> infinity$ to remove the tail. $square.stroked$

*(MS).* For any $Lambda,V >= 0$ and $eta > 0$, and every sufficiently large integer $H$, there is $X_0$ such that, for every $X >= X_0$ and every strongly additive $z$ with $abs(z(p)) <= Lambda$ and $sum_(p <= X) z(p)^2/p <= V$,
$ 1/X sum_(H <= n <= X) abs(A_H z(n) - mu_(z)(X))^2 <= eta. $
This is the only consequence of Theorem 2.4 used below. Choose $H$ with $Psi_(Lambda,V)(H) < eta$ and apply the uniform bound in the proof. Equivalently, one can use the qualitative family limit of Gu \[2\], Lemma 2.1 (see also \[4\], Lemma A.4): failure of (MS) for arbitrarily large $H$ would give violating functions at successive cutoffs tending to infinity for each such $H$. Interleaving those sequences into one family contradicts that limit, and (MS) implies the family limit directly.

*Lemma 2.6 (prime tail; Gu \[2\], Lemma 3.1).* Let $0 < M <= 1/4$. For any set $cal(T)$ of primes at most $X$ with $sum_(p in cal(T)) 1/p <= M$,
$ sum_(p in cal(T)) 1/p sum_(X/p < q <= X) 1/q <= C_6 M log(2/M) + o(1), $
uniformly in $cal(T)$ for fixed $M$.

_Proof._ For $p <= X^(1-M)$ the inner sum is at most $log(1/M) + O(1/(M log X))$. For $p > X^(1-M)$ interchange the sums. If $q > X^M$, the $p$-sum is at most $sum_(X^(1-M) < p <= X) 1/p <= 2M+o(1)$, and the sum of $1/q$ on this range is $log(1/M)+o(1)$. If $q <= X^M$, the $p$-sum is at most $sum_(X/q < p <= X) 1/p <= (2 log q+C)/(log X)$ for an absolute $C$. Its contribution, summed against $1/q$, is at most $2M+o(1)$ by §2.1. $square.stroked$

= The variance of bounded strongly additive functions

Let $X >= 2$, $N = floor(X)$ and $P = {p : p <= N}$. Put $w_p = (1-1/p)/p$, $chevron.l a,b chevron.r = sum_(p in P) a_p b_p w_p$ and $norm(v)^2 = chevron.l v,v chevron.r$. With $lambda_p = log p$, define
$ Q(v) = sum_(p,q in P, p q > N) (v_p v_q)/(p q), quad rho = Q(lambda)/norm(lambda)^2, $
$ "HS"^2 = sum_(p,q in P, p q > N) 1/((p-1)(q-1)), quad sigma = ("HS"^2 - 2rho + 1)^(1/2). $
All sums over prime pairs count ordered pairs.

*Lemma 3.1 (exact second moment).* If $abs(v_p) <= K$ on $P$, then $sum_(n <= N) (z_(v)(n) - mu_v)^2 = N(norm(v)^2 - Q(v)) + E$, where
$ abs(E) <= K^2 (N sum_(p in P, p^2 > N) p^(-2) + pi(N) + N_(2)(N) + 2pi(N) sum_(p in P) 1/p) = o(N) $
for fixed $K$, uniformly in $v$. Here $N_(2)(N)$ counts ordered pairs of distinct primes of product at most $N$.

_Proof._ Write $floor(N/d) = N/d - theta_d$, with $0 <= theta_d < 1$. In the expansion of the second moment, the diagonal counts are $floor(N/p)$; the off-diagonal counts are $floor(N/(p q))$, zero when $p q > N$. Using $sum_(p != q) v_p v_q/(p q) = mu_v^2 - sum_(p in P) v_p^2/p^2$ gives
$ E = N sum_(p in P, p^2 > N) v_p^2/p^2 - sum_(p in P) v_p^2 theta_p
      - sum_(p != q, p q <= N) v_p v_q theta_(p q) + 2mu_v sum_(p in P) v_p theta_p. $
The diagonal correction comes from including $p=q$ in $Q$. This gives the stated bound since $abs(mu_v) <= K sum_(p in P) 1/p$. The diagonal tail is $O(N^(-1/2))$ before multiplication by $N$, and
$ N_(2)(N) <= 2 sum_(p <= sqrt(N)) pi(N/p) << (N log log N)/(log N) $
by §2.1; the remaining terms are $o(N)$ by the same prime estimates. $square.stroked$

*Lemma 3.2 (spectral inequality).* For every $v$, $Q(v) <= (chevron.l v,lambda chevron.r^2)/norm(lambda)^2 + sigma norm(v)^2$.

_Proof._ Let $x_p = sqrt(w_p) v_p$, $e_p = sqrt(w_p) lambda_p/norm(lambda)$ and $T_(p q) = bb(1)_(p q > N)/sqrt((p-1)(q-1))$. Then $e$ is a unit vector, $Q(v) = sum_(p,q) T_(p q) x_p x_q$, $sum_(p,q) T_(p q)^2 = "HS"^2$ and $sum_(p,q) T_(p q) e_p e_q = rho$. It follows that $sum_(p,q) (T_(p q)-e_p e_q)^2 = sigma^2$. Cauchy–Schwarz bounds the quadratic form of this residual matrix by $sigma sum_p x_p^2$ in absolute value, and the form of $(e_p e_q)$ is $(chevron.l v,lambda chevron.r^2)/norm(lambda)^2$. $square.stroked$

*Lemma 3.3.* As $X -> infinity$, $rho -> 1$ and $"HS"^2 -> pi^2/6$. In particular $sigma_infinity := limsup_(X -> infinity) sigma = sqrt(pi^2/6-1) < 1$.

_Proof._ Mertens' estimate gives $sum_(N/p < q <= N) (log q)/q = log p + O(1)$ uniformly in $p$. Hence $Q(lambda) = sum_(p in P) (log p)^2/p + O(log N)$, while $norm(lambda)^2$ differs from that prime sum by $O(1)$. By §2.1 the prime sum is asymptotic to $1/2 log^2 N$, proving $rho -> 1$.

Fix $0 < a < 1/2$ and write $alpha_p = (log p)/(log N)$. The measures placing mass $1/(p-1)$ at $alpha_p$ for $p > N^a$ in $P$ converge weakly on $[a,1]$ to $dif alpha/alpha$. Indeed, on each $(u,v] subset [a,1]$ the mass tends to $log(v/u)$ by §2.1 and $sum_(p > N^a) 1/(p(p-1)) = o(1)$; approximation by interval step functions then gives convergence for continuous test functions. The product measures converge as well, by approximation on rectangles. To integrate the indicator of $alpha+beta>1$, bound it above and below by continuous cutoffs that agree with it outside $abs(alpha+beta-1) <= epsilon$. The limiting product mass of this strip is at most $2 epsilon/a^2$. Letting $epsilon -> 0$, the pairs with $p,q > N^a$ therefore contribute in the limit
$ integral.double_(a <= alpha,beta <= 1, alpha+beta > 1) (dif alpha dif beta)/(alpha beta). $

It remains to bound the strips where a prime is at most $N^a$. For $p <= N^a$, §2.1 and the replacement of $1/q$ by $1/(q-1)$ give
$ sum_(N/p < q <= N) 1/(q-1) = -log(1-alpha_p)+O(1/(log N))
  <= alpha_p/(1-a)+O(1/(log N)). $
By §2.1, $sum_(p <= t) (log p)/(p-1) = log t + O(1)$ and $sum_(p <= t) 1/(p-1) = O(1+log log t)$ for $t >= 2$. Summing against $1/(p-1)$ over $p <= N^a$ bounds that strip by $a/(1-a)+o(1)$. The other strip has the same bound. Letting $a$ decrease to zero thus gives the full limit
$ integral_0^1 (-log(1-alpha))/alpha dif alpha = sum_(k >= 1) 1/k^2 = pi^2/6, $
where the series follows by integrating the nonnegative power series for $-log(1-alpha)$. $square.stroked$

The kernel and its limit appear in Hildebrand \[10\], §4, and in the Plasma review \[13\]. The Lean proof uses a 30-bin upper bound instead and obtains $sigma <= 19/20$ for all sufficiently large $X$.

*Theorem 3.4 (variance lower bound; cf. Hildebrand \[10\], Lemma 1 with $k=1$).* For fixed $K >= 1$, uniformly in $abs(v_p) <= K$ on $P$,
$ bb(E)_X abs(z_v-mu_v)^2 >= (1-sigma) norm(v)^2 - (chevron.l v,lambda chevron.r^2)/norm(lambda)^2 - o(1). $
_Proof._ Combine Lemmas 3.1 and 3.2 and divide by $X$. Replacing $N/X$ by $1$ in the main term costs $o(1)$: the projection is at most $norm(v)^2$, $sigma$ is bounded by Lemma 3.3, and $norm(v)^2 <= K^2 sum_(p <= X) 1/p = O_(K)(1+log log X)$. $square.stroked$
