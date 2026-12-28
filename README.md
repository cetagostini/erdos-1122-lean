# Large descents of additive functions

[Paper (PDF)](paper/erdos-1122.pdf) · [Typst source](paper/erdos-1122.typ) · [Lean statements](Challenge.lean) · [Proofs](Erdos1122/MainTheorems.lean) · [Palomar metadata](formalization.yaml)

## Introduction

An additive function satisfies $f(ab)=f(a)+f(b)$ whenever $a$ and $b$ have no common prime factor. This rule tells us how to compare a number with its factors. [Erdős Problem 1122](https://www.erdosproblems.com/1122) asks what we can learn instead by comparing each integer with its successor.

Let $D(X)$ count the steps $n\le X$ at which $f(n+1)<f(n)$. If the proportion of these descents tends to zero, must $f$ be a multiple of the logarithm? [Qiyuan Gu](https://hexagonmath.org/2612.00417v1) proved that it must.

We show that it suffices for the proportion to come arbitrarily close to zero along a sequence of larger and larger cutoffs. This is what *lower density zero* means. The proportion need not be assumed to have a limit.

## Main results

### Counting descents

**Theorem A.** The descents of a real additive function have lower density zero exactly when $f(n)=c\log n$ for all positive integers, with $c\ge0$.

Now fix a positive threshold and count only drops larger than that threshold. If the proportion has lower limit zero for **every** positive threshold, the same characterization holds with either sign of $c$. The sequence of cutoffs may depend on the threshold.

Two examples explain the distinction:

- The function $-\log n$ decreases at every step. Yet the drops tend to zero in size, so only finitely many exceed any fixed positive threshold.
- Add half a unit to $\log n$ at each even integer. The result is additive because two coprime factors cannot both be even. At every even step the extra half disappears, but the logarithm increases a little. Half the steps are descents, and none is larger than half a unit. One threshold alone can therefore miss a nonlogarithmic function.

### A uniform bound for large descents

We can recover an additive function from its values on prime powers. For example, $f(12)=f(4)+f(3)$. Start by testing how well a logarithm fits the values at primes:

$$
\Sigma_f(c)=\sum_p\frac{\min\{(f(p)-c\log p)^2,1\}}{p}.
$$

Each prime has weight $1/p$ because that fraction of integers is divisible by $p$. Capping the squared error at one prevents a few very large values from dominating the test.

**Theorem E.** If the sum diverges for every slope $c$, a fixed positive fraction of the steps are drops larger than any chosen positive threshold, once the cutoff is sufficiently large. The fraction is independent of the function and the threshold. Only the starting point may change.

The proof compares two estimates for the spread of the same sequence. In a bounded sequence, the total rise and total fall differ only by the change between the endpoints. Once we rescale the function and limit its range, too few large descents would force most terms close to their short averages. [Mangerel's theorem](https://doi.org/10.1007/s11139-022-00623-y) lets us compare those averages with a common value through [Gu's additive approximation](https://hexagonmath.org/pdf/2612.00417v1#page=9). This would leave less variation than the prime values require. [Section 4](paper/erdos-1122.pdf) gives the argument; the Lean development treats the [variation estimate](Erdos1122/TheoremE.lean) and [choice of averaging length](Erdos1122/TheoremEUniform.lean) separately.

### The contribution of a single prime power

**Theorem R.** If the sum converges at $c$, the condition in Theorem A for all positive thresholds forces $f(n)=c\log n$ with that very slope. The [Lean proof](Erdos1122/Rigidity.lean) needs no short-interval estimate.

In this case a discrepancy of size $a>0$ at a prime power $p^j$ forces both rises and drops. For every threshold strictly between zero and $a$, each direction has lower density at least $(p-1)/(2p^{j+1})$. Section 5 explains the factor of two: we pair steps so that the contribution of the chosen prime stays fixed while the others cancel. At least one step in each pair has a change as large as their average in the chosen direction.

The bound is sharp. Start with the indicator of multiples of 3 that are not multiples of 9. Add half a unit at every even integer. At threshold $3/4$, one period of 18 steps has two rises above the threshold (at 5 and 11) and two drops (at 6 and 12). Both frequencies equal $1/9$, exactly the bound for $p=3$ and $j=1$.

The [paper](paper/erdos-1122.pdf) gives the main argument in §§1–7. Appendices A–C contain the calculations for short averages, variance and truncation. The sharp numerical bound and the variable-threshold extension in §4 are written results, outside the ten formal statements.

## Formalization in Lean 4

The written proof uses Mangerel's short-interval theorem. Lean verifies the reduction to its real-valued case, **not the cited theorem itself**.

[Challenge.lean](Challenge.lean) imports only Mathlib. [Solution.lean](Solution.lean) imports the proofs under the same names in `Erdos1122.Main`. **M** is the real case of Mangerel's Theorem 1.1. **MS** says that short averages of strongly additive functions approach their prime mean in mean square, uniformly under fixed bounds on prime values and their weighted second moment. The window length is chosen before the cutoff and independently of the function.

| Declaration | Input | Conclusion |
| --- | --- | --- |
| `meanSquare_of_mangerel` | M | The qualitative estimate MS. |
| `erdos_1122` | M | Erdős's original density-zero implication, in the Formal Conjectures formulation. |
| `corollaryB` | MS | The same implication from MS alone. |
| `theoremA` | MS | The equivalence for all positive thresholds, allowing either sign of $c$. |
| `theoremA_nonneg` | MS | Lower density zero of all descents is equivalent to $f=c\log$ with $c\ge0$. |
| `theoremE` | MS | The absolute eventual lower bound when every prime sum diverges. |
| `theoremF` | MS | Exactly one case holds: a nonnegative logarithmic multiple; convergence for some $c$ outside that case with positive lower descent density; or divergence for every $c$ with the uniform bound. |
| `theoremF_caseII_arbitrarily_small` | Neither | In the middle case the natural descent density can be positive and arbitrarily small. |
| `theoremA_every_delta_needed` | Neither | A nonlogarithmic example has descent density $1/2$ but no drop larger than $1/2$. |
| `theoremR` | Neither | Convergence at a specified slope and the large-descent sparsity condition imply equality with that logarithm. |

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1122.lean) quantifies over positive coprime arguments, leaves $f(0)$ unconstrained and asks only for a real coefficient. Its density at positive integer cutoff $b$ is $D(b-1)/b$. The [statement bridge](Erdos1122/FCStatement.lean) checks definitional equality with the [specialized goal](Erdos1122/Goal.lean).

The development also covers lower logarithmic density, Hildebrand's density-one corollary, the strongly additive second moment and the variance bound. The [axiom checks](CampaignCheck.lean) cover these additional results. Lean proves an eventual spectral bound of $19/20$ and the qualitative MS. The sharper limit and the explicit rate appear in the [appendices](paper/estimates.typ).

## Reproducibility

Install [Lean via elan](https://lean-lang.org/install/). The [toolchain](lean-toolchain) is Lean 4.37.1 and the [manifest](lake-manifest.json) pins Mathlib and its dependencies. From the repository root:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true CampaignCheck.lean
lake env lean -DwarningAsError=true Check.lean
```

The ten `sorry` proofs in `Challenge.lean` are intentional statement holes. The solution uses only `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap, run the sandboxed comparison with the toolchain binaries on `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

The manual [GitHub preflight](https://github.com/cetagostini/erdos-1122-lean/actions/workflows/palomar.yml) calls the [Palomar verification workflow](.github/workflows/palomar.yml) for the selected commit and [configuration](comparator.json). It checks the formal comparison, including Lean and con-ron. It does not check the paper, establish novelty or [register the work](https://submit.palomar-registry.org/).

Build the [paper](paper/erdos-1122.pdf) with Python 3 and Typst 0.15.1 using `python3 paper/build.py`. The [figures](paper/figures.typ) compute their examples directly. The PDF embeds `erdos-1122-lean.zip`, containing the Lean project, verification workflow, licences and paper sources. Extract it with `pdfdetach -saveall paper/erdos-1122.pdf`.

## Related work and attribution

[Erdős (1946), p. 3](https://users.renyi.hu/~p_erdos/1946-06.pdf#page=3) poses the conjecture. [Gu's September archive](https://doi.org/10.5281/zenodo.22652136), credited there to Anonymous, supplies 51 of the 76 modules in `Erdos1122/`. They account for 7,020 of 12,307 lines (57%), counting whole files including comments and local edits, not verbatim reuse. `NormalizationSummable`, `MainNoV` and `TuranKubilius` also adapt parts of Gu's proofs. The [source inventory](LICENSES/README.md) records the changes.

Gu's [Lean reduction](Erdos1122/Main.lean) takes four cited hypotheses. Here the [variance bound](Erdos1122/SpectralTheorem34.lean), [normalization](Erdos1122/NormalizationSummable.lean) and [rigidity argument](Erdos1122/Rigidity.lean) remove the inputs from Ruzsa, Erdős and Hildebrand. The remaining input is Mangerel's Theorem 1.1.

[Mangerel (2026)](https://arxiv.org/abs/2610.08424v2) also uses Gu's argument along a subsequence and obtains a related logarithmic-density result. [Yu's December note](https://doi.org/10.5281/zenodo.24730845) adds a concentration hypothesis and explicitly says it does not treat the bare lower-density condition. [Hildebrand (1988)](https://doi.org/10.1090/S0002-9947-1988-0965752-X) supplies the classical difference law in the convergent case. The [Plasma AI review](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/arithmetic_functions/E1122/claims/evidence/verify/whole_claim/report.md) contains related variance, summability and periodic approximation arguments. We claim no priority for Problem 1122 or for the underlying methods.

Carlos Trujillo directed the project and is responsible for this release. AI agents developed the arguments, wrote the new Lean code, prepared the article and figures, and reviewed the work. [The metadata](formalization.yaml) and §9 describe the roles of Claude Opus 5.5, GPT-6.2 Sol, GPT-6.1 Terra and GPT-6.3 Astra. No independent human peer review is claimed.

## Maintenance and licence

This is a maintainer-only research record. **Please do not submit pull requests, issues or other contributions.** You may study, fork and reuse the work under the applicable licences.

[Apache-2.0](LICENSE) applies to this project, including the paper and the Formal Conjectures material. Gu’s code and the portions adapted from his archive retain [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The [source inventory](LICENSES/README.md) identifies them and records all third-party notices.
