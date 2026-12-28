# Large descents of additive functions

[Paper (PDF)](paper/erdos-1122.pdf) · [Typst source](paper/erdos-1122.typ) · [Lean statements](Challenge.lean) · [Proofs](Erdos1122/MainTheorems.lean) · [Palomar metadata](formalization.yaml)

## Introduction

Let $f$ be a real-valued arithmetic function satisfying $f(ab)=f(a)+f(b)$ for all coprime positive integers $a,b$. For $X\ge1$ and $\delta\ge0$, define

$$
D_\delta(X)=\#\{1\le n\le X:f(n+1)<f(n)-\delta\},\qquad D(X)=D_0(X).
$$

[Erdős Problem 1122](https://www.erdosproblems.com/1122) asks whether $D(X)=o(X)$ implies $f(n)=c\log n$ for some real $c$. [Qiyuan Gu](https://hexagonmath.org/2612.00417v1) proved this implication. The present work replaces natural density by lower natural density and distinguishes descents by their magnitude.

The written proof uses [Mangerel's short-interval theorem](https://doi.org/10.1007/s11139-022-00623-y). The Lean formalization proves the reduction to its real-valued case, **not the cited theorem itself**. No growth condition or assumption of complete additivity is required.

## Main results

### Characterization by lower density

**Theorem A.** There exists $c\in\mathbb R$ such that $f(n)=c\log n$ for every $n\ge1$ if and only if

$$
\liminf_{X\to\infty}\frac{D_\delta(X)}{X}=0\qquad\text{for every }\delta>0.
$$

The sequence of cutoffs may depend on $\delta$. For $\delta=0$ alone, the condition characterizes precisely the multiples with $c\ge0$. For example, $-\log n$ decreases at every step, but its consecutive differences tend to zero.

A single positive threshold does not suffice. The additive function $f(n)=\log n+\tfrac12\mathbf{1}_{2\mid n}$ satisfies $D(X)=\lfloor X/2\rfloor$ and $D_{1/2}(X)=0$.

### Uniform lower bound in the divergent case

Consider the truncated prime sum

$$
\Sigma_f(c)=\sum_p\frac{\min\{(f(p)-c\log p)^2,1\}}{p}.
$$

**Theorem E.** If the sum diverges for every real $c$, there is one absolute $\varepsilon_0>0$ such that for every fixed $\delta>0$,

$$
D_\delta(X)>\varepsilon_0 X\qquad(X\ge X_0(f,\delta)).
$$

The same constant works for every such $f$ and every threshold. The starting point cannot be uniform: count only distinct prime factors larger than $Y$. Every prime sum above diverges, yet there are no drops up to $Y$.

[Gu's argument](https://hexagonmath.org/pdf/2612.00417v1#page=9) compares two ways of clipping the function after rescaling and subtracting a logarithmic trend. One retains order and the other retains additivity. In [§4](paper/erdos-1122.pdf) we keep the descent count in the total variation bound. A fixed averaging length then gives a positive lower bound independent of the function. See [the variation estimate](Erdos1122/TheoremE.lean) and [the uniform choice of window](Erdos1122/TheoremEUniform.lean).

### Rigidity in the convergent case

**Theorem R.** If $\Sigma_f(c)$ converges, the lower-density condition in Theorem A implies $f(n)=c\log n$ for the same $c$. The [Lean proof](Erdos1122/Rigidity.lean) requires no short-interval hypothesis. It approximates the differences by a periodic function, then reflects residue classes to isolate the contribution of one prime.

**Sharp local bound.** Under the same convergence hypothesis, suppose $a=|f(p^j)-c\log(p^j)|>0$ for some prime $p$ and $j\ge1$. For every $0<\delta<a$, rises and descents larger than $\delta$ each have lower density at least $(p-1)/(2p^{j+1})$. Section 5 gives the counting argument. Equality holds for the function

$$
f(n)=\mathbf{1}_{3\mid n,\,9\nmid n}+\tfrac12\mathbf{1}_{2\mid n}.
$$

Here $c=0$ and $f(3)=1$. At threshold $3/4$, the rises occur at $5,11$ and the drops at $6,12$ modulo 18. Both frequencies equal $1/9$. Neither this bound nor the moving-threshold observation in §4 is among the ten formal claims.

## Formalization in Lean 4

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

The development also covers lower logarithmic density, Hildebrand's density-one corollary, the strongly additive second moment and the variance bound. The [axiom checks](CampaignCheck.lean) cover these additional results. Lean proves an eventual spectral bound of $19/20$ and the qualitative MS, not the sharper limit and explicit rate in the [written estimates](paper/estimates.typ).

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
