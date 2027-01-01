# Licenses and source credits

The original material in [cetagostini/erdos-1122-lean](https://github.com/cetagostini/erdos-1122-lean)
is released under [Apache-2.0](../LICENSE). Carlos Trujillo is the author and responsible maintainer.
Reused material retains its existing license, as listed below. All paths are relative to the repository
root unless noted. The Lean line ranges refer to the current module-system sources and the original archive.

## From Q. Gu's archive: CC BY 4.0

The archive `erdos-1122-lean.zip` is at Zenodo record
[10.5281/zenodo.22652136](https://doi.org/10.5281/zenodo.22652136), version 2 of
[10.5281/zenodo.22651918](https://doi.org/10.5281/zenodo.22651918). The archive's SHA-256 is
`e991c5e9bc861f4fe9bb6f3f8e14b0f6ceb22b2000045efe9ae02e7b339fb51a`.
The Zenodo record credits "Anonymous"; the
[Hexagon revision](https://hexagonmath.org/2612.00417v1) names the author, Q. Gu.
The archive is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), which includes a
disclaimer of warranties (Section 5). The material from Gu listed below retains those terms; the
[full text](CC-BY-4.0.txt) accompanies the source and the paper supplement.

- 48 modules in `Erdos1122/` are unchanged except for the module-system headers: `module`, `public import`
  in place of `import`, and `@[expose] public section`. They are `AdditiveExpansion`, `AssemblyStatements`,
  `Averaging`, `BackwardMoments`, `BernoulliFourth`, `CenterErrors`, `CenterShift`, `ClippedComparison`,
  `Clipping`, `ComparisonFamily`, `ConcentrationConclusion`, `Constants`, `DensityOne`, `DivisorFourth`,
  `DyadicCover`, `DyadicShortIntervals`, `FiniteCounting`, `FiniteCutoffMoment`, `HigherPowerComparison`,
  `HildebrandBridge`, `HildebrandStatements`, `Interpolation`, `Limits`, `LogarithmicRigidity`, `Main`,
  `Minimizer`, `MixedMoment`, `MovingCenters`, `Normalization`, `NormalizedExistence`, `ObservableVariation`,
  `PrimeHarmonic`, `PrimeLogSquare`, `PrimeMoment`, `PrimePowerCenter`, `PrimePowers`, `PrimeProjection`,
  `PrimeReciprocal`, `PrimeTail`, `Projection`, `SecondMoment`, `ShortIntervalTheorem`, `ShortIntervals`,
  `Statements`, `StrongAdditive`, `VarianceLower`, `Variation`, and `WindowAssembly`.
- Three further modules, `Scale`, `StrongFourthMoment`, and `SymmetricDistribution`, have the same header
  changes plus proof repairs for the pinned mathlib API.
- `Check.lean` is Gu's check file with the module-system header added.
- `Erdos1122.lean` keeps Gu's root imports, converted to `public import`, under the new `module` header. The
  campaign's imports follow the line `-- campaign modules`.
- `lakefile.toml` renames Gu's package from `erdos1122` to `Erdos1122`, drops the version line, adds the
  `Challenge` and `Solution` libraries to the default targets, sets `requiresModuleSystem = true`,
  and pins mathlib to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. `lean-toolchain` changes Gu's Lean pin
  from 4.33.0 to 4.37.1.

Gu's code is also reused in the following campaign modules. The upstream paths in this list are relative
to `Erdos1122/` in the archive.

- `Erdos1122/NormalizationSummable.lean`: lines 17–27 and 29–104 reuse the monotonicity, compactness,
  and rescaling arguments from `Normalization.lean` lines 21–31 and 43–119, with one unused fact removed
  from the rescaling proof. Lines 107–134 adapt `Normalization.lean` lines 122–151 to take non-summability
  directly instead of assuming Erdős V. Lines 137–171 adapt the normalization-family construction in
  `NormalizedExistence.lean` lines 90–123 to use that same hypothesis.
- `Erdos1122/MainNoV.lean`: lines 24–52 adapt `Main.lean` lines 27–55. The new proof splits on truncated
  prime summability and uses the campaign's rigidity and normalization lemmas instead of Erdős V and
  Hildebrand. The closing argument at lines 35–52 is copied from upstream lines 38–55 apart from indentation.
- `Erdos1122/TuranKubilius.lean`: lines 270–341 adapt `estimate55_of_ruzsa` in `MixedMoment.lean` lines
  146–217. The adaptation uses the unconditional Turán–Kubilius bound in place of the Ruzsa input and
  replaces `if_pos` with `ite_eq_left`. The preceding docstring credits Gu.
- `Erdos1122/Descent/Transport.lean` adapts the retained-set proof in Gu's
  `HigherPowerComparison.lean` to allow the cutoff and the normalization to vary separately.

`Challenge.lean` also restates Gu's definitions that its statements use: `backwardWindowAverage` from `Variation`,
`shortIntervalMoment` from `DyadicCover`, `IsStronglyAdditive`, `primeCenter`, and `primeMoment` from `StrongAdditive`,
and `IsAdditive`, `decreaseCount` and `TruncatedPrimeSummable` from `Statements`.

## From Formal Conjectures: Apache-2.0

The sources are
[`FormalConjecturesForMathlib/Data/Set/Density.lean`](https://github.com/google-deepmind/formal-conjectures/blob/4266d98adf3e3ffbebdf6ae441395ca64205cc0a/FormalConjecturesForMathlib/Data/Set/Density.lean)
(Copyright 2025 The Formal Conjectures Authors) and
[`FormalConjectures/ErdosProblems/1122.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1122.lean)
(Copyright 2026 The Formal Conjectures Authors). The links pin the exact upstream revisions.
The license text is in [`Apache-2.0.txt`](Apache-2.0.txt).

- `Erdos1122/FCStatement.lean` and `Challenge.lean` copy the declarations `Set.partialDensity` and
  `Set.HasDensity` and the proposition of `Erdos1122.erdos_1122` from those files.
- `Erdos1122/Goal.lean` specializes the density definitions to `β = ℕ` and `A = Set.univ` and restates
  the proposition as `Erdos1122.Pinned.Goal`.

Each of the three files contains an Apache-2.0 notice and retains the attribution of the upstream
`partialDensity` definition to [b-mehta/unit-fractions](https://github.com/b-mehta/unit-fractions).

## Short-interval proofs from goldbach-proofs: Apache-2.0

`Erdos1122/Intervals/` adapts selections of two files from
[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/99902c2bc14b6f097f42b8fc63f0ecc4a78bc697/lean/Conjectures/Erdos)
at `99902c2bc14b6f097f42b8fc63f0ecc4a78bc697`, under [Apache-2.0](Apache-2.0.txt).
Each module header gives the original line ranges. The port splits sections into modules,
adjusts helper visibility at those boundaries and updates proofs for Lean 4.37.1 and mathlib `58f6e1ab`.

- `PrimeWindows` and `GoodWindow`: [P1122.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/99902c2bc14b6f097f42b8fc63f0ecc4a78bc697/lean/Conjectures/Erdos/P1122.lean#L4-L1294)
  by `luo-xiaohui`, following Qiyuan Gu (2026). Only the development through
  `weak_mangerel_short_interval` is used, not the upstream solution of #1122.
- The other 23 modules in that directory: [P1201.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/99902c2bc14b6f097f42b8fc63f0ecc4a78bc697/lean/Conjectures/Erdos/P1201.lean)
  by `kingsznhone` ([source commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0120cd5b1a0a834c07588b2629ce4229cf4ac772)).
  The original credits [OpenAI math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6)
  (including `JointDickman` and `TwoPointCorrelations`), PrimeNumberTheoremAnd MertensClassical,
  and [Chojecki's 2026 note](https://www.ulam.ai/research/erdos1201.pdf) applying
  [Matomäki–Radziwiłł](https://annals.math.princeton.edu/2016/183-3/p06) to #1201.

## From cetagostini/erdos-66-lean and the Palomar template: Apache-2.0

The Typst layout in `paper/erdos-1122.typ`, the figure helpers in `paper/figures.typ`, the paper builder
`paper/build.py` and the workflow `.github/workflows/palomar.yml` come from
[cetagostini/erdos-66-lean](https://github.com/cetagostini/erdos-66-lean). The paper files and builder
were adapted for Problem 1122; the preflight workflow is reused unchanged. The copied and adapted
portions retain their upstream license; see [`Apache-2.0.txt`](Apache-2.0.txt).

`lake-manifest.json` is derived from the
[Palomar template's manifest](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/lake-manifest.json)
(Apache-2.0), with the package named `Erdos1122`.

## Release additions: Apache-2.0

The 27 campaign modules in `Erdos1122/` are `Converses`, `FCStatement`, `Final`, `Goal`, `LogDensity`, `MainNoV`,
`MainTheorems`, `MeanSquareHypothesis`, `NormalizationSummable`, `Rigidity`, `RigidityCounting`, `RigidityLocal`,
`RigidityTail`, `Sharpness`, `SpectralBlocks`, `SpectralErrors`, `SpectralMertens`, `SpectralOperator`,
`SpectralSecondMoment`, `SpectralTheorem34`, `SpectralVariance`, `TheoremA`, `TheoremE`, `TheoremEUniform`,
`TuranKubilius`, `WindowBlocks`, and `WindowEndpoints`. The reused portions are identified above. Together with
the 51 modules from Gu's archive, the 25 ported modules in `Erdos1122/Intervals/` and the five root Lean files,
the release contains 108 Lean files.

Other original release material includes `CampaignCheck.lean`, `Solution.lean`, the new portions of
`Challenge.lean`, `comparator.json`, `formalization.yaml`, `.gitignore`, `README.md`, this inventory, and
the text and new figures of *Large descents of additive functions* in `paper/`. The paper sources are
`paper/erdos-1122.typ`, `paper/estimates.typ` and `paper/figures.typ`; the rendered paper is
`paper/erdos-1122.pdf`. The local `.build/` directory is ignored and not shipped.
