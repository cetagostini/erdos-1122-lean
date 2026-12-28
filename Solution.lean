module

public import Erdos1122.MainTheorems

/-!
# Solution: the proofs of the statements in `Challenge.lean`

Every theorem named in `comparator.json` is proved in `Erdos1122/MainTheorems.lean`, under the same
name and with the same statement as in `Challenge.lean`; the definitions those statements use are
the ones of the proof development, which `Challenge.lean` restates verbatim. Importing
`Erdos1122.MainTheorems` therefore supplies the whole solution, and `lake comparator` checks the
correspondence, the axioms (`propext`, `Quot.sound`, `Classical.choice`) and the kernel replay.
-/
