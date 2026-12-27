# Sources for the ergodic decomposition

This directory contains the 19 Lean files needed to import
[PaperLib.Probability.Ergodic.ErgodicDecomposition](PaperLib/Probability/Ergodic/ErgodicDecomposition.lean)
with Lean 4.36.0 and mathlib at
[fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
They are unmodified. Both upstream licenses are included.

| Directory | Source | License |
| --- | --- | --- |
| PaperLib | [Google DeepMind formal-papers at 73c76b4](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib) | [Apache 2.0](PaperLib/LICENSE) |
| TauCeti | [Tau Ceti at d91980b](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti) | [Apache 2.0](TauCeti/LICENSE) |

The evaluation code for probability measures in Tau Ceti lets
[InvariantFactor](../LedrappierYoung/InvariantFactor.lean) use a countably
generated factor. PaperLib supplies the component kernel, its invariance,
the disintegration identity and almost sure ergodicity.
[EntropyDecomposition](../LedrappierYoung/EntropyDecomposition.lean)
proves the KS entropy integral from these facts.

Run `sha256sum -c SHA256SUMS` in this directory to check the source and
license files. The project axiom audit also covers these modules.
