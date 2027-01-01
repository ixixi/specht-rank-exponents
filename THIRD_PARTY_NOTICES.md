# Licenses and source acknowledgements

YURI ODAGIRI licenses the Lean development and comparison code under
[Apache License 2.0](LICENSE). The [paper](paper/main.pdf) and
[LaTeX source](paper/main.tex) are by YURI ODAGIRI and carry the
[Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/).
The archived paper is available at [Zenodo](https://doi.org/10.5281/zenodo.25847476).

## Included Lean sources

The two libraries under [vendor](vendor/README.md) are also by YURI
ODAGIRI. They are included under Apache License 2.0. See the
[module hashes](vendor/SHA256SUMS) and the revision list below.

- [InvariantTensorRank](https://github.com/ixixi/invariant-tensor-rank/tree/5a7ea1e71389302c3848f686ccb649dfc99b677a) supplies the tensor rank and power definitions, among other results.
- [SpechtRankSeparation](https://github.com/ixixi/specht-rank-separation/tree/9f84c35d9bba97ce4b3c3e12afc9e03fd8b5d4c4) supplies the harmonic spaces, intersection forms and spectral points.
- [Polytabloid and OrbitFlag](https://github.com/ixixi/specht-rank-separation/tree/51a68462cd912378708d18e56868b1f3cf608607) come from a later revision of the same project.

Two included files contain local proof adaptations. See
[the changes to Flag.lean and Tensor.lean](vendor/README.md#local-proof-adaptations).

The [Challenge](PalomarA3a/Challenge.lean) gathers the relevant definitions
and the proof of existence of a rank decomposition from the library and
these dependencies. The proof of spectral attainment adapts the mathematical
argument in L. Schrijver, [A proof of Strassen's semiring theorem](https://homepages.cwi.nl/~lex/files/strassen.pdf),
Propositions 4 and 5.

## Build dependencies

[Lean](https://github.com/leanprover/lean4/tree/v4.35.0) and
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
are distributed separately. They and the other dependencies in the
[Lake manifest](lake-manifest.json) retain their respective licenses
and notices.
