The modules under `SpechtRankSeparation/`, except for the two listed below,
come from
[Tensor Rank along the Invariant Flag of Two-Row Specht Modules, flag-9](https://github.com/ixixi/specht-rank-separation/tree/9f84c35d9bba97ce4b3c3e12afc9e03fd8b5d4c4).
Paths relative to this directory agree with those at the linked revision.
Two additional files from the same project supply proofs for the harmonic
model and spanning. Both are unmodified at commit
`51a68462cd912378708d18e56868b1f3cf608607`.

- [Polytabloid.lean](SpechtRankSeparation/Polytabloid.lean) identifies the span of two-row polytabloids with the harmonic kernel.
- [OrbitFlag.lean](SpechtRankSeparation/OrbitFlag.lean) expresses all invariant trilinear forms in the span of the intersection forms.

The files under `InvariantTensorRank/` come from
[Uniform Rank Bounds and Common Rank-One Bases for Permutation-Invariant Tensors](https://github.com/ixixi/invariant-tensor-rank/tree/5a7ea1e71389302c3848f686ccb649dfc99b677a).
They include the imports of `Products`, `Normalization`, `Rees`, `Words`
and `Uniform`. All three source revisions use the same Lean toolchain and
dependency versions as this project.

## Local proof adaptations

Two files use explicit proof steps to keep the generated constants
independent of the name of the module that contains them.

- [Flag.lean](SpechtRankSeparation/Flag.lean) proves the zero and scalar
  multiplication cases of `Harmonic` with pointwise extensionality and
  an explicit rewrite of the finite sum.
- [Tensor.lean](InvariantTensorRank/Tensor.lean) gives the pointwise
  equality criterion in `Tensor.coordinates` as a local equivalence.

The definitions and theorem statements retain their original mathematical
content. All other bundled modules are unchanged. The
[SHA256SUMS](SHA256SUMS) file records the hashes of the included files.
