# Cancellation and Rank Exponents of Two-Row Specht Invariants

[Preprint](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean declarations](checks/Verify.lean)

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. The proofs assume no unproved external theorems. The checks for [public declarations](checks/Verify.lean) and [private lemmas](checks/Private.lean) report no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

How much can cancellation lower the rank of a sum of invariant tensors?

Consider the complex two-row Specht module $[N-t,t]$ with $N\ge 3t$. Its invariant trilinear forms have an intersection basis $F_0,\ldots,F_D$, where $D=\lfloor t/2\rfloor$. Write $R$ for tensor rank and let $N$ grow with $t/N\to\alpha\in(0,1/3]$. For a nonzero sum $T=\sum_{i=0}^D c_i F_i$, let $S$ be the set of indices with $c_i\ne 0$.

**Sparse sums.** For any bound $w_D=o(D)$, uniformly over all complex coefficients with $1\le |S|\le w_D$, Theorem 18.4 gives

$$
\frac{1}{N}\log_2 R(T)
=\frac{1}{N}\log_2\max_{i\in S}R(F_i)+o(1).
$$

In fact, a loss of at least $\delta>0$ on this scale eventually requires more than $\kappa D$ occupied indices for some $\kappa>0$ depending only on $\alpha,\delta$. The same conclusions hold for border rank and asymptotic rank.

## Individual basis elements

A normalized spectral point $\phi$ assigns a nonnegative real number to each tensor. The maximum over all such points is the asymptotic rank. At a projective point $p$, expand the curve

$$
V(u,v)=\sum_{i=0}^D u^{D-i}v^i F_i
$$

in a local coordinate. Let $b_\phi(\alpha,p,s)$ denote the limiting normalized log of the largest spectral value among the Taylor coefficients through order $\lfloor sD\rfloor$. For fixed $\phi$ these profiles are continuous, nondecreasing and concave on $[0,1]$. They share the endpoint value $g_\phi=b_\phi(\alpha,p,1)$.

At $0=[1:0]$ the Taylor coefficients are $F_0,\ldots,F_D$. At $\infty=[0:1]$ the order is reversed. These two lists suffice to determine the exponent of any single basis element. For $i/D\to s$,

$$
\lim\frac{1}{N}\log_2 R(F_i)
=\sup_\phi\min\lbrace b_\phi(\alpha,0,s),b_\phi(\alpha,\infty,1-s)\rbrace.
$$

The same point $\phi$ is used for both entries. Write $\tau_p$ for the first $s$ at which the profile at $p$ reaches $g_\phi$. For this fixed $\phi$ the minimum is concave in $s$ and takes its maximum precisely on $[\tau_0,1-\tau_\infty]$. It is strictly increasing on $[0,\tau_0]$ and strictly decreasing on $[1-\tau_\infty,1]$ (Corollary 18.5).

## Arbitrary coefficients

[Earlier bounds](vendor/README.md) for arbitrary combinations use the last nonzero index. The following test uses the whole list. Take a nonzero homogeneous polynomial $G(u,v)=\sum_{i=0}^a g_i u^{a-i}v^i$ with $1\le a\le D$. Require that

$$
\sum_{i=0}^a g_i c_{i+j}=0\qquad(0\le j\le D-a).
$$

Equivalently, $T$ belongs to the span of the first $m_p(G)$ Taylor coefficients of $V$ at each root $p$, taken together. Here $m_p(G)$ is the root multiplicity, including at infinity.

**Theorem 16.2** gives the variational formula

$$
\frac{1}{N}\log_2 R(T)=\mathcal E_D(c)+o(1),\qquad
\mathcal E_D(c)=\sup_\phi\min_G\max_{p:G(p)=0}
 b_\phi\bigl(\alpha,p,m_p(G)/D\bigr).
$$

Each $\phi$ can choose its own recurrence. For fixed $\phi$ and $y<g_\phi$, a single window test decides whether the minimum at $\phi$ is at most $y$ (Theorem 17.1). The test polynomial may have degree zero, in which case no nonzero list passes. The error tends to zero uniformly over nonzero lists, and the formula holds for every quantity between the asymptotic and ordinary ranks. The approximating value may vary with size. Restricting to algebraic roots changes the supremum by $o(1)$, with cost $g_\phi$ when the restricted family is empty.

Two consequences distinguish what can be fixed across sizes from what can be fixed across inputs.

- For $g=\sup_\phi g_\phi$ and $0<\epsilon<\delta\le g$, fix finitely many algebraic centres and fractions $\sigma_p\ge0$ as in Theorem 19.1. At every sufficiently large size, every form of normalized log rank at most $g-\delta$ lies in the span of the first $\lfloor D\sigma_p\rfloor$ Taylor coefficients at these centres, taken together. The total number used is at most $(1-(\delta-\epsilon)/g)D$.
- At fixed $\alpha$ and $D\ge1$, Theorem 20.1 replaces the supremum by a maximum over at most $D+1$ common spectral points. The sublevels of $\mathcal E_D$, with zero adjoined, form a flag of subspaces defined over the rationals. In a single rational basis of the coefficient space the value equals the largest weight of an occupied coordinate. These identities are exact for $\mathcal E_D$. The comparison with actual ranks retains the uniform error.

These are existence results. The proofs give no algorithm for computing the profiles or finding the spectral points.

## Dense examples

If $c\ne0$ and the indexed family $(c_i)_{i\in S}$ is linearly independent over the rationals, Corollary 20.2 gives the same rank estimate as for sparse sums, with no bound on the support. For example, one can take $c_j=z^j$ through any cutoff $J\le D$ and zero thereafter, with $z$ transcendental or of algebraic degree greater than $J$.

Theorem 21.2 treats a family of ratios of rising factorials. In particular,

$$
\frac1N\log_2 R\left(\sum_{j=0}^J \frac{F_j}{j+1}\right)
=\frac1N\log_2\max_{0\le i\le J} R(F_i)+o(1).
$$

The same holds for the Catalan coefficients $\binom{2j}{j}/(j+1)$. The errors tend to zero uniformly in $J$, even if $J/D$ has no limit.

## Reading the formal proofs

The Lean namespace is `SpechtRankExponents`. The [library entry point](SpechtRankExponents.lean) imports the following proofs.

Start with [SpechtApplications](SpechtRankExponents/SpechtApplications.lean) for theorems on the span of two-row polytabloids. The theorem `Net.Full.specht_expansion` supplies the unique coefficients of every invariant trilinear form. Theorems `Net.Full.specht_variational` and `Net.Full.specht_sparse` give the uniform estimates. [FullSpectrum](SpechtRankExponents/FullSpectrum.lean) specializes the estimates for lists and the rational flag to the entire spectrum.

| Sections | Topic | Selected Lean sources |
|---|---|---|
| 2–5 | Recurrences, Taylor spans and minimal annihilators | [SpechtJets](SpechtRankExponents/SpechtJets.lean), [MinimalBound](SpechtRankExponents/MinimalBound.lean) |
| 6–10 | Rising factorials, valuations, finite inverse theorem and mixed orders | [Truncated](SpechtRankExponents/Truncated.lean), [MixedWindow](SpechtRankExponents/MixedWindow.lean), [ResidueList](SpechtRankExponents/ResidueList.lean), [ProductLog](SpechtRankExponents/ProductLog.lean), [FiniteInverse](SpechtRankExponents/FiniteInverse.lean), [MixedPrice](SpechtRankExponents/MixedPrice.lean) |
| 11–14 | Block restrictions, profile limits, concavity and the formula at one point | [BlockTest](SpechtRankExponents/BlockTest.lean), [LimitComplete](SpechtRankExponents/LimitComplete.lean), [ProfileConcavity](SpechtRankExponents/ProfileConcavity.lean), [FixedConclusions](SpechtRankExponents/FixedConclusions.lean) |
| 15–16 | Spectral duality and pointwise topology | [Restriction semiring](SpechtRankExponents/Duality/RectSemiring.lean), [Attainment](SpechtRankExponents/Duality/Attainment.lean), [Rank](SpechtRankExponents/Duality/Rank.lean), [SpectrumTopology](SpechtRankExponents/SpectrumTopology.lean) |
| 15–16 | Finite spectral approximation and the rank formula | [Net](SpechtRankExponents/Net.lean), [Variational](SpechtRankExponents/Variational.lean) |
| 17 | Thresholds, total lengths and common tests | [QuantitativeShares](SpechtRankExponents/QuantitativeShares.lean), [ProfileConcavityShares](SpechtRankExponents/ProfileConcavityShares.lean), [QuantitativeSharesAllocation](SpechtRankExponents/QuantitativeSharesAllocation.lean) |
| 18 | Sharp support bound, sparse sums and individual exponents | [SparseFinite](SpechtRankExponents/SparseFinite.lean), [SparseFiniteSharp](SpechtRankExponents/SparseFiniteSharp.lean), [SparseCost](SpechtRankExponents/SparseCost.lean), [SparseLimit](SpechtRankExponents/SparseLimit.lean), [ProfileConcavityEndpoints](SpechtRankExponents/ProfileConcavityEndpoints.lean) |
| 19 | Algebraic centres and moving evaluations | [AlgebraicAcross](SpechtRankExponents/AlgebraicAcross.lean), [Algebraic](SpechtRankExponents/Algebraic.lean), [QuantitativeSharesAlgebraic](SpechtRankExponents/QuantitativeSharesAlgebraic.lean) |
| 20 | Common maximizers, a rational flag and independent coefficients | [FiniteCostCompression](SpechtRankExponents/FiniteCostCompression.lean), [RationalFlagCost](SpechtRankExponents/RationalFlagCost.lean), [FiniteCostFlag](SpechtRankExponents/FiniteCostFlag.lean), [IndependentRank](SpechtRankExponents/IndependentRank.lean), [IndependentApplications](SpechtRankExponents/IndependentApplications.lean) |
| 21 | Truncated lists with maximal initial exponent | [IndependentPowers](SpechtRankExponents/IndependentPowers.lean), [TruncProfile](SpechtRankExponents/TruncProfile.lean), [TruncMoving](SpechtRankExponents/TruncMoving.lean) |

[InvariantLists](SpechtRankExponents/InvariantLists.lean) combines the orbit-sum spanning argument with linear independence. The [vendored modules](vendor/README.md) include the polytabloid and orbit proofs. The corresponding mathematical statements are in [Tensor Rank along the Invariant Flag of Two-Row Specht Modules](https://hexagonmath.org/abs/2612.11439v1), Proposition 2.3 and its preliminaries. We also use the product approximation and fixed-field comparison in [Uniform Rank Bounds and Common Rank-One Bases for Permutation-Invariant Tensors](https://hexagonmath.org/abs/2612.11431v1), Theorems 3.1 and 6.3.

For any finite set $I$ and any complex array $X$ on $I\times I\times I$, `Net.Full.spectral_maximum` identifies the asymptotic rank of $X$ with the maximum of $\phi(X)$ over all direct-sum additive spectral points $\phi$. The proof uses the restriction order and takes ordinary sums by folding a direct sum. The topology of pointwise convergence makes the spectrum compact. Rational descent uses its closure under field conjugation. The full-spectrum results take none of these facts as hypotheses.

## Reproducing the checks

Use Lean 4.35.0 and the dependency versions in the Lake manifest. The inspection files print types, definitions or proof terms, and axiom dependencies.

~~~sh
lake build
lake env lean checks/Verify.lean
lake env lean checks/Private.lean
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~

OpenAI ChatGPT suggested extensions and proof arguments. OpenAI Codex assisted with proof development, Lean implementation and manuscript preparation.
