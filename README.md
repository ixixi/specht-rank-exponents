# A Variational Formula for Rank Exponents of Two-Row Specht Invariants

[Preprint](paper/main.pdf) · [Source](paper/main.tex) · [Lean declarations](checks/Verify.lean)

How much can cancellation lower the tensor rank of a linear combination of invariant forms?

Consider the complex two-row Specht module $[N-t,t]$ with $N\ge 3t$. Its invariant trilinear forms have an intersection basis $F_0,\ldots,F_D$, where $D=\lfloor t/2\rfloor$. Write $R$ for tensor rank. Let $N$ grow with $t/N\to\alpha\in(0,1/3]$.

[Earlier bounds](vendor/README.md) for arbitrary combinations use the last nonzero index of the coefficient list. Here the full list enters the formula. This gives an approximation to normalized log rank with a uniform error tending to zero.

**A concrete example.** For every cutoff $0\le J\le D$, the reciprocal sum has the largest rank exponent available in its initial span.

$$
\frac1N\log_2 R\left(\sum_{j=0}^J \frac{F_j}{j+1}\right)
=\frac1N\log_2\max_{0\le i\le J}R(F_i)+o(1).
$$

The error tends to zero uniformly in $J$, even when $J/D$ has no limit. The same result holds for Catalan coefficients $\binom{2j}{j}/(j+1)$ and a family of ratios of rising factorials.

## How coefficients enter the answer

For a nonzero $T=\sum_{j=0}^D c_j F_j$, look for a finite recurrence

$$
\sum_{i=0}^a g_i c_{i+j}=0 \qquad (0\le j\le D-a).
$$

Use a nonzero homogeneous polynomial $G(u,v)=\sum_{i=0}^a g_i u^{a-i}v^i$ of degree $1\le a\le D$. Each projective root $p$ specifies a Taylor expansion of the curve $\sum_{j=0}^D u^{D-j}v^j F_j$. Its multiplicity $m_p(G)$ specifies how many initial terms to keep. The recurrence says exactly that their span contains $T$.

A normalized spectral point $\phi$ assigns a nonnegative number to each tensor. The maximum over $\phi$ is the asymptotic rank. For a fixed $\phi$, the profile $b_\phi(\alpha,p,s)$ measures the limiting normalized log of the largest spectral value among the Taylor coefficients through order $\lfloor sD\rfloor$ at $p$. We prove its existence for every $s\in[0,1]$, including the boundary density $\alpha=1/3$.

**The variational formula** in Theorem 16.2 is

$$
\frac1N\log_2 R(T)
=\sup_\phi \min_G \max_{p:G(p)=0} b_\phi\bigl(\alpha,p,m_p(G)/D\bigr)+o(1).
$$

Each $\phi$ may choose its own recurrence. The error is uniform over all nonzero coefficient lists. The same expression applies to border rank and asymptotic rank.

Restricting $G$ to polynomials with algebraic roots changes the supremum over $\phi$ by $o(1)$. If the restricted family is empty, use $b_\phi(\alpha,p,1)$ for its cost. The comparison is made after taking the supremum. It gives no pointwise equality of the two costs.

**A common constraint on cancellation.** Let $g=\sup_\phi b_\phi(\alpha,p,1)$, independent of $p$. For each $\delta>0$ we can fix finitely many algebraic centres $p$ and fractions $\sigma_p\ge 0$ with $\sum_p\sigma_p<1$. At each sufficiently large size, take the first $\lfloor D\sigma_p\rfloor$ Taylor coefficients at each such centre. Their span contains every form with normalized log rank at most $g-\delta$. The proof gives no algorithm for finding these centres.

## Reading the formal proofs

The Lean namespace is `SpechtRankExponents`. These entry points follow the argument in the paper.

| Sections | Main result | Lean sources |
|---|---|---|
| 2–5 | Recurrences, Taylor spans and the bound on minimal annihilators | [SpechtJets](SpechtRankExponents/SpechtJets.lean), [MinimalBound](SpechtRankExponents/MinimalBound.lean) |
| 6–10 | Rising factorials, valuation estimates and the finite inverse theorem | [Truncated](SpechtRankExponents/Truncated.lean), [Window](SpechtRankExponents/Window.lean), [ResidueList](SpechtRankExponents/ResidueList.lean), [ProductLog](SpechtRankExponents/ProductLog.lean), [FiniteInverse](SpechtRankExponents/FiniteInverse.lean) |
| 11–14 | Block restrictions, profiles and the estimate for a fixed spectral point | [BlockTest](SpechtRankExponents/BlockTest.lean), [LimitComplete](SpechtRankExponents/LimitComplete.lean), [FixedConclusions](SpechtRankExponents/FixedConclusions.lean) |
| 15–16 | A finite spectral approximation and the rank formula | [Net](SpechtRankExponents/Net.lean), [Variational](SpechtRankExponents/Variational.lean) |
| 17–18 | Common recurrences, algebraic centres and moving evaluations | [FixedConclusions](SpechtRankExponents/FixedConclusions.lean), [AlgebraicAcross](SpechtRankExponents/AlgebraicAcross.lean), [Algebraic](SpechtRankExponents/Algebraic.lean) |
| 19 | Truncations with maximal initial exponent | [TruncProfile](SpechtRankExponents/TruncProfile.lean), [TruncMoving](SpechtRankExponents/TruncMoving.lean) |

The library works with explicit coefficient expansions in the harmonic model. The paper quotes the Specht identification and completeness of the invariant basis from [earlier work](vendor/README.md). The Taylor-span test uses the proof of linear independence imported from that work. The formal rank statements use standard inputs from Strassen's spectral theorem, namely a compact parameter space of spectral points, continuity of each fixed evaluation and attainment of asymptotic rank on every nonzero finite three-leg array. The proofs derive the reverse bound for all points and the uniform estimates needed here.

## Reproducing the checks

Use the Lean 4.35.0 toolchain and the dependency versions in the Lake manifest. Both inspection files print types, proof terms or definitions, and axiom dependencies.

~~~sh
lake build
lake env lean checks/Verify.lean
lake env lean checks/Private.lean
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~

OpenAI Codex assisted with the proofs, Lean implementation and manuscript.
