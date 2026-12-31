# Formalization Notes and Prose-to-Lean Correspondence

This document accompanies the unconditional Lean 4 formalization (`QLDPCEnergyBarrier/`) and REVTeX 4.2 manuscript ([`manuscript/main.tex`](../manuscript/main.tex), [`manuscript/main.pdf`](../manuscript/main.pdf)).

---

## Verification Scope

Every theorem across the four abstract pillars is proved unconditionally in Lean `v4.36.0` with Mathlib4 (`fc4f59e5`, `module` system, `autoImplicit = false`), with zero `sorry`, zero `admit`, zero custom axioms, zero `opaque`, zero `implemented_by`, and zero `unsafe`:

| Manuscript Result | Exported Lean Theorem | Proof Module(s) |
| :--- | :--- | :--- |
| **Lemma 3** (Concatenation) | `QLDPCEnergyBarrier.barrier_concat` | `QLDPCEnergyBarrier.Basic` |
| **Lemma 4** (Presentation transfer) | `QLDPCEnergyBarrier.presentation_transfer` | `Basic`, `Main` |
| **Proposition 5** (Column weight two) | `QLDPCEnergyBarrier.col_weight_two_barrier` | `Basic`, `Main` |
| **Lemma 7** (Chain-map lower bound) | `QLDPCEnergyBarrier.chain_map_lower_bound_R` | `QLDPCEnergyBarrier.ChainMap` |
| **Theorem 8 & Lemma 10** (Queue differentiators, prefix cuts) | `QLDPCEnergyBarrier.queue_differentiator` | `QueueDiff`, `Main` |
| **Lemma 12** (Two-sided local testability & connectedness) | `QLDPCEnergyBarrier.two_sided_expander_properties` | `ClassicalCollapse`, `Main` |
| **Lemma 11 & Theorem 13** (Balanced cuts, classical collapse) | `QLDPCEnergyBarrier.classical_collapse` | `ClassicalCollapse`, `Main` |
| **Lemma 16 & Theorem 17** (Canonical spanning, HGP collapse) | `QLDPCEnergyBarrier.hgp_collapse` | `HGPCollapse`, `Main` |
| **Lemmas 19–21 & Theorem 22** (Cycle-fibre bundle barriers) | `QLDPCEnergyBarrier.cycle_fibre_barrier` | `CycleFibre`, `Main` |
| **Lemma 23 & Corollary 24** (Expanding base, $`K \min(d_X, d_Z) \le N`$, barrier $\le 2$) | `QLDPCEnergyBarrier.cycle_fibre_corollaries` | `CycleFibre`, `Main` |

External theorems cited exclusively in prose (not assumed as Lean axioms):

- **Dujmović, Sidiropoulos, and Wood (2016, [arXiv:1501.05020](https://arxiv.org/abs/1501.05020)):** Explicit infinite family of 2-queue max-degree-3 two-sided bipartite expanders (instantiating Corollary 14 and the $q = 2$ case of Theorem 17).
- **Hastings, Haah, and O'Donnell (2021, [arXiv:2009.03921](https://arxiv.org/abs/2009.03921)):** High-probability full row rank of random base check matrices (instantiating Corollary 24(a)).
- **Panteleev and Kalachev (2022, [arXiv:2012.04068](https://arxiv.org/abs/2012.04068)):** Protograph size $O(\log N)$ and bounded degrees of $\mathrm{LP}(A, 1+x)$ (instantiating Corollary 24(b)).

---

## Reading `Challenge.lean` and `Spec.lean`

- **`Challenge.lean`:** `293` physical lines (`19,310` bytes, LF), Mathlib-only `public import`s (`ZMod.Basic`, `LinearAlgebra.Matrix.ToLin`, `LinearAlgebra.Dimension.Finrank`, `Algebra.Order.Archimedean.Real.Basic`), containing exact definitions and the 8 unproved target theorem statements ending in `:= by sorry`.
- **`QLDPCEnergyBarrier/Spec.lean`:** `184` physical lines (`11,459` bytes, LF), mirroring every definition of `Challenge.lean` verbatim with zero `sorry`.
- **SHA-256 (LF):**
  - `Challenge.lean`: `c820dadc1b983e9c4376afb718f73697671592e5188c88bdac1838aafd09f509`
  - `QLDPCEnergyBarrier/Spec.lean`: `96ba256d986aff9160ec5f1a5d0cf6a671f58aab3fdb4e937db4c455d3680513`

---

## Simplified Proof Routes and Bookkeeping Bridges

Following the strict prose-to-Lean alignment standard of Bastounis, Circelli, and Hansen ([arXiv:2610.08144](https://arxiv.org/abs/2610.08144)), three proofs were simplified before formalizing both Lean and `manuscript/main.tex`:

1. **Proposition 5 (`col_weight_two_barrier`):** Replaces Veblen's Eulerian trail decomposition with direct strong induction on $\lvert z \rvert$, greedily flipping unflipped columns of $\mathrm{supp}\thinspace z$ incident to any violated row until closing a nonzero kernel vector $c \subseteq z$ of peak syndrome $\le 2$, then applying Lemma 3.
2. **Lemma 16 (`hgp_kunneth_span`):** Replaces homological Künneth machinery with an elementary orthogonal-complement proof using `Submodule.exists_isCompl` and functional extension from $\ker A^{\mathsf{T}}$ to $\mathbb{F}_2^E$.
3. **Theorem 22 $`X`$-sector (`TannerBase.dual`, `CycleAut.dual`):** Reduces the entire $`X`$-sector (and $`X`$-loop sweep in Corollary 24(e)) to the $`Z`$-sector proof on the dual bundle over $H_B^{\mathsf{T}}$ with negated cycle coordinates $f \mapsto -f$, $g \mapsto -g$.

Minor bookkeeping bridges (mirrored in Appendix A of `manuscript/main.tex`):

- **Existential/universal barrier predicates:** `HasBarrierLe`, `HasBarrierGe`, and `HasBarrierGeR` avoid `sInf`/`sSup` empty-set defaults (`0`). `exists_flipPath` ensures non-vacuity of universal lower bounds. Real thresholds handle $\varepsilon \lfloor n/2 \rfloor$ and $\alpha \lfloor \beta n_B \rfloor$ via `Nat.div` / `Nat.floor` cast to $\mathbb{R}$.
- **Division-free inverse column-weight bound:** Theorem 13(c) is stated multiplicatively as $\varepsilon \lfloor n/2 \rfloor \le c_{\mathrm{inv}} \cdot 2q$.
- **Direct index types and Kronecker product:** Queue classes use sigma types $`\Sigma_{r : \mathrm{Fin}\thinspace q} \mathrm{Fin}(m_r)`$ to avoid `Fin`-flattening casts; cycles use `ZMod L`; `kronMat` defines the binary Kronecker product directly in two lines.
- **Half-open intervals and path deduplication:** `IsInterval` uses half-open intervals $[a, b)$ so the empty set is represented by $[0, 0)$. `dedupAdj` removes consecutive equal vertices after applying $\pi_1$ in Lemma 7.
- **Generalized cycle automorphisms:** `CycleAut L` quantifies over arbitrary compatible pairs of permutations of `ZMod L` commuting with `cycBdry L`, strictly generalizing dihedral rotations and reflections.
- **Non-vacuity witnesses:** `hgp_collapse` proves existence of a nontrivial $`Z`$-logical; `cycle_fibre_corollaries` proves existence of exact attained distances $`d_X, d_Z`$ via CSS rank symmetry (`css_rank_symmetry`) and `Nat.find` (`exists_exact_logical_dist`) whenever $K > 0$.
- **Hardest-logical vs. minimum-logical barrier notation:** Prose writes $`\Delta^{\max}, \Delta_Z^{\max}, \Delta_X^{\max}, \Delta_B^{\max}, \Delta_{B^{\mathsf{T}}}^{\max}`$ to distinguish hardest-logical barriers from standard minimum-logical barriers $`\Delta_Z^{\min}, \Delta_X^{\min}`$ (while internal Lean variable names `ΔB`, `ΔBT` remain un-superscripted).
- **One-sided HGP caveat:** In `hgp_collapse`, since $`\mathrm{colw}(A^{\mathsf{T}}) = 2`$, canonical $`\Delta_X^{\min}(H_Z) \le 2`$ already holds by Proposition 5; Theorem 17 establishes presentation-dependent collapse of a one-sided ($`Z`$-sector) macroscopic barrier.
- **Min-real coercion in Lemma 12:** `(min (vecWt e) (2 * n - vecWt e) : ℝ)` parses as `min (↑(vecWt e)) (2 * ↑n - ↑(vecWt e))`, which agrees identically with `↑(min (vecWt e) (2 * n - vecWt e))` since `vecWt e ≤ 2 * n`.
