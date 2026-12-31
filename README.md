# Energy Barriers Depend on the Presentation: Queue-Layout Differentiators and Cycle-Fibre Bundles

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue.svg)](lean-toolchain)
[![License](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)
[![CI](https://github.com/sjbevins/qldpc-energy-barrier-presentation-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/sjbevins/qldpc-energy-barrier-presentation-lean4/actions/workflows/lean_ci.yml)

This repository contains the unconditional Lean 4 formalization (`QLDPCEnergyBarrier`) and accompanying REVTeX 4.2 manuscript ([`manuscript/main.pdf`](manuscript/main.pdf), source [`manuscript/main.tex`](manuscript/main.tex)) proving that energy barriers of classical and quantum CSS LDPC codes depend strongly on the chosen generating set of checks, even under square, invertible, row- and column-sparse generator transformations. The bundled manuscript is being prepared for arXiv submission, and feedback on the Lean proof or preprint is welcome via [GitHub Issues](https://github.com/sjbevins/qldpc-energy-barrier-presentation-lean4/issues).

For a line-by-line guide to [`Challenge.lean`](Challenge.lean), [`QLDPCEnergyBarrier/Spec.lean`](QLDPCEnergyBarrier/Spec.lean), the 1-to-1 prose-to-Lean proof correspondence, and bookkeeping bridges, see [`docs/formalization.md`](docs/formalization.md).

## Main Formalized Results

All eight exported target theorems in [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) are proved unconditionally (zero `sorry`, zero custom axioms, zero external Lean hypotheses):

1. **Presentation Transfer (`QLDPCEnergyBarrier.presentation_transfer`, Lemma 4):** Under $H' = M H$, both classical and CSS class barriers increase by at most $\mathrm{colw}(M)$; when $M$ is invertible, $\ker H' = \ker H$, $\mathrm{rowsp}\thinspace H' = \mathrm{rowsp}\thinspace H$, and lower bounds transfer with loss at most $\mathrm{colw}(M^{-1})$.
2. **Column Weight Two (`QLDPCEnergyBarrier.col_weight_two_barrier`, Proposition 5):** Every check matrix with $\mathrm{colw}(H) \le 2$ satisfies $`\Delta^{\max}(H) \le 2`$.
3. **Queue Differentiators and Prefix Cuts (`QLDPCEnergyBarrier.queue_differentiator`, Theorem 8 and Lemma 10):** For $q$ linearly ordered check classes, the unit lower-bidiagonal matrix $`M = \bigoplus_r D_r`$ is invertible (with lower-triangular accumulator inverse $M^{-1}$), obeys $\mathrm{roww}(M), \mathrm{colw}(M) \le 2$, maps $(w, c)$-LDPC matrices to $(2w, 2c)$-LDPC matrices, compresses sums of at most $p$ half-open intervals per class to syndrome weight $\le 2pq$, and every prefix cut of a $q$-queue layout meets each queue in a single interval.
4. **Two-Sided Expander Properties (`QLDPCEnergyBarrier.two_sided_expander_properties`, Lemma 12):** Any two-sided bipartite $\varepsilon$-expander on $2n$ vertices ($n \ge 2$) is locally testable with $\lvert H_G e \rvert \ge (\varepsilon / 4) \min(\lvert e \rvert, 2n - \lvert e \rvert)$ and satisfies $`\ker H_G = \lbrace 0, \mathbf{1}_V \rbrace`$.
5. **Classical Collapse (`QLDPCEnergyBarrier.classical_collapse`, Lemma 11 and Theorem 13):** For any connected $q$-queue one-sided bipartite $\varepsilon$-expander ($N = 2n$, max degree $d_{\max}$), $`\Delta^{\max}(H_G) \ge \varepsilon \lfloor n/2 \rfloor`$, whereas $M H_G$ stays $(4, 2 d_{\max})$-LDPC with $`\Delta^{\max}(M H_G) \le 2q`$, forces $\varepsilon \lfloor n/2 \rfloor \le 2q \cdot \mathrm{colw}(M^{-1})$, and has soundness $\le 4q / N$ on the prefix indicator $`\mathbf{1}_{V_n}`$ (giving $`\Delta^{\max} \le 4`$ and soundness $\le 8 / N$ at $q = 2$).
6. **Quantum Hypergraph Product Collapse (`QLDPCEnergyBarrier.hgp_collapse`, Lemma 16 and Theorem 17):** In the self-hypergraph product of such a code ($`N = 2\lvert V \rvert \lvert E \rvert = \Theta(n^2)`$), there exists a nontrivial $`Z`$-logical, every nontrivial $`Z`$-class has barrier $\ge \varepsilon \lfloor n/2 \rfloor = \Omega(N^{1/2})$ in the canonical presentation $H_X$, and $(M \otimes M) H_X$ remains $(16, 4 d_{\max})$-LDPC while collapsing $`\Delta_Z^{\max}`$ to $\le 4q$ ($\le 8$ at $q = 2$, $(16, 12)$-LDPC for $d_{\max} = 3$). Because $\mathrm{colw}(A^{\mathsf{T}}) = 2$, canonical $`\Delta_X^{\min}(H_Z) \le 2`$ already holds (Proposition 5), so this collapse is one-sided ($`Z`$-sector).
7. **Cycle-Fibre Bundle Barriers (`QLDPCEnergyBarrier.cycle_fibre_barrier`, Theorem 22):** For any cycle-fibre bundle ($L \ge 3$) over a base Tanner (multi)graph with degrees $`(c_B, r_B)`$ and arbitrary compatible fibre automorphisms, $`\Delta_B^{\max} \le \Delta_Z^{\max} \le \max(2, \Delta_B^{\max} + c_B)`$ and $`\Delta_{B^{\mathsf{T}}}^{\max} \le \Delta_X^{\max} \le \max(2, \Delta_{B^{\mathsf{T}}}^{\max} + r_B)`$, with barrier $\le 2$ whenever the corresponding base kernel vanishes.
8. **Cycle-Fibre Corollaries (`QLDPCEnergyBarrier.cycle_fibre_corollaries`, Lemma 23 and Corollary 24):** Trivial bounds $`\max(2, m_B + c_B)`$ and $`\max(2, n_B + r_B)`$, expanding-base barrier $\alpha \lfloor \beta n_B \rfloor$, logical bound $`K \le n_B + m_B`$, exact-distance ceiling $`K \min(d_X, d_Z) \le (n_B + m_B)L = N`$, and self-correction no-go $`\min(\Delta_X^{\min}, \Delta_Z^{\min}) \le 2`$ whenever $K \ge 1$.

## Scope and External Context

No custom axioms or external graph-existence hypotheses are declared in Lean. The following published theorems are cited solely in prose (`manuscript/main.tex`) to instantiate the abstract Lean theorems:

- **Dujmović, Sidiropoulos, and Wood (CJTCS 2016, [arXiv:1501.05020](https://arxiv.org/abs/1501.05020)):** Supplies the explicit infinite family of 2-queue, max-degree-3, two-sided bipartite expanders (Corollary 14 and the $q = 2$, $d_{\max} = 3$ specialization of Theorem 17).
- **Hastings, Haah, and O'Donnell (STOC 2021, [arXiv:2009.03921](https://arxiv.org/abs/2009.03921)):** Pre-balanced fibre-bundle codes have full-row-rank base with high probability, yielding $`\Delta_X^{\max} \le 2`$ via Corollary 24(a).
- **Panteleev and Kalachev (IEEE Trans. Inf. Theory 2022, [arXiv:2012.04068](https://arxiv.org/abs/2012.04068)):** Lifted products $\mathrm{LP}(A, 1+x)$ have $O(\log N)$ base size and $O(1)$ base degrees, yielding $O(\log N)$ hardest-logical barriers via Corollary 24(b).

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | Standalone specification (`293` lines, `19,310` bytes, Mathlib-only) and 8 target theorem statements |
| [`Solution.lean`](Solution.lean) | Root re-export of all 8 proved theorems matching `Challenge.lean` |
| [`QLDPCEnergyBarrier/`](QLDPCEnergyBarrier/) | Spec mirror ([`Spec.lean`](QLDPCEnergyBarrier/Spec.lean)) and modular proof files (`Basic`, `ChainMap`, `QueueDiff`, `ClassicalCollapse`, `HGPCollapse`, `CycleFibre`, `Main`) |
| [`docs/formalization.md`](docs/formalization.md) | Prose-to-Lean alignment table, simplified proof routes, and bookkeeping bridges |
| [`manuscript/`](manuscript/) | REVTeX 4.2 source ([`main.tex`](manuscript/main.tex)), bibliography ([`references.bib`](manuscript/references.bib), [`main.bbl`](manuscript/main.bbl)), and compiled [`main.pdf`](manuscript/main.pdf) |
| [`scripts/`](scripts/) | Verification scripts (`check_lean_sources.py`, `verify_all.sh`, `verify_comparator.sh`) |
| [`comparator.json`](comparator.json) | Theorem-list and permitted-axiom manifest for kernel comparison |
| [`formalization.yaml`](formalization.yaml) | Structured formalization metadata and theorem alignment |
| [`CITATION.cff`](CITATION.cff) | Citation metadata (software and accompanying preprint) |
| [`LICENSE`](LICENSE) | Apache-2.0 license |

## Reproducing the Verification

```bash
git clone https://github.com/sjbevins/qldpc-energy-barrier-presentation-lean4.git
cd qldpc-energy-barrier-presentation-lean4
./scripts/verify_all.sh
```

Manual checks:

```bash
python3 scripts/check_lean_sources.py
lake exe cache get
lake build
./scripts/verify_comparator.sh   # Linux with bwrap (Lean kernel + con-ron + nanoda)
```

| Summary | Value |
| :--- | :--- |
| **Toolchain** | Lean `v4.36.0` · Mathlib4 `fc4f59e5` (`autoImplicit = false`, Lean 4 `module` system) |
| **Specification** | [`Challenge.lean`](Challenge.lean) (`293` lines, `19,310` bytes, Mathlib-only) · [`QLDPCEnergyBarrier/Spec.lean`](QLDPCEnergyBarrier/Spec.lean) (`184` lines, `11,459` bytes) |
| **Axioms** | `[propext, Classical.choice, Quot.sound]` (zero custom axioms, zero `sorry` in proof files) |
| **Metadata** | [`formalization.yaml`](formalization.yaml) · [`comparator.json`](comparator.json) · [`CITATION.cff`](CITATION.cff) |

## Authors

- **Samuel Bevins** — Department of Physics, William & Mary
- **Yunus Bidav** — Independent Researcher

## Acknowledgments

We thank the Mathlib4 community and the Lean FRO for open-source verification infrastructure. We acknowledge **Gemini 4 Neon** / Antigravity multi-agent tooling for assistance with proof simplification, Lean 4 formalization, and alignment checks.
