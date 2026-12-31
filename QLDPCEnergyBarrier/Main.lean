module

public import QLDPCEnergyBarrier.Spec
import QLDPCEnergyBarrier.Basic
import QLDPCEnergyBarrier.QueueDiff
import QLDPCEnergyBarrier.ClassicalCollapse
import QLDPCEnergyBarrier.HGPCollapse
import QLDPCEnergyBarrier.CycleFibre
set_option autoImplicit false

/-!
# Re-exported Target Theorems (`QLDPCEnergyBarrier`)

Exact signatures matching `Challenge.lean` and `comparator.json`.
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

/-- **Lemma 4 (Presentation Transfer):** under `H' = M * H`, barriers grow by at most `colw(M)`
    and (when `M` is invertible) drop by at most `colw(M⁻¹)`, preserving `ker` and `rowsp`. -/
theorem presentation_transfer {m m' n mZ : Type} [Fintype m] [Fintype m'] [Fintype n] [Fintype mZ]
    [DecidableEq m] [DecidableEq m'] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (M : Matrix m' m (ZMod 2)) (cM : ℕ) (hM : colWtLe M cM) :
    (∀ e, vecWt ((M * H) *ᵥ e) ≤ cM * vecWt (H *ᵥ e)) ∧
    (∀ z B, HasBarrierLe H z B → HasBarrierLe (M * H) z (cM * B)) ∧
    (∀ (HZ : Matrix mZ n (ZMod 2)) z B,
      HasClassBarrierLe H HZ z B → HasClassBarrierLe (M * H) HZ z (cM * B)) ∧
    (∀ (Minv : Matrix m m' (ZMod 2)) (cMinv : ℕ), Minv * M = 1 → M * Minv = 1 → colWtLe Minv cMinv →
      (∀ z, (M * H) *ᵥ z = 0 ↔ H *ᵥ z = 0) ∧
      (∀ w, ∃ v, (M * H)ᵀ *ᵥ w = Hᵀ *ᵥ v) ∧ (∀ v, ∃ w, Hᵀ *ᵥ v = (M * H)ᵀ *ᵥ w) ∧
      (∀ z B, HasBarrierLe (M * H) z B → HasBarrierLe H z (cMinv * B)) ∧
      (∀ z B, HasBarrierGe H z B →
        ∀ p, IsFlipPath 0 z p → ∃ y ∈ p, B ≤ cMinv * vecWt ((M * H) *ᵥ y)) ∧
      (∀ (HZ : Matrix mZ n (ZMod 2)) z B, HasClassBarrierGe H HZ z B →
        ∀ z', (∃ v, z' = z + HZᵀ *ᵥ v) →
          ∀ p, IsFlipPath 0 z' p → ∃ y ∈ p, B ≤ cMinv * vecWt ((M * H) *ᵥ y))) :=
  presentation_transfer_proof H M cM hM

/-- **Proposition 5 (Column Weight Two):** `colw(H) ≤ 2` implies `Δ(H) ≤ 2`. -/
theorem col_weight_two_barrier {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (hc : colWtLe H 2) :
    ∀ z, H *ᵥ z = 0 → HasBarrierLe H z 2 :=
  col_weight_two_barrier_proof H hc

/-- **Theorem 8 & Lemma 10 (Queue Differentiators and Prefix Cuts).** -/
theorem queue_differentiator {q w c p : ℕ} {mr : Fin q → ℕ} {V : Type} [Fintype V]
    (H : Matrix (Σ r : Fin q, Fin (mr r)) V (ZMod 2)) (hw : rowWtLe H w) (hc : colWtLe H c) :
    queueDiffMat mr * queueAccumMat mr = 1 ∧ queueAccumMat mr * queueDiffMat mr = 1 ∧
    rowWtLe (queueDiffMat mr) 2 ∧ colWtLe (queueDiffMat mr) 2 ∧
    rowWtLe (queueDiffMat mr * H) (2 * w) ∧ colWtLe (queueDiffMat mr * H) (2 * c) ∧
    (∀ s, (∀ r, IsUnionIntervals p (fun i => s ⟨r, i⟩)) →
      vecWt (queueDiffMat mr *ᵥ s) ≤ 2 * p * q) ∧
    (∀ {n : ℕ} (G : BipartiteGraph n) (QL : QueueLayout G q mr) (t : ℕ) (r : Fin q),
      IsInterval (fun i => (QL.ordInc *ᵥ prefixVec t) ⟨r, i⟩)) :=
  queue_differentiator_proof H hw hc

/-- **Lemma 12 (Two-Sided Expansion Implies Local Testability and Connectedness).** -/
theorem two_sided_expander_properties {n : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (G : BipartiteGraph n) (hexp : G.IsTwoSidedExpander ε) :
    (∀ e : Fin (2 * n) → ZMod 2,
      (ε / 4) * (min (vecWt e) (2 * n - vecWt e) : ℝ) ≤ (vecWt (G.incMat *ᵥ e) : ℝ)) ∧
    (∀ v : Fin (2 * n) → ZMod 2, G.incMat *ᵥ v = 0 ↔ v = 0 ∨ v = fun _ => 1) :=
  two_sided_expander_properties_proof hn G hexp

/-- **Lemmas 11 & Theorem 13 (Classical Collapse):** barrier collapses from `≥ ε⌊n/2⌋` to `≤ 2q`
    and soundness on `1_{V_n}` drops to `≤ 4q / (2n)` (`≤ 4`, `≤ 8/N` at `q = 2`). -/
theorem classical_collapse {n q dmax : ℕ} {mr : Fin q → ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (G : BipartiteGraph n) (QL : QueueLayout G q mr)
    (hdeg : G.maxDegLe dmax) (hexp : G.IsOneSidedExpander ε)
    (hconn : ∀ v, QL.ordInc *ᵥ v = 0 ↔ v = 0 ∨ v = fun _ => 1) :
    let H := QL.ordInc; let M := queueDiffMat mr; let H' := M * H
    (∀ z, H *ᵥ z = 0 → z ≠ 0 → HasBarrierGeR H z (ε * ((n / 2 : ℕ) : ℝ))) ∧
    M * queueAccumMat mr = 1 ∧ queueAccumMat mr * M = 1 ∧
    rowWtLe M 2 ∧ colWtLe M 2 ∧ rowWtLe H' 4 ∧ colWtLe H' (2 * dmax) ∧
    (∀ z, H' *ᵥ z = 0 ↔ H *ᵥ z = 0) ∧ (∀ z, H' *ᵥ z = 0 → HasBarrierLe H' z (2 * q)) ∧
    (∀ cMinv, colWtLe (queueAccumMat mr) cMinv →
      ε * ((n / 2 : ℕ) : ℝ) ≤ (cMinv : ℝ) * ((2 * q : ℕ) : ℝ)) ∧
    (min (vecWt (prefixVec (m := 2 * n) n))
      (vecWt ((fun _ : Fin (2 * n) => (1 : ZMod 2)) + prefixVec (m := 2 * n) n)) = n ∧
      vecWt (H' *ᵥ prefixVec n) ≤ 2 * q ∧
      (vecWt (H' *ᵥ prefixVec n) : ℝ) / (n : ℝ) ≤ (4 * (q : ℝ)) / ((2 * n : ℕ) : ℝ)) :=
  classical_collapse_proof hn G QL hdeg hexp hconn

/-- **Lemma 16 & Theorem 17 (Quantum Hypergraph Product Collapse):** `Δ_Z^min(HX) ≥ ε⌊n/2⌋`
    while `(M ⊗ M) * HX` stays `(16, 4 dmax)`-LDPC with `Δ_Z ≤ 4q` (`≤ 8` at `q = 2`). -/
theorem hgp_collapse {n q dmax : ℕ} {mr : Fin q → ℕ} {ε : ℝ}
    (hn : 2 ≤ n) (G : BipartiteGraph n) (QL : QueueLayout G q mr)
    (hdeg : G.maxDegLe dmax) (hexp : G.IsOneSidedExpander ε)
    (hconn : ∀ v, QL.ordInc *ᵥ v = 0 ↔ v = 0 ∨ v = fun _ => 1) :
    let A := QL.ordInc; let HX := hgpHX A; let HZ := hgpHZ A
    let M := queueDiffMat mr; let M2 := kronMat M M
    let Minv2 := kronMat (queueAccumMat mr) (queueAccumMat mr)
    let H'X := M2 * HX
    HX * HZᵀ = 0 ∧ 2 * n ≤ Fintype.card G.E ∧ Fintype.card G.E ≤ dmax * n ∧
    (∃ z, HX *ᵥ z = 0 ∧ ∀ s, HZᵀ *ᵥ s ≠ z) ∧
    (∀ z, HX *ᵥ z = 0 → (∀ s, HZᵀ *ᵥ s ≠ z) →
      HasClassBarrierGeR HX HZ z (ε * ((n / 2 : ℕ) : ℝ))) ∧
    M2 * Minv2 = 1 ∧ Minv2 * M2 = 1 ∧ H'X * HZᵀ = 0 ∧
    (∀ z, H'X *ᵥ z = 0 ↔ HX *ᵥ z = 0) ∧
    rowWtLe H'X 16 ∧ colWtLe H'X (4 * dmax) ∧
    (∀ z, H'X *ᵥ z = 0 → HasClassBarrierLe H'X HZ z (4 * q)) :=
  hgp_collapse_proof hn G QL hdeg hexp hconn

/-- **Theorem 22 (Cycle-Fibre Bundle Barriers):** `Δ_B ≤ Δ_Z ≤ max(2, Δ_B + c_B)` and
    `Δ_{Bᵀ} ≤ Δ_X ≤ max(2, Δ_{Bᵀ} + r_B)`, with barrier `≤ 2` when the base kernel vanishes. -/
theorem cycle_fibre_barrier (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L) :
    let HB := T.checkMat; let HX := bundleHX T L twist; let HZ := bundleHZ T L twist
    HX * HZᵀ = 0 ∧
    (∀ ΔB, (∃ u, HB *ᵥ u = 0 ∧ HasBarrierGe HB u ΔB) →
      ∃ z, HX *ᵥ z = 0 ∧ HasClassBarrierGe HX HZ z ΔB) ∧
    (∀ ΔB, (∀ u, HB *ᵥ u = 0 → HasBarrierLe HB u ΔB) →
      ∀ z, HX *ᵥ z = 0 → HasClassBarrierLe HX HZ z (max 2 (ΔB + T.cB))) ∧
    (∀ ΔBT, (∃ w, HBᵀ *ᵥ w = 0 ∧ HasBarrierGe HBᵀ w ΔBT) →
      ∃ x, HZ *ᵥ x = 0 ∧ HasClassBarrierGe HZ HX x ΔBT) ∧
    (∀ ΔBT, (∀ w, HBᵀ *ᵥ w = 0 → HasBarrierLe HBᵀ w ΔBT) →
      ∀ x, HZ *ᵥ x = 0 → HasClassBarrierLe HZ HX x (max 2 (ΔBT + T.rB))) ∧
    ((∀ u, HB *ᵥ u = 0 → u = 0) → ∀ z, HX *ᵥ z = 0 → HasClassBarrierLe HX HZ z 2) ∧
    ((∀ w, HBᵀ *ᵥ w = 0 → w = 0) → ∀ x, HZ *ᵥ x = 0 → HasClassBarrierLe HZ HX x 2) :=
  cycle_fibre_barrier_proof T L hL twist

/-- **Lemma 23 & Corollary 24 (Consequences for Cycle-Fibre Bundles).** -/
theorem cycle_fibre_corollaries (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L) :
    let HB := T.checkMat; let HX := bundleHX T L twist; let HZ := bundleHZ T L twist
    let K := cssNumLogicals HX HZ
    (∀ z, HX *ᵥ z = 0 → HasClassBarrierLe HX HZ z (max 2 (Fintype.card T.B0 + T.cB))) ∧
    (∀ x, HZ *ᵥ x = 0 → HasClassBarrierLe HZ HX x (max 2 (Fintype.card T.B1 + T.rB))) ∧
    (∀ (α β : ℝ), 0 < α → 1 ≤ β * (Fintype.card T.B1 : ℝ) →
      (∀ v, (vecWt v : ℝ) ≤ β * (Fintype.card T.B1 : ℝ) →
        α * (vecWt v : ℝ) ≤ (vecWt (HB *ᵥ v) : ℝ)) →
      ∀ u, HB *ᵥ u = 0 → u ≠ 0 →
        HasBarrierGeR HB u (α * ((Nat.floor (β * (Fintype.card T.B1 : ℝ)) : ℕ) : ℝ))) ∧
    (0 < K → K ≤ Fintype.card T.B1 + Fintype.card T.B0 ∧
      (∃ dX dZ, IsExactLogicalDist HZ HX dX ∧ IsExactLogicalDist HX HZ dZ ∧
        K * min dX dZ ≤ (Fintype.card T.B1 + Fintype.card T.B0) * L) ∧
      ((∃ x, HZ *ᵥ x = 0 ∧ (∀ w, HXᵀ *ᵥ w ≠ x) ∧ HasClassBarrierLe HZ HX x 2) ∨
       (∃ z, HX *ᵥ z = 0 ∧ (∀ v, HZᵀ *ᵥ v ≠ z) ∧ HasClassBarrierLe HX HZ z 2))) :=
  cycle_fibre_corollaries_proof T L hL twist

end QLDPCEnergyBarrier
end
