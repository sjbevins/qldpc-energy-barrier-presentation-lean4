module

public import QLDPCEnergyBarrier.ChainMap
public import QLDPCEnergyBarrier.ClassicalCollapse
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
set_option autoImplicit false

/-!
# Quantum Hypergraph Product Collapse (Lemma 16 and Theorem 17)
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

/-! ## Finite-Dimensional Orthogonal Complement over `ZMod 2` -/
lemma dotProduct_mulVec_eq_dotProduct_transpose {E V : Type} [Fintype E] [Fintype V]
    (A : Matrix E V (ZMod 2)) (s : V → ZMod 2) (y : E → ZMod 2) :
    dotProduct (A *ᵥ s) y = dotProduct s (Aᵀ *ᵥ y) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring

lemma mem_range_mulVec_iff_orth {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (A : Matrix E V (ZMod 2)) (f : E → ZMod 2) :
    (∃ s : V → ZMod 2, A *ᵥ s = f) ↔ ∀ y : E → ZMod 2, Aᵀ *ᵥ y = 0 → dotProduct f y = 0 := by
  constructor
  · rintro ⟨s, rfl⟩ y hy
    rw [dotProduct_mulVec_eq_dotProduct_transpose, hy, dotProduct_zero]
  · intro horth
    let W : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.range A.mulVecLin
    obtain ⟨W', hcompl⟩ := W.exists_isCompl
    let proj := Submodule.projectionOnto W' W hcompl.symm
    by_contra hnot
    have hproj_ne : proj f ≠ 0 := by
      intro h0
      have hsup : f ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨w, hw, w', hw', hww⟩ := Submodule.mem_sup.mp hsup
      have hpw' : proj w' = ⟨w', hw'⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨w', hw'⟩
      have hpw : proj w = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
      have hw'0 : w' = 0 := by
        have := congrArg (proj) hww
        rw [map_add, hpw, zero_add, hpw', h0] at this
        exact congrArg Subtype.val this
      subst hw'0; rw [add_zero] at hww; subst hww
      exact hnot (LinearMap.mem_range.mp hw)
    obtain ⟨e0, he0⟩ : ∃ e0 : E, (proj f).val e0 ≠ 0 := by
      by_contra h; push Not at h
      exact hproj_ne (Subtype.ext (funext h))
    let φ : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj e0).comp (W'.subtype.comp proj)
    let y : E → ZMod 2 := fun e => φ (Pi.single e 1)
    have hφ_eq : ∀ x : E → ZMod 2, φ x = dotProduct x y := fun x => by
      have hx : x = ∑ e : E, x e • Pi.single e (1 : ZMod 2) := by
        ext e; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, dotProduct, y, smul_eq_mul]
    have hy_ker : Aᵀ *ᵥ y = 0 := by
      ext v
      have hmemW : A *ᵥ Pi.single v 1 ∈ W := ⟨Pi.single v 1, rfl⟩
      have hpw : proj (A *ᵥ Pi.single v 1) = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨_, hmemW⟩
      have h0 : φ (A *ᵥ Pi.single v 1) = 0 := by
        change (proj (A *ᵥ Pi.single v 1)).val e0 = 0
        rw [hpw]; rfl
      rw [hφ_eq] at h0
      have : dotProduct (A *ᵥ Pi.single v 1) y = (Aᵀ *ᵥ y) v := by
        simp [mulVec, dotProduct, Pi.single_apply]
      exact this ▸ h0
    have hf0 := horth y hy_ker
    rw [← hφ_eq] at hf0
    exact he0 hf0

lemma exists_dual_vec_of_not_mem_range {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (A : Matrix E V (ZMod 2)) (u : E → ZMod 2) (hu : ¬∃ w : V → ZMod 2, A *ᵥ w = u) :
    ∃ y : E → ZMod 2, Aᵀ *ᵥ y = 0 ∧ dotProduct u y = 1 := by
  by_contra h
  push Not at h
  apply hu
  rw [mem_range_mulVec_iff_orth]
  intro y hy
  rcases zmod2_cases (dotProduct u y) with h0 | h1
  · exact h0
  · exact absurd h1 (h y hy)

lemma exists_vec_extending_functional {E : Type} [Fintype E] [DecidableEq E]
    (K : Submodule (ZMod 2) (E → ZMod 2)) (φ : K →ₗ[ZMod 2] ZMod 2) :
    ∃ u : E → ZMod 2, ∀ y : K, dotProduct u y.val = φ y := by
  obtain ⟨K', hcompl⟩ := K.exists_isCompl
  let ψ : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (Submodule.projectionOnto K K' hcompl)
  refine ⟨fun e => ψ (Pi.single e 1), fun y => ?_⟩
  have hψy : ψ y.val = φ y := by
    simp [ψ, Submodule.projectionOnto_apply_left hcompl y]
  rw [← hψy]
  have hy : y.val = ∑ e : E, y.val e • Pi.single e (1 : ZMod 2) := by
    ext e; simp [Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm]

/-! ## HGP Matrix Identities -/
lemma hgpHX_mulVec_inl {E V : Type} [Fintype E] [Fintype V] [DecidableEq E]
    (A : Matrix E V (ZMod 2)) (z : ((V × E) ⊕ (E × V)) → ZMod 2) (e₁ e₂ : E) :
    (hgpHX A *ᵥ z) (e₁, e₂) =
      (∑ v : V, A e₁ v * z (Sum.inl (v, e₂))) + (∑ v : V, A e₂ v * z (Sum.inr (e₁, v))) := by
  simp only [mulVec, dotProduct, hgpHX, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single e₂ (fun e' _ hne => by simp [hne.symm]) (by simp)]; simp
  · rw [Finset.sum_eq_single e₁ (fun e' _ hne => Finset.sum_eq_zero fun v _ => by simp [hne.symm]) (by simp)]
    simp

lemma hgpHZT_mulVec_inl {E V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix E V (ZMod 2)) (s : V × V → ZMod 2) (v : V) (e : E) :
    ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (v, e)) = ∑ v₂ : V, A e v₂ * s (v, v₂) := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, hgpHZ, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v (fun v₁ _ hne => Finset.sum_eq_zero fun v₂ _ => by simp [hne]) (by simp)]
  simp

lemma hgpHZT_mulVec_inr {E V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix E V (ZMod 2)) (s : V × V → ZMod 2) (e : E) (v : V) :
    ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e, v)) = ∑ v₁ : V, A e v₁ * s (v₁, v) := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, hgpHZ, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [Finset.sum_eq_single v (fun v₂ _ hne => by simp [hne]) (by simp)]; simp

lemma hgpHX_mul_HZT_eq_zero {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (A : Matrix E V (ZMod 2)) : hgpHX A * (hgpHZ A)ᵀ = 0 := by
  ext ⟨e₁, e₂⟩ ⟨v₁, v₂⟩
  have hcol : (hgpHX A * (hgpHZ A)ᵀ) (e₁, e₂) (v₁, v₂) =
      (hgpHX A *ᵥ fun c => (hgpHZ A)ᵀ c (v₁, v₂)) (e₁, e₂) := rfl
  rw [hcol, hgpHX_mulVec_inl]
  simp only [Matrix.transpose_apply, hgpHZ, Matrix.of_apply, Matrix.zero_apply]
  have h1 : (∑ v : V, A e₁ v * if v₁ = v then A e₂ v₂ else 0) = A e₁ v₁ * A e₂ v₂ := by
    rw [Finset.sum_eq_single v₁ (fun v _ hne => by simp [hne.symm]) (by simp)]; simp
  have h2 : (∑ v : V, A e₂ v * if v₂ = v then A e₁ v₁ else 0) = A e₂ v₂ * A e₁ v₁ := by
    rw [Finset.sum_eq_single v₂ (fun v _ hne => by simp [hne.symm]) (by simp)]; simp
  rw [h1, h2, mul_comm (A e₂ v₂) (A e₁ v₁), zmod2_add_self]

lemma kron_mul_inv {α : Type} [Fintype α] [DecidableEq α]
    (M Minv : Matrix α α (ZMod 2)) (h : M * Minv = 1) :
    kronMat M M * kronMat Minv Minv = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hrew : (∑ x : α, ∑ y : α, (M a₁ x * M a₂ y) * (Minv x b₁ * Minv y b₂)) =
      (∑ x : α, M a₁ x * Minv x b₁) * (∑ y : α, M a₂ y * Minv y b₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrew]
  change (M * Minv) a₁ b₁ * (M * Minv) a₂ b₂ = _
  rw [h]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2, Matrix.one_apply]

lemma kron_mulVec_prod {α : Type} [Fintype α]
    (M : Matrix α α (ZMod 2)) (x y : α → ZMod 2) :
    kronMat M M *ᵥ (fun p : α × α => x p.1 * y p.2) =
      fun p : α × α => (M *ᵥ x) p.1 * (M *ᵥ y) p.2 := by
  ext ⟨a₁, a₂⟩
  simp only [mulVec, dotProduct, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => by ring

lemma kron_rowWtLe {α : Type} [Fintype α] (M N : Matrix α α (ZMod 2)) (wM wN : ℕ)
    (hM : rowWtLe M wM) (hN : rowWtLe N wN) :
    rowWtLe (kronMat M N) (wM * wN) := by
  intro ⟨a₁, a₂⟩
  change vecWt (fun p : α × α => M a₁ p.1 * N a₂ p.2) ≤ wM * wN
  rw [vecWt_kron_vec]; exact Nat.mul_le_mul (hM a₁) (hN a₂)

lemma kron_colWtLe {α : Type} [Fintype α] (M N : Matrix α α (ZMod 2)) (cM cN : ℕ)
    (hM : colWtLe M cM) (hN : colWtLe N cN) :
    colWtLe (kronMat M N) (cM * cN) := by
  intro ⟨b₁, b₂⟩
  have hwk : vecWt (fun p : α × α => M p.1 b₁ * N p.2 b₂) =
      vecWt (fun p => M p b₁) * vecWt (fun p => N p b₂) :=
    vecWt_kron_vec (fun p => M p b₁) (fun p => N p b₂)
  change vecWt (fun p : α × α => M p.1 b₁ * N p.2 b₂) ≤ cM * cN
  rw [hwk]; exact Nat.mul_le_mul (hM b₁) (hN b₂)

lemma hgp_diff_rowWtLe {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (A : Matrix E V (ZMod 2)) (M : Matrix E E (ZMod 2))
    (hMA : rowWtLe (M * A) 4) (hM : rowWtLe M 2) :
    rowWtLe (kronMat M M * hgpHX A) 16 := by
  intro ⟨e₁, e₂⟩
  have hrow : (kronMat M M * hgpHX A) (e₁, e₂) =
      (fun col => match col with
        | Sum.inl (v, e') => (M * A) e₁ v * M e₂ e'
        | Sum.inr _ => 0) +
      (fun col => match col with
        | Sum.inl _ => 0
        | Sum.inr (e', v) => M e₁ e' * (M * A) e₂ v) := by
    ext col
    cases col with
    | inl p =>
      rcases p with ⟨v, e'⟩
      simp only [Pi.add_apply, add_zero, Matrix.mul_apply, kronMat, Matrix.of_apply,
        hgpHX, Matrix.of_apply, Fintype.sum_prod_type]
      have hsum : (∑ x : E, ∑ y : E, M e₁ x * M e₂ y * if y = e' then A x v else 0) =
          (∑ x : E, M e₁ x * A x v) * M e₂ e' := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single e' (fun y _ hne => by simp [hne]) (by simp)]
        simp; ring
      simpa [Matrix.mul_apply] using hsum
    | inr p =>
      rcases p with ⟨e', v⟩
      simp only [Pi.add_apply, zero_add, Matrix.mul_apply, kronMat, Matrix.of_apply,
        hgpHX, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single e' (fun x _ hne => Finset.sum_eq_zero fun y _ => by simp [hne]) (by simp)]
      simp only [ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrow]
  refine le_trans (vecWt_add_le _ _) ?_
  have hw1 : vecWt (fun col : (V × E) ⊕ (E × V) => match col with
      | Sum.inl (v, e') => (M * A) e₁ v * M e₂ e' | Sum.inr _ => 0) ≤ 8 := by
    have heq : vecWt (fun col : (V × E) ⊕ (E × V) => match col with
        | Sum.inl (v, e') => (M * A) e₁ v * M e₂ e' | Sum.inr _ => 0) =
        vecWt (fun p : V × E => (M * A) e₁ p.1 * M e₂ p.2) := by
      unfold vecWt
      refine Finset.card_bij (fun c hc => match c with | Sum.inl p => p | Sum.inr _ => by simp at hc)
        ?_ ?_ ?_
      · rintro (p | p) hp
        · simp at hp ⊢; exact hp
        · simp at hp
      · rintro (p₁ | p₁) h₁ (p₂ | p₂) h₂ heq
        · exact congrArg Sum.inl heq
        · simp at h₂
        · simp at h₁
        · simp at h₁
      · rintro p hp; exact ⟨Sum.inl p, by simpa using hp, rfl⟩
    rw [heq]
    have hwk : vecWt (fun p : V × E => (M * A) e₁ p.1 * M e₂ p.2) =
        vecWt ((M * A) e₁) * vecWt (M e₂) := vecWt_kron_vec ((M * A) e₁) (M e₂)
    rw [hwk]; exact Nat.mul_le_mul (hMA e₁) (hM e₂)
  have hw2 : vecWt (fun col : (V × E) ⊕ (E × V) => match col with
      | Sum.inl _ => 0 | Sum.inr (e', v) => M e₁ e' * (M * A) e₂ v) ≤ 8 := by
    have heq : vecWt (fun col : (V × E) ⊕ (E × V) => match col with
        | Sum.inl _ => 0 | Sum.inr (e', v) => M e₁ e' * (M * A) e₂ v) =
        vecWt (fun p : E × V => M e₁ p.1 * (M * A) e₂ p.2) := by
      unfold vecWt
      refine Finset.card_bij (fun c hc => match c with | Sum.inr p => p | Sum.inl _ => by simp at hc)
        ?_ ?_ ?_
      · rintro (p | p) hp
        · simp at hp
        · simp at hp ⊢; exact hp
      · rintro (p₁ | p₁) h₁ (p₂ | p₂) h₂ heq
        · simp at h₁
        · simp at h₁
        · simp at h₂
        · exact congrArg Sum.inr heq
      · rintro p hp; exact ⟨Sum.inr p, by simpa using hp, rfl⟩
    rw [heq]
    have hwk : vecWt (fun p : E × V => M e₁ p.1 * (M * A) e₂ p.2) =
        vecWt (M e₁) * vecWt ((M * A) e₂) := vecWt_kron_vec (M e₁) ((M * A) e₂)
    rw [hwk]; exact Nat.mul_le_mul (hM e₁) (hMA e₂)
  omega

lemma hgp_diff_colWtLe {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] {dmax : ℕ}
    (A : Matrix E V (ZMod 2)) (M : Matrix E E (ZMod 2))
    (hMA : colWtLe (M * A) (2 * dmax)) (hM : colWtLe M 2) :
    colWtLe (kronMat M M * hgpHX A) (4 * dmax) := by
  intro col
  cases col with
  | inl p =>
    rcases p with ⟨v, e'⟩
    have hcol : (fun r : E × E => (kronMat M M * hgpHX A) r (Sum.inl (v, e'))) =
        fun r : E × E => (M * A) r.1 v * M r.2 e' := by
      ext ⟨e₁, e₂⟩
      simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, hgpHX, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [show (∑ x : E, ∑ y : E, M e₁ x * M e₂ y * if y = e' then A x v else 0) =
          (∑ x : E, M e₁ x * A x v) * M e₂ e' by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single e' (fun y _ hne => by simp [hne]) (by simp)]
        simp only [ite_true]; ring]
    rw [hcol]
    have hwk : vecWt (fun r : E × E => (M * A) r.1 v * M r.2 e') =
        vecWt (fun r => (M * A) r v) * vecWt (fun r => M r e') :=
      vecWt_kron_vec (fun r => (M * A) r v) (fun r => M r e')
    rw [hwk]
    calc vecWt (fun r => (M * A) r v) * vecWt (fun r => M r e')
        ≤ (2 * dmax) * 2 := Nat.mul_le_mul (hMA v) (hM e')
      _ = 4 * dmax := by ring
  | inr p =>
    rcases p with ⟨e', v⟩
    have hcol : (fun r : E × E => (kronMat M M * hgpHX A) r (Sum.inr (e', v))) =
        fun r : E × E => M r.1 e' * (M * A) r.2 v := by
      ext ⟨e₁, e₂⟩
      simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, hgpHX, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single e' (fun x _ hne => Finset.sum_eq_zero fun y _ => by simp [hne]) (by simp)]
      simp only [ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hcol]
    have hwk : vecWt (fun r : E × E => M r.1 e' * (M * A) r.2 v) =
        vecWt (fun r => M r e') * vecWt (fun r => (M * A) r v) :=
      vecWt_kron_vec (fun r => M r e') (fun r => (M * A) r v)
    rw [hwk]
    calc vecWt (fun r => M r e') * vecWt (fun r => (M * A) r v)
        ≤ 2 * (2 * dmax) := Nat.mul_le_mul (hM e') (hMA v)
      _ = 4 * dmax := by ring

/-! ## Elementary Künneth Spanning (Lemma 16) -/
theorem hgp_kunneth_span {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (A : Matrix E V (ZMod 2)) (v₀ : V)
    (hconn : ∀ v : V → ZMod 2, A *ᵥ v = 0 ↔ v = 0 ∨ v = fun _ => 1)
    (z : ((V × E) ⊕ (E × V)) → ZMod 2) (hz : hgpHX A *ᵥ z = 0) :
    ∃ (s : V × V → ZMod 2) (u₁ u₂ : E → ZMod 2),
      z = (hgpHZ A)ᵀ *ᵥ s + fun col => match col with
        | Sum.inl (_, e) => u₁ e
        | Sum.inr (e, _) => u₂ e := by
  let Z₁ : V → E → ZMod 2 := fun v e => z (Sum.inl (v, e))
  let Z₂ : E → V → ZMod 2 := fun e v => z (Sum.inr (e, v))
  have h1_ker : ∀ y : E → ZMod 2, Aᵀ *ᵥ y = 0 →
      A *ᵥ (fun v => dotProduct (Z₁ v) y) = 0 := by
    intro y hy; ext e₁
    have hsum : ∑ e₂ : E, (hgpHX A *ᵥ z) (e₁, e₂) * y e₂ = 0 := by
      simp [congrFun hz (e₁, _)]
    have hrew : ∑ e₂ : E, (hgpHX A *ᵥ z) (e₁, e₂) * y e₂ =
        (∑ v : V, A e₁ v * dotProduct (Z₁ v) y) +
        (∑ v : V, Z₂ e₁ v * (Aᵀ *ᵥ y) v) := by
      simp_rw [hgpHX_mulVec_inl, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [dotProduct, Z₁, Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ => by ring
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [mulVec, dotProduct, Matrix.transpose_apply, Z₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => by ring
    rw [hrew, hy] at hsum
    simpa [mulVec, dotProduct] using hsum
  have hconst1 : ∀ y : E → ZMod 2, Aᵀ *ᵥ y = 0 → ∀ v : V, dotProduct (Z₁ v) y = dotProduct (Z₁ v₀) y := by
    intro y hy v
    rcases (hconn _).mp (h1_ker y hy) with h0 | h1
    · simp [congrFun h0 v, congrFun h0 v₀]
    · simp [congrFun h1 v, congrFun h1 v₀]
  let K : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.ker Aᵀ.mulVecLin
  let φ : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => dotProduct (Z₁ v₀) y.val
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun c x => by simp [dotProduct_smul] }
  obtain ⟨u₁, hu₁⟩ := exists_vec_extending_functional K φ
  have hZ₁'_orth : ∀ v : V, ∀ y : E → ZMod 2, Aᵀ *ᵥ y = 0 → dotProduct (Z₁ v + u₁) y = 0 := by
    intro v y hy
    rw [add_dotProduct, hconst1 y hy v, hu₁ ⟨y, hy⟩]
    exact zmod2_add_self _
  have hS_ex : ∀ v : V, ∃ sv : V → ZMod 2, A *ᵥ sv = Z₁ v + u₁ := fun v =>
    (mem_range_mulVec_iff_orth A (Z₁ v + u₁)).mpr (hZ₁'_orth v)
  choose Srow hSrow using hS_ex
  let s : V × V → ZMod 2 := fun p => Srow p.1 p.2
  have hZ₁_eq : ∀ v e, Z₁ v e = ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (v, e)) + u₁ e := by
    intro v e
    have h := congrFun (hSrow v) e
    have hmv : (A *ᵥ Srow v) e = ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (v, e)) := by
      rw [hgpHZT_mulVec_inl]; rfl
    rw [hmv, Pi.add_apply] at h
    have : Z₁ v e = (Z₁ v e + u₁ e) + u₁ e := by rw [add_assoc, zmod2_add_self, add_zero]
    rw [this, ← h]
  have hA1 : A *ᵥ (fun _ => 1) = 0 := (hconn _).mpr (Or.inr rfl)
  have hZ₂_ker : ∀ e₁ : E, A *ᵥ (fun v => Z₂ e₁ v + ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e₁, v))) = 0 := by
    intro e₁; ext e₂
    have h0 : (∑ v : V, A e₁ v * Z₁ v e₂) + (∑ v : V, A e₂ v * Z₂ e₁ v) = 0 := by
      have hh := congrFun hz (e₁, e₂)
      rw [hgpHX_mulVec_inl, Pi.zero_apply] at hh
      exact hh
    have hsub : (∑ v : V, A e₁ v * Z₁ v e₂) =
        ∑ v : V, A e₁ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (v, e₂)) := by
      simp_rw [hZ₁_eq, mul_add, Finset.sum_add_distrib]
      have hu0 : ∑ v : V, A e₁ v * u₁ e₂ = 0 := by
        rw [← Finset.sum_mul]
        have := congrFun hA1 e₁
        simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
        simp [this]
      rw [hu0, add_zero]
    have hzero : (hgpHX A *ᵥ ((hgpHZ A)ᵀ *ᵥ s)) (e₁, e₂) = 0 := by
      rw [Matrix.mulVec_mulVec, hgpHX_mul_HZT_eq_zero, Matrix.zero_mulVec]; rfl
    rw [hgpHX_mulVec_inl] at hzero
    rw [hsub] at h0
    simp only [mulVec, dotProduct, Z₂, mul_add, Finset.sum_add_distrib, Pi.zero_apply]
    have hsum_eq : (∑ v : V, A e₂ v * z (Sum.inr (e₁, v))) +
        (∑ v : V, A e₂ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e₁, v))) =
        ((∑ v : V, A e₁ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (v, e₂))) +
          ∑ v : V, A e₂ v * z (Sum.inr (e₁, v))) +
        ((∑ v : V, A e₁ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (v, e₂))) +
          ∑ v : V, A e₂ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e₁, v))) := by
      set a := ∑ v : V, A e₁ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (v, e₂))
      set b := ∑ v : V, A e₂ v * z (Sum.inr (e₁, v))
      set c := ∑ v : V, A e₂ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e₁, v))
      calc b + c = (a + a) + (b + c) := by rw [zmod2_add_self, zero_add]
        _ = (a + b) + (a + c) := by ring
    change (∑ v : V, A e₂ v * z (Sum.inr (e₁, v))) +
      (∑ v : V, A e₂ v * ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e₁, v))) = 0
    rw [hsum_eq, h0, hzero, add_zero]
  let u₂ : E → ZMod 2 := fun e => Z₂ e v₀ + ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e, v₀))
  refine ⟨s, u₁, u₂, funext fun col => ?_⟩
  cases col with
  | inl p => rcases p with ⟨v, e⟩; exact hZ₁_eq v e
  | inr p =>
    rcases p with ⟨e, v⟩
    simp only [Pi.add_apply]
    have hconst2 : Z₂ e v + ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e, v)) = u₂ e := by
      rcases (hconn _).mp (hZ₂_ker e) with h0 | h1
      · simp [u₂, congrFun h0 v, congrFun h0 v₀]
      · simp [u₂, congrFun h1 v, congrFun h1 v₀]
    calc Z₂ e v = (Z₂ e v + ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e, v))) + ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e, v)) := by
          rw [add_assoc, zmod2_add_self, add_zero]
      _ = ((hgpHZ A)ᵀ *ᵥ s) (Sum.inr (e, v)) + u₂ e := by rw [hconst2, add_comm]

/-! ## Quantum Hypergraph Product Collapse (Theorem 17) -/
lemma hgp_edge_card_bounds {n dmax : ℕ} {ε : ℝ} (hn : 2 ≤ n) (G : BipartiteGraph n) (hdeg : G.maxDegLe dmax)
    (hexp : G.IsOneSidedExpander ε) :
    2 * n ≤ Fintype.card G.E ∧ Fintype.card G.E ≤ dmax * n := by
  let L := Finset.univ.filter fun v : Fin (2 * n) => G.isLeft v = true
  have hpart : Fintype.card G.E =
      ∑ v ∈ L, (Finset.univ.filter fun e : G.E => G.endOn true e = v).card := by
    rw [← Finset.card_univ]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.E))
      (t := L) (f := G.endOn true) (fun e _ =>
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.isLeft_endOn true e⟩))
    exact hfib
  rw [hpart]
  constructor
  · calc 2 * n = ∑ _v ∈ L, 2 := by simp [L, G.left_card]; ring
      _ ≤ ∑ v ∈ L, (Finset.univ.filter fun e : G.E => G.endOn true e = v).card := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvl : G.isLeft v = true := (Finset.mem_filter.mp hv).2
        have hex := hexp.2 {v} (by simp [hvl]) (by simp; omega)
        have hε := hexp.1
        have hnb_ge2 : 2 ≤ (G.nbrs {v}).card := by
          have h1lt : (1 : ℝ) < ((G.nbrs {v}).card : ℝ) := by simp at hex; linarith
          have h1nat : 1 < (G.nbrs {v}).card := by exact_mod_cast h1lt
          omega
        refine le_trans hnb_ge2 ?_
        have hsub : G.nbrs {v} ⊆ (Finset.univ.filter fun e : G.E => G.endOn true e = v).image (G.endOn false) := by
          intro w hw
          simp only [BipartiteGraph.nbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw
          rcases hw with ⟨e, ⟨hl, hr⟩ | ⟨hr, hl⟩⟩
          · refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [BipartiteGraph.endOn]; rw [hl, ite_eq_left hvl]
            · change G.endOn (!true) e = w
              rw [G.endOn_opp, hl, ite_eq_left hvl, hr]
          · refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
            · have hln : G.isLeft (G.leftEnd e) ≠ true := fun h => G.bipartite e (h.trans (hr ▸ hvl).symm)
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [BipartiteGraph.endOn]; rw [ite_eq_right hln, hr]
            · have hln : G.isLeft (G.leftEnd e) ≠ true := fun h => G.bipartite e (h.trans (hr ▸ hvl).symm)
              change G.endOn (!true) e = w
              rw [G.endOn_opp, ite_eq_right hln, hl]
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  · calc ∑ v ∈ L, (Finset.univ.filter fun e : G.E => G.endOn true e = v).card
        ≤ ∑ _v ∈ L, dmax := Finset.sum_le_sum fun v _ => by
          refine le_trans (Finset.card_le_card fun e he => ?_) (hdeg v)
          have he' : G.endOn true e = v := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [BipartiteGraph.endOn] at he'
          by_cases hls : G.isLeft (G.leftEnd e) = true
          · rw [ite_eq_left hls] at he'; exact Or.inl he'
          · rw [ite_eq_right hls] at he'; exact Or.inr he'
      _ = dmax * n := by simp [L, G.left_card]; ring

theorem hgp_collapse_proof {n q dmax : ℕ} {mr : Fin q → ℕ} {ε : ℝ}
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
    (∀ z, H'X *ᵥ z = 0 → HasClassBarrierLe H'X HZ z (4 * q)) := by
  classical
  dsimp only
  let A := QL.ordInc
  let E := Σ r : Fin q, Fin (mr r)
  let V := Fin (2 * n)
  have hcomm : hgpHX A * (hgpHZ A)ᵀ = 0 := hgpHX_mul_HZT_eq_zero A
  have hE_bounds := hgp_edge_card_bounds hn G hdeg hexp
  have hE_card : Fintype.card E = Fintype.card G.E := Fintype.card_congr QL.eIdx
  have hA1 : A *ᵥ (fun _ => 1) = 0 := (hconn _).mpr (Or.inr rfl)
  -- Classical barrier lower bound on A
  have hA_low : ∀ z : V → ZMod 2, A *ᵥ z = 0 → z ≠ 0 →
      HasBarrierGeR A z (ε * ((n / 2 : ℕ) : ℝ)) := by
    intro z hz hne p hp
    have hz1 : z = fun _ => 1 := (hconn z).mp hz |>.resolve_left hne
    subst hz1
    have hwt1 : vecWt (fun _ : V => (1 : ZMod 2)) = 2 * n := by unfold vecWt; simp [V]
    obtain ⟨w, hw, hww⟩ := isFlipPath_intermediate_wt hp (k := n) (Or.inl ⟨by rw [vecWt_zero]; omega, by rw [hwt1]; omega⟩)
    let S := Finset.univ.filter fun v : V => w v ≠ 0
    have hw_eq : w = fun v => if v ∈ S then (1 : ZMod 2) else 0 := funext fun v => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (w v) with h0 | h1
      · simp [h0]
      · simp [h1]
    refine ⟨w, hw, ?_⟩
    rw [ordInc_wt_eq QL w, hw_eq]
    exact balanced_cut_lower_bound G hexp S hww
  -- Canonical vector definitions
  let canonL (u : E → ZMod 2) : ((V × E) ⊕ (E × V)) → ZMod 2 := fun col => match col with
    | Sum.inl (_, e) => u e | Sum.inr _ => 0
  let canonR (u : E → ZMod 2) : ((V × E) ⊕ (E × V)) → ZMod 2 := fun col => match col with
    | Sum.inl _ => 0 | Sum.inr (e, _) => u e
  have hcanonL_ker : ∀ u, hgpHX A *ᵥ canonL u = 0 := fun u => by
    ext ⟨e₁, e₂⟩; rw [hgpHX_mulVec_inl]
    simp only [canonL, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
    have := congrFun hA1 e₁; simp only [mulVec, dotProduct, mul_one] at this; simp [this]
  have hcanonR_ker : ∀ u, hgpHX A *ᵥ canonR u = 0 := fun u => by
    ext ⟨e₁, e₂⟩; rw [hgpHX_mulVec_inl]
    simp only [canonR, mul_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_mul]
    have := congrFun hA1 e₂; simp only [mulVec, dotProduct, mul_one] at this; simp [this]
  -- Non-vacuity: dim(im A) ≤ |V| - 1 < |E|, so ∃ u ∉ im A giving a nontrivial logical!
  have hex_nt : ∃ z, hgpHX A *ᵥ z = 0 ∧ ∀ s, (hgpHZ A)ᵀ *ᵥ s ≠ z := by
    have hdim_lt : Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) <
        Module.finrank (ZMod 2) (E → ZMod 2) := by
      have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
        have h1_mem : (fun _ : V => (1 : ZMod 2)) ∈ LinearMap.ker A.mulVecLin := hA1
        have h1_ne : (⟨fun _ : V => (1 : ZMod 2), h1_mem⟩ : LinearMap.ker A.mulVecLin) ≠ 0 := by
          intro h; exact one_ne_zero (congrFun (congrArg Subtype.val h) ⟨0, by omega⟩)
        exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, h1_ne⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hdV : Module.finrank (ZMod 2) (V → ZMod 2) = 2 * n := by simp [V]
      have hdE : Module.finrank (ZMod 2) (E → ZMod 2) = Fintype.card G.E := by simp [hE_card]
      rw [hdV] at hrn; rw [hdE]
      have hge := hE_bounds.1
      omega
    have hne_top : LinearMap.range A.mulVecLin ≠ ⊤ := fun htop => by
      rw [htop, finrank_top] at hdim_lt; exact lt_irrefl _ hdim_lt
    obtain ⟨u, hu⟩ : ∃ u : E → ZMod 2, ¬∃ w : V → ZMod 2, A *ᵥ w = u := by
      by_contra h; push Not at h
      exact hne_top (eq_top_iff.mpr fun u _ => h u)
    obtain ⟨y, hy_ker, huy⟩ := exists_dual_vec_of_not_mem_range A u hu
    refine ⟨canonL u, hcanonL_ker u, fun s hs => ?_⟩
    have hsum : ∑ e : E, ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (⟨0, by omega⟩, e)) * y e = dotProduct u y := by
      congr 1; ext e; rw [congrFun hs (Sum.inl (⟨0, by omega⟩, e))]
    have hleft : ∑ e : E, ((hgpHZ A)ᵀ *ᵥ s) (Sum.inl (⟨0, by omega⟩, e)) * y e = 0 := by
      simp_rw [hgpHZT_mulVec_inl, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v₂ _ => ?_
      have : (∑ e : E, A e v₂ * s (⟨0, by omega⟩, v₂) * y e) = s (⟨0, by omega⟩, v₂) * (Aᵀ *ᵥ y) v₂ := by
        simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [this, hy_ker]; simp
    rw [hleft, huy] at hsum; exact zero_ne_one hsum
  -- Lower bound on every nontrivial Z-class (Lemma 7 + Lemma 16)
  have h1_ne : (fun _ : V => (1 : ZMod 2)) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)
  have hZ_low : ∀ z, hgpHX A *ᵥ z = 0 → (∀ s, (hgpHZ A)ᵀ *ᵥ s ≠ z) →
      HasClassBarrierGeR (hgpHX A) (hgpHZ A) z (ε * ((n / 2 : ℕ) : ℝ)) := by
    intro z hz hnt
    obtain ⟨s₀, u₁, u₂, hz_eq⟩ := hgp_kunneth_span A ⟨0, by omega⟩ hconn z hz
    have hnot_both : ¬((∃ w, A *ᵥ w = u₁) ∧ (∃ w, A *ᵥ w = u₂)) := by
      rintro ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩
      apply hnt (s₀ + fun p : V × V => w₁ p.2 + w₂ p.1)
      ext col; rw [hz_eq, Matrix.mulVec_add]
      cases col with
      | inl p =>
        rcases p with ⟨v, e⟩; simp only [Pi.add_apply, hgpHZT_mulVec_inl]
        have hsum : (∑ v₂ : V, A e v₂ * (w₁ v₂ + w₂ v)) = (A *ᵥ w₁) e := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have h2 : ∑ v₂ : V, A e v₂ * w₂ v = 0 := by
            rw [← Finset.sum_mul]
            have := congrFun hA1 e; simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
            rw [this, zero_mul]
          rw [h2, add_zero]; rfl
        rw [hsum]
      | inr p =>
        rcases p with ⟨e, v⟩; simp only [Pi.add_apply, hgpHZT_mulVec_inr]
        have hsum : (∑ v₁ : V, A e v₁ * (w₁ v + w₂ v₁)) = (A *ᵥ w₂) e := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have h1 : ∑ v₁ : V, A e v₁ * w₁ v = 0 := by
            rw [← Finset.sum_mul]
            have := congrFun hA1 e; simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
            rw [this, zero_mul]
          rw [h1, zero_add]; rfl
        rw [hsum]
    have hwt_mat_col : ∀ (T : E × E → ZMod 2) (y : E → ZMod 2),
        vecWt (fun e₁ : E => ∑ e₂ : E, T (e₁, e₂) * y e₂) ≤ vecWt T := fun T y => by
      unfold vecWt
      let S₁ := Finset.univ.filter fun e₁ : E => (∑ e₂ : E, T (e₁, e₂) * y e₂) ≠ 0
      have hsub : S₁ ⊆ (Finset.univ.filter fun p : E × E => T p ≠ 0).image Prod.fst := by
        intro e₁ he₁
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at he₁
        by_contra hnot
        refine he₁ (Finset.sum_eq_zero fun e₂ _ => ?_)
        have h0 : T (e₁, e₂) = 0 := by
          by_contra hn; exact hnot (Finset.mem_image.mpr ⟨(e₁, e₂), by simp [hn], rfl⟩)
        simp [h0]
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    by_cases hu₁ : ∃ w, A *ᵥ w = u₁
    · have hu₂ : ¬∃ w, A *ᵥ w = u₂ := fun h => hnot_both ⟨hu₁, h⟩
      obtain ⟨y, hy_ker, huy⟩ := exists_dual_vec_of_not_mem_range A u₂ hu₂
      let π1 : (((V × E) ⊕ (E × V)) → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
        { toFun := fun x v => ∑ e : E, x (Sum.inr (e, v)) * y e
          map_add' := fun a b => funext fun v => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => funext fun v => by simp [Finset.mul_sum, mul_assoc] }
      let π0 : (E × E → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
        { toFun := fun T e₂ => ∑ e₁ : E, T (e₁, e₂) * y e₁
          map_add' := fun a b => funext fun e₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => funext fun e₂ => by simp [Finset.mul_sum, mul_assoc] }
      have hcm : ∀ x, π0 (hgpHX A *ᵥ x) = A *ᵥ π1 x := fun x => funext fun e₂ => by
        simp only [π0, π1, LinearMap.coe_mk, AddHom.coe_mk, hgpHX_mulVec_inl,
          add_mul, Finset.sum_add_distrib]
        have h1 : (∑ e₁ : E, (∑ v : V, A e₁ v * x (Sum.inl (v, e₂))) * y e₁) = 0 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun v _ => ?_
          have : (∑ e₁ : E, A e₁ v * x (Sum.inl (v, e₂)) * y e₁) =
              x (Sum.inl (v, e₂)) * (Aᵀ *ᵥ y) v := by
            simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₁ _ => by ring
          rw [this, hy_ker]; simp
        rw [h1, zero_add]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e₁ _ => by ring
      have hkl : ∀ s, π1 ((hgpHZ A)ᵀ *ᵥ s) = 0 := fun s => funext fun v => by
        simp only [π1, LinearMap.coe_mk, AddHom.coe_mk, hgpHZT_mulVec_inr, Finset.sum_mul, Pi.zero_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun v₁ _ => ?_
        have : (∑ e : E, A e v₁ * s (v₁, v) * y e) = s (v₁, v) * (Aᵀ *ᵥ y) v₁ := by
          simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [this, hy_ker]; simp
      have hwt0 : ∀ T, vecWt (π0 T) ≤ vecWt T := fun T => by
        have hsw := hwt_mat_col (fun p : E × E => T (p.2, p.1)) y
        have heq : vecWt (fun p : E × E => T (p.2, p.1)) = vecWt T :=
          vecWt_congr_equiv (Equiv.prodComm E E) T
        simpa [π0, heq] using hsw
      have hwt1 : ∀ col, vecWt (π1 (Pi.single col 1)) ≤ 1 := fun col => by
        cases col with
        | inl p =>
          have : π1 (Pi.single (Sum.inl p) 1) = 0 := funext fun v => by simp [π1]
          rw [this, vecWt_zero]; omega
        | inr p =>
          rcases p with ⟨e₀, v₀⟩
          have hsub : (Finset.univ.filter fun v : V => (π1 (Pi.single (Sum.inr (e₀, v₀)) 1)) v ≠ 0) ⊆ {v₀} := by
            intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
            by_contra hne; refine hv (by simp [π1, hne])
          exact le_trans (Finset.card_le_card hsub) (by simp)
      have hπz : π1 z = fun _ => 1 := funext fun v => by
        rw [hz_eq, map_add, hkl s₀, zero_add]
        simp only [π1, LinearMap.coe_mk, AddHom.coe_mk]
        exact huy
      exact chain_map_lower_bound_R (hgpHX A) (hgpHZ A) A π1 π0 hcm hkl hwt0 hwt1
        (hπz ▸ hA_low _ hA1 h1_ne)
    · obtain ⟨y, hy_ker, huy⟩ := exists_dual_vec_of_not_mem_range A u₁ hu₁
      let π1 : (((V × E) ⊕ (E × V)) → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
        { toFun := fun x v => ∑ e : E, x (Sum.inl (v, e)) * y e
          map_add' := fun a b => funext fun v => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => funext fun v => by simp [Finset.mul_sum, mul_assoc] }
      let π0 : (E × E → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
        { toFun := fun T e₁ => ∑ e₂ : E, T (e₁, e₂) * y e₂
          map_add' := fun a b => funext fun e₁ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => funext fun e₁ => by simp [Finset.mul_sum, mul_assoc] }
      have hcm : ∀ x, π0 (hgpHX A *ᵥ x) = A *ᵥ π1 x := fun x => funext fun e₁ => by
        simp only [π0, π1, LinearMap.coe_mk, AddHom.coe_mk, hgpHX_mulVec_inl,
          add_mul, Finset.sum_add_distrib]
        have h2 : (∑ e₂ : E, (∑ v : V, A e₂ v * x (Sum.inr (e₁, v))) * y e₂) = 0 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun v _ => ?_
          have : (∑ e₂ : E, A e₂ v * x (Sum.inr (e₁, v)) * y e₂) =
              x (Sum.inr (e₁, v)) * (Aᵀ *ᵥ y) v := by
            simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₂ _ => by ring
          rw [this, hy_ker]; simp
        rw [h2, add_zero]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e₂ _ => by ring
      have hkl : ∀ s, π1 ((hgpHZ A)ᵀ *ᵥ s) = 0 := fun s => funext fun v => by
        simp only [π1, LinearMap.coe_mk, AddHom.coe_mk, hgpHZT_mulVec_inl, Finset.sum_mul, Pi.zero_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun v₂ _ => ?_
        have : (∑ e : E, A e v₂ * s (v, v₂) * y e) = s (v, v₂) * (Aᵀ *ᵥ y) v₂ := by
          simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [this, hy_ker]; simp
      have hwt0 : ∀ T, vecWt (π0 T) ≤ vecWt T := fun T => hwt_mat_col T y
      have hwt1 : ∀ col, vecWt (π1 (Pi.single col 1)) ≤ 1 := fun col => by
        cases col with
        | inr p =>
          have : π1 (Pi.single (Sum.inr p) 1) = 0 := funext fun v => by simp [π1]
          rw [this, vecWt_zero]; omega
        | inl p =>
          rcases p with ⟨v₀, e₀⟩
          have hsub : (Finset.univ.filter fun v : V => (π1 (Pi.single (Sum.inl (v₀, e₀)) 1)) v ≠ 0) ⊆ {v₀} := by
            intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
            by_contra hne; refine hv (by simp [π1, hne])
          exact le_trans (Finset.card_le_card hsub) (by simp)
      have hπz : π1 z = fun _ => 1 := funext fun v => by
        rw [hz_eq, map_add, hkl s₀, zero_add]
        simp only [π1, LinearMap.coe_mk, AddHom.coe_mk]
        exact huy
      exact chain_map_lower_bound_R (hgpHX A) (hgpHZ A) A π1 π0 hcm hkl hwt0 hwt1
        (hπz ▸ hA_low _ hA1 h1_ne)
  -- Differentiated presentation H'X = (M ⊗ M) * HX
  set M := queueDiffMat mr
  set Minv := queueAccumMat mr
  set M2 := kronMat M M
  set Minv2 := kronMat Minv Minv
  set H'X := M2 * hgpHX A
  have hM2R : M2 * Minv2 = 1 := kron_mul_inv M Minv (queueDiffMat_mul_accum mr)
  have hM2L : Minv2 * M2 = 1 := kron_mul_inv Minv M (queueAccumMat_mul_diff mr)
  have hcomm' : H'X * (hgpHZ A)ᵀ = 0 := by rw [Matrix.mul_assoc, hcomm, Matrix.mul_zero]
  have hker' : ∀ z, H'X *ᵥ z = 0 ↔ hgpHX A *ᵥ z = 0 := fun z =>
    ⟨fun h => by rw [← Matrix.one_mul (hgpHX A), ← hM2L, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero],
     fun h => by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hrowMA : rowWtLe (M * A) 4 :=
    rowWtLe_mul M A 2 2 (queueDiffMat_rowWtLe mr) (fun idx => incMat_rowWtLe G (QL.eIdx idx))
  have hcolMA : colWtLe (M * A) (2 * dmax) :=
    colWtLe_mul M A 2 dmax (queueDiffMat_colWtLe mr) (fun v => by
      have : (fun idx => A idx v) = (fun e => G.incMat e v) ∘ QL.eIdx := rfl
      rw [this, vecWt_congr_equiv QL.eIdx]; exact incMat_colWtLe G hdeg v)
  have hrow' := hgp_diff_rowWtLe A M hrowMA (queueDiffMat_rowWtLe mr)
  have hcol' := hgp_diff_colWtLe A M hcolMA (queueDiffMat_colWtLe mr)
  -- Prefix path helper for 1_V
  have hpref_path : IsFlipPath 0 (fun _ : V => (1 : ZMod 2)) ((List.range (2 * n + 1)).map prefixVec) := by
    have hch : ∀ m : ℕ, m ≤ 2 * n →
        ((List.range (m + 1)).map (prefixVec (m := 2 * n))).IsChain (fun a b => vecWt (a + b) = 1) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton]
        refine List.IsChain.append (ih (by omega)) (List.isChain_singleton _) fun a ha b hb => ?_
        have hgl : ((List.range (k + 1)).map (prefixVec (m := 2 * n))).getLast? =
            some (prefixVec (m := 2 * n) k) := by
          rw [List.getLast?_map, List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
        rw [hgl] at ha
        have ha' : a = prefixVec (m := 2 * n) k := Option.some.inj (Option.mem_def.mp ha).symm
        have hb' : b = prefixVec (m := 2 * n) (k + 1) := Option.some.inj (Option.mem_def.mp hb).symm
        subst ha'; subst hb'
        have hklt : k < 2 * n := by omega
        have hdiff : prefixVec (m := 2 * n) k + prefixVec (m := 2 * n) (k + 1) =
            Pi.single (⟨k, hklt⟩ : Fin (2 * n)) 1 := by
          ext v; simp only [Pi.add_apply, prefixVec, Pi.single_apply]
          by_cases hv : v.val = k
          · have : v = ⟨k, hklt⟩ := Fin.ext hv; subst this; simp
          · have hne : v ≠ ⟨k, hklt⟩ := fun h => hv (congrArg Fin.val h)
            rw [ite_eq_right hne]
            by_cases hlt : v.val < k
            · simp [hlt, show v.val < k + 1 by omega, zmod2_add_self]
            · simp [hlt, show ¬v.val < k + 1 by omega]
        rw [hdiff, vecWt_single]
    refine ⟨?_, ?_, hch (2 * n) le_rfl⟩
    · simp only [List.head?_map, List.range_succ_eq_map, List.head?_cons, Option.map_some]
      exact congrArg some (funext fun v => by simp [prefixVec])
    · simp only [List.getLast?_map, List.range_succ,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.map_some]
      exact congrArg some (funext fun v => by simp [prefixVec, v.isLt])
  -- Sweep canonical logicals 1_V ⊗ e_f and e_f ⊗ 1_V with peak syndrome ≤ 4q
  have hliftL : ∀ (f : E), HasBarrierLe H'X (canonL (Pi.single f 1)) (4 * q) := by
    intro f
    let embed : (V → ZMod 2) → ((V × E) ⊕ (E × V)) → ZMod 2 := fun x col => match col with
      | Sum.inl (v, e) => x v * (Pi.single f (1 : ZMod 2) : E → ZMod 2) e | Sum.inr _ => 0
    have hemb_path : IsFlipPath 0 (canonL (Pi.single f 1))
        (((List.range (2 * n + 1)).map prefixVec).map embed) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.head?_map, hpref_path.1, Option.map_some]
        exact congrArg some (funext fun col => by cases col <;> simp [embed])
      · simp only [List.getLast?_map, hpref_path.2.1, Option.map_some]
        exact congrArg some (funext fun col => by cases col <;> simp [embed, canonL])
      · rw [List.isChain_map]
        refine hpref_path.2.2.imp fun a b hab => ?_
        obtain ⟨v, hv⟩ := (vecWt_eq_one_iff (a + b)).mp hab
        have hdiff : embed a + embed b = Pi.single (Sum.inl (v, f)) 1 := by
          ext col; cases col with
          | inr _ => simp [embed]
          | inl p =>
            rcases p with ⟨v', e'⟩
            change a v' * (Pi.single f (1 : ZMod 2) : E → ZMod 2) e' +
                b v' * (Pi.single f (1 : ZMod 2) : E → ZMod 2) e' =
              (Pi.single (Sum.inl (v, f)) (1 : ZMod 2) : ((V × E) ⊕ (E × V)) → ZMod 2) (Sum.inl (v', e'))
            rw [← add_mul, show a v' + b v' = (a + b) v' from rfl, hv]
            by_cases h1 : v' = v <;> by_cases h2 : e' = f
            · subst h1; subst h2; simp
            · rw [Pi.single_eq_of_ne h2, mul_zero,
                Pi.single_eq_of_ne (fun h => h2 (congrArg Prod.snd (Sum.inl.inj h)))]
            · rw [Pi.single_eq_of_ne h1, zero_mul,
                Pi.single_eq_of_ne (fun h => h1 (congrArg Prod.fst (Sum.inl.inj h)))]
            · rw [Pi.single_eq_of_ne h1, zero_mul,
                Pi.single_eq_of_ne (fun h => h1 (congrArg Prod.fst (Sum.inl.inj h)))]
        rw [hdiff, vecWt_single]
    refine ⟨_, hemb_path, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    have hsyn : H'X *ᵥ embed (prefixVec t) =
        fun p : E × E => (M *ᵥ (A *ᵥ prefixVec t)) p.1 * (M *ᵥ Pi.single f 1) p.2 := by
      have h0 : hgpHX A *ᵥ embed (prefixVec t) =
          fun p : E × E => (A *ᵥ prefixVec t) p.1 * (Pi.single f (1 : ZMod 2) : E → ZMod 2) p.2 := by
        ext ⟨e₁, e₂⟩; rw [hgpHX_mulVec_inl]
        simp only [embed, mul_zero, Finset.sum_const_zero, add_zero, mulVec, dotProduct]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [← Matrix.mulVec_mulVec, h0, kron_mulVec_prod]
    rw [hsyn, vecWt_kron_vec]
    have h1 : vecWt (M *ᵥ (A *ᵥ prefixVec t)) ≤ 2 * q := by
      have hu : ∀ r : Fin q, IsUnionIntervals 1 (fun i => (A *ᵥ prefixVec t) ⟨r, i⟩) := fun r =>
        ⟨fun _ => fun i => (A *ᵥ prefixVec t) ⟨r, i⟩, fun _ => queue_prefix_cut_is_interval G QL t r, fun i => by simp⟩
      simpa using queueDiffMat_union_intervals_wt_le mr (A *ᵥ prefixVec t) hu
    have h2 : vecWt (M *ᵥ Pi.single f 1) ≤ 2 := by
      simpa [vecWt_single] using vecWt_mulVec_le_colWt M 2 (queueDiffMat_colWtLe mr) (Pi.single f 1)
    calc vecWt (M *ᵥ (A *ᵥ prefixVec t)) * vecWt (M *ᵥ Pi.single f 1)
        ≤ (2 * q) * 2 := Nat.mul_le_mul h1 h2
      _ = 4 * q := by ring
  have hliftR : ∀ (f : E), HasBarrierLe H'X (canonR (Pi.single f 1)) (4 * q) := by
    intro f
    let embed : (V → ZMod 2) → ((V × E) ⊕ (E × V)) → ZMod 2 := fun x col => match col with
      | Sum.inl _ => 0 | Sum.inr (e, v) => (Pi.single f (1 : ZMod 2) : E → ZMod 2) e * x v
    have hemb_path : IsFlipPath 0 (canonR (Pi.single f 1))
        (((List.range (2 * n + 1)).map prefixVec).map embed) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.head?_map, hpref_path.1, Option.map_some]
        exact congrArg some (funext fun col => by cases col <;> simp [embed])
      · simp only [List.getLast?_map, hpref_path.2.1, Option.map_some]
        exact congrArg some (funext fun col => by cases col <;> simp [embed, canonR])
      · rw [List.isChain_map]
        refine hpref_path.2.2.imp fun a b hab => ?_
        obtain ⟨v, hv⟩ := (vecWt_eq_one_iff (a + b)).mp hab
        have hdiff : embed a + embed b = Pi.single (Sum.inr (f, v)) 1 := by
          ext col; cases col with
          | inl _ => simp [embed]
          | inr p =>
            rcases p with ⟨e', v'⟩
            change (Pi.single f (1 : ZMod 2) : E → ZMod 2) e' * a v' +
                (Pi.single f (1 : ZMod 2) : E → ZMod 2) e' * b v' =
              (Pi.single (Sum.inr (f, v)) (1 : ZMod 2) : ((V × E) ⊕ (E × V)) → ZMod 2) (Sum.inr (e', v'))
            rw [← mul_add, show a v' + b v' = (a + b) v' from rfl, hv]
            by_cases h1 : e' = f <;> by_cases h2 : v' = v
            · subst h1; subst h2; simp
            · rw [Pi.single_eq_of_ne h2, mul_zero,
                Pi.single_eq_of_ne (fun h => h2 (congrArg Prod.snd (Sum.inr.inj h)))]
            · rw [Pi.single_eq_of_ne h1, zero_mul,
                Pi.single_eq_of_ne (fun h => h1 (congrArg Prod.fst (Sum.inr.inj h)))]
            · rw [Pi.single_eq_of_ne h1, zero_mul,
                Pi.single_eq_of_ne (fun h => h1 (congrArg Prod.fst (Sum.inr.inj h)))]
        rw [hdiff, vecWt_single]
    refine ⟨_, hemb_path, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    have hsyn : H'X *ᵥ embed (prefixVec t) =
        fun p : E × E => (M *ᵥ Pi.single f 1) p.1 * (M *ᵥ (A *ᵥ prefixVec t)) p.2 := by
      have h0 : hgpHX A *ᵥ embed (prefixVec t) =
          fun p : E × E => (Pi.single f (1 : ZMod 2) : E → ZMod 2) p.1 * (A *ᵥ prefixVec t) p.2 := by
        ext ⟨e₁, e₂⟩; rw [hgpHX_mulVec_inl]
        simp only [embed, mul_zero, Finset.sum_const_zero, zero_add, mulVec, dotProduct]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [← Matrix.mulVec_mulVec, h0, kron_mulVec_prod]
    rw [hsyn, vecWt_kron_vec]
    have h1 : vecWt (M *ᵥ (A *ᵥ prefixVec t)) ≤ 2 * q := by
      have hu : ∀ r : Fin q, IsUnionIntervals 1 (fun i => (A *ᵥ prefixVec t) ⟨r, i⟩) := fun r =>
        ⟨fun _ => fun i => (A *ᵥ prefixVec t) ⟨r, i⟩, fun _ => queue_prefix_cut_is_interval G QL t r, fun i => by simp⟩
      simpa using queueDiffMat_union_intervals_wt_le mr (A *ᵥ prefixVec t) hu
    have h2 : vecWt (M *ᵥ Pi.single f 1) ≤ 2 := by
      simpa [vecWt_single] using vecWt_mulVec_le_colWt M 2 (queueDiffMat_colWtLe mr) (Pi.single f 1)
    calc vecWt (M *ᵥ Pi.single f 1) * vecWt (M *ᵥ (A *ᵥ prefixVec t))
        ≤ 2 * (2 * q) := Nat.mul_le_mul h2 h1
      _ = 4 * q := by ring
  -- Combine via Lemma 16 + Lemma 3 (Concatenation)
  have hZ_up : ∀ z, H'X *ᵥ z = 0 → HasClassBarrierLe H'X (hgpHZ A) z (4 * q) := by
    intro z hz
    obtain ⟨s₀, u₁, u₂, hz_eq⟩ := hgp_kunneth_span A ⟨0, by omega⟩ hconn z ((hker' z).mp hz)
    have hL_bar : HasBarrierLe H'X (canonL u₁) (4 * q) := by
      have hdecomp : canonL u₁ = ∑ f ∈ Finset.univ.filter (fun e : E => u₁ e ≠ 0), canonL (Pi.single f 1) := by
        ext col; cases col with
        | inr _ => simp [canonL]
        | inl p =>
          rcases p with ⟨v, e⟩
          simp only [canonL, Finset.sum_apply, Pi.single_apply]
          by_cases he : u₁ e ≠ 0
          · rw [Finset.sum_eq_single e (fun f _ hne => by simp [hne.symm]) (by simp [he])]
            simp [(zmod2_ne_zero_iff _).mp he]
          · simp only [not_not] at he
            rw [he]; symm; refine Finset.sum_eq_zero fun f hf => ?_
            have hne : e ≠ f := fun h => (Finset.mem_filter.mp hf).2 (h ▸ he)
            simp [hne]
      rw [hdecomp]
      exact barrier_finset_sum_le H'X _ _ (4 * q)
        (fun f _ => (hker' _).mpr (hcanonL_ker _)) (fun f _ => hliftL f)
    have hR_bar : HasBarrierLe H'X (canonR u₂) (4 * q) := by
      have hdecomp : canonR u₂ = ∑ f ∈ Finset.univ.filter (fun e : E => u₂ e ≠ 0), canonR (Pi.single f 1) := by
        ext col; cases col with
        | inl _ => simp [canonR]
        | inr p =>
          rcases p with ⟨e, v⟩
          simp only [canonR, Finset.sum_apply, Pi.single_apply]
          by_cases he : u₂ e ≠ 0
          · rw [Finset.sum_eq_single e (fun f _ hne => by simp [hne.symm]) (by simp [he])]
            simp [(zmod2_ne_zero_iff _).mp he]
          · simp only [not_not] at he
            rw [he]; symm; refine Finset.sum_eq_zero fun f hf => ?_
            have hne : e ≠ f := fun h => (Finset.mem_filter.mp hf).2 (h ▸ he)
            simp [hne]
      rw [hdecomp]
      exact barrier_finset_sum_le H'X _ _ (4 * q)
        (fun f _ => (hker' _).mpr (hcanonR_ker _)) (fun f _ => hliftR f)
    have hsum_bar : HasBarrierLe H'X (canonL u₁ + canonR u₂) (4 * q) := by
      simpa [max_self] using barrier_concat H'X ((hker' _).mpr (hcanonL_ker u₁)) hL_bar hR_bar
    refine ⟨canonL u₁ + canonR u₂, ⟨s₀, ?_⟩, hsum_bar⟩
    ext col; rw [hz_eq]
    cases col with
    | inl p =>
      simp only [Pi.add_apply, canonL, canonR, add_zero]
      ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
    | inr p =>
      simp only [Pi.add_apply, canonL, canonR, zero_add]
      ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
  exact ⟨hcomm, hE_bounds.1, hE_bounds.2, hex_nt, hZ_low, hM2R, hM2L, hcomm', hker', hrow', hcol', hZ_up⟩

end QLDPCEnergyBarrier
end
