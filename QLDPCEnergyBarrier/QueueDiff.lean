module

public import QLDPCEnergyBarrier.Basic
set_option autoImplicit false

/-!
# Queue Differentiators (Theorem 8) and Prefix-Cut Intervals (Lemma 10)
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

/-- Single-class unit lower-bidiagonal differentiator `D_r`. -/
def diffMat (r : ℕ) : Matrix (Fin r) (Fin r) (ZMod 2) :=
  Matrix.of fun i j => if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0

/-- Single-class lower-triangular accumulator `D_r⁻¹`. -/
def accumMat (r : ℕ) : Matrix (Fin r) (Fin r) (ZMod 2) :=
  Matrix.of fun i j => if j.val ≤ i.val then 1 else 0

lemma diffMat_mulVec_apply {r : ℕ} (x : Fin r → ZMod 2) (i : Fin r) :
    (diffMat r *ᵥ x) i = x i + if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0 := by
  simp only [mulVec, dotProduct, diffMat, Matrix.of_apply]
  by_cases hi : 0 < i.val
  · let prev : Fin r := ⟨i.val - 1, by omega⟩
    have hne : i ≠ prev := by intro h; have := congrArg Fin.val h; dsimp [prev] at this; omega
    have hsum : (∑ j : Fin r, (if i.val = j.val ∨ i.val = j.val + 1 then (1 : ZMod 2) else 0) * x j) =
        ∑ j ∈ ({i, prev} : Finset (Fin r)),
          (if i.val = j.val ∨ i.val = j.val + 1 then (1 : ZMod 2) else 0) * x j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : i.val ≠ j.val := fun h => hj.1 (Fin.ext h.symm)
      have h2 : i.val ≠ j.val + 1 := fun h => hj.2 (Fin.ext (by dsimp [prev]; omega))
      simp [h1, h2]
    rw [hsum, Finset.sum_pair hne]
    rw [dite_eq_left hi]
    have h1 : i.val = i.val ∨ i.val = i.val + 1 := Or.inl rfl
    have h2 : i.val = prev.val ∨ i.val = prev.val + 1 := Or.inr (by dsimp [prev]; omega)
    rw [ite_eq_left h1, ite_eq_left h2, one_mul, one_mul]
  · have hsum : (∑ j : Fin r, (if i.val = j.val ∨ i.val = j.val + 1 then (1 : ZMod 2) else 0) * x j) =
        (if i.val = i.val ∨ i.val = i.val + 1 then (1 : ZMod 2) else 0) * x i := by
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      have h1 : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
      have h2 : i.val ≠ j.val + 1 := by omega
      simp [h1, h2]
    rw [hsum]; simp [hi]

lemma diffMat_mul_accumMat (r : ℕ) : diffMat r * accumMat r = 1 := by
  ext i k
  change (diffMat r *ᵥ (fun j => accumMat r j k)) i = (1 : Matrix (Fin r) (Fin r) (ZMod 2)) i k
  rw [diffMat_mulVec_apply]
  simp only [accumMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : 0 < i.val
  · simp only [dite_eq_left hi]
    by_cases hlt : k.val < i.val
    · have hne : i ≠ k := fun h => by subst h; omega
      simp [hne, show k.val ≤ i.val by omega, show k.val ≤ i.val - 1 by omega, zmod2_add_self]
    · by_cases heq : k.val = i.val
      · have hik : k = i := Fin.ext heq
        subst hik
        simp [show ¬k.val ≤ k.val - 1 by omega]
      · have hne : i ≠ k := fun h => by subst h; omega
        simp [hne, show ¬k.val ≤ i.val by omega, show ¬k.val ≤ i.val - 1 by omega]
  · simp only [dite_eq_right hi]
    by_cases heq : k.val = i.val
    · have hik : i = k := Fin.ext heq.symm; simp [hik]
    · have hne : i ≠ k := fun h => by subst h; omega
      simp [hne, show ¬k.val ≤ i.val by omega]

lemma accumMat_mul_diffMat (r : ℕ) : accumMat r * diffMat r = 1 := by
  ext i k
  simp only [Matrix.mul_apply, accumMat, diffMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hlt : k.val < i.val
  · let k1 : Fin r := ⟨k.val + 1, by omega⟩
    have hne : k ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
    have hsum : (∑ j : Fin r, (if j.val ≤ i.val then (1 : ZMod 2) else 0) *
          (if j.val = k.val ∨ j.val = k.val + 1 then 1 else 0)) =
        ∑ j ∈ ({k, k1} : Finset (Fin r)),
          (if j.val ≤ i.val then (1 : ZMod 2) else 0) *
          (if j.val = k.val ∨ j.val = k.val + 1 then 1 else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : j.val ≠ k.val := fun h => hj.1 (Fin.ext h)
      have h2 : j.val ≠ k.val + 1 := fun h => hj.2 (Fin.ext h)
      simp [h1, h2]
    rw [hsum, Finset.sum_pair hne]
    have hne_ik : i ≠ k := fun h => by subst h; omega
    simp [hne_ik, k1, show k.val ≤ i.val by omega, show k.val + 1 ≤ i.val by omega, zmod2_add_self]
  · by_cases heq : k.val = i.val
    · have hik : i = k := Fin.ext heq.symm
      subst hik
      have hsum : (∑ j : Fin r, (if j.val ≤ i.val then (1 : ZMod 2) else 0) *
            (if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0)) =
          (if i.val ≤ i.val then (1 : ZMod 2) else 0) *
          (if i.val = i.val ∨ i.val = i.val + 1 then 1 else 0) := by
        refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
        by_cases hji : j.val ≤ i.val
        · have h1 : j.val ≠ i.val := fun h => hj (Fin.ext h)
          have h2 : j.val ≠ i.val + 1 := by omega
          simp [h1, h2]
        · simp [hji]
      rw [hsum]; simp
    · have hne_ik : i ≠ k := fun h => by subst h; omega
      simp only [ite_eq_right hne_ik]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hji : j.val ≤ i.val
      · have h1 : j.val ≠ k.val := by omega
        have h2 : j.val ≠ k.val + 1 := by omega
        simp [h1, h2]
      · simp [hji]

lemma queueDiffMat_mul_accum {q : ℕ} (mr : Fin q → ℕ) :
    queueDiffMat mr * queueAccumMat mr = 1 := by
  ext ⟨r₁, i⟩ ⟨r₂, k⟩
  simp only [Matrix.mul_apply, queueDiffMat, queueAccumMat, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_sigma]
  by_cases hr : r₁ = r₂
  · subst hr
    have hsum : (∑ r : Fin q, ∑ j : Fin (mr r),
          (if r₁ = r ∧ (i.val = j.val ∨ i.val = j.val + 1) then (1 : ZMod 2) else 0) *
          (if r = r₁ ∧ k.val ≤ j.val then 1 else 0)) =
        (diffMat (mr r₁) * accumMat (mr r₁)) i k := by
      rw [Finset.sum_eq_single r₁ (fun r _ hne => Finset.sum_eq_zero fun j _ => by simp [hne.symm]) (by simp)]
      simp [Matrix.mul_apply, diffMat, accumMat]
    rw [hsum, diffMat_mul_accumMat, Matrix.one_apply]
    simp
  · have hzero : (∑ r : Fin q, ∑ j : Fin (mr r),
          (if r₁ = r ∧ (i.val = j.val ∨ i.val = j.val + 1) then (1 : ZMod 2) else 0) *
          (if r = r₂ ∧ k.val ≤ j.val then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => by
        by_cases h1 : r₁ = r
        · subst h1; simp [hr]
        · simp [h1]
    rw [hzero]
    simp [hr]

lemma queueAccumMat_mul_diff {q : ℕ} (mr : Fin q → ℕ) :
    queueAccumMat mr * queueDiffMat mr = 1 := by
  ext ⟨r₁, i⟩ ⟨r₂, k⟩
  simp only [Matrix.mul_apply, queueDiffMat, queueAccumMat, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_sigma]
  by_cases hr : r₁ = r₂
  · subst hr
    have hsum : (∑ r : Fin q, ∑ j : Fin (mr r),
          (if r₁ = r ∧ j.val ≤ i.val then (1 : ZMod 2) else 0) *
          (if r = r₁ ∧ (j.val = k.val ∨ j.val = k.val + 1) then 1 else 0)) =
        (accumMat (mr r₁) * diffMat (mr r₁)) i k := by
      rw [Finset.sum_eq_single r₁ (fun r _ hne => Finset.sum_eq_zero fun j _ => by simp [hne.symm]) (by simp)]
      simp [Matrix.mul_apply, diffMat, accumMat]
    rw [hsum, accumMat_mul_diffMat, Matrix.one_apply]
    simp
  · have hzero : (∑ r : Fin q, ∑ j : Fin (mr r),
          (if r₁ = r ∧ j.val ≤ i.val then (1 : ZMod 2) else 0) *
          (if r = r₂ ∧ (j.val = k.val ∨ j.val = k.val + 1) then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => by
        by_cases h1 : r₁ = r
        · subst h1; simp [hr]
        · simp [h1]
    rw [hzero]
    simp [hr]

lemma queueDiffMat_rowWtLe {q : ℕ} (mr : Fin q → ℕ) : rowWtLe (queueDiffMat mr) 2 := by
  intro ⟨r, i⟩
  unfold vecWt
  let S : Finset (Σ r : Fin q, Fin (mr r)) :=
    {⟨r, i⟩} ∪ (if h : 0 < i.val then {⟨r, ⟨i.val - 1, by omega⟩⟩} else ∅)
  have hsub : (Finset.univ.filter fun b => queueDiffMat mr ⟨r, i⟩ b ≠ 0) ⊆ S := by
    intro ⟨r', j⟩ hb
    have hb' : queueDiffMat mr ⟨r, i⟩ ⟨r', j⟩ ≠ 0 := (Finset.mem_filter.mp hb).2
    simp only [queueDiffMat, Matrix.of_apply] at hb'
    by_cases hcond : r = r' ∧ (i.val = j.val ∨ i.val = j.val + 1)
    · rcases hcond with ⟨rfl, h1 | h2⟩
      · have hij : j = i := Fin.ext h1.symm
        rw [hij]; simp [S]
      · have hi : 0 < i.val := by omega
        have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj]; simp [S, hi]
    · simp only [ite_eq_right hcond, ne_eq, not_true_eq_false] at hb'
  calc (Finset.univ.filter fun b => queueDiffMat mr ⟨r, i⟩ b ≠ 0).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ({⟨r, i⟩} : Finset (Σ r : Fin q, Fin (mr r))).card +
        (if h : 0 < i.val then ({⟨r, ⟨i.val - 1, by omega⟩⟩} : Finset (Σ r : Fin q, Fin (mr r))) else ∅).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add (by simp)
        by_cases hpos : 0 < i.val <;> simp [hpos]
    _ = 2 := rfl

lemma queueDiffMat_colWtLe {q : ℕ} (mr : Fin q → ℕ) : colWtLe (queueDiffMat mr) 2 := by
  intro ⟨r, j⟩
  unfold vecWt
  let S : Finset (Σ r : Fin q, Fin (mr r)) :=
    {⟨r, j⟩} ∪ (if h : j.val + 1 < mr r then {⟨r, ⟨j.val + 1, h⟩⟩} else ∅)
  have hsub : (Finset.univ.filter fun a => queueDiffMat mr a ⟨r, j⟩ ≠ 0) ⊆ S := by
    intro ⟨r', i⟩ ha
    have ha' : queueDiffMat mr ⟨r', i⟩ ⟨r, j⟩ ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [queueDiffMat, Matrix.of_apply] at ha'
    by_cases hcond : r' = r ∧ (i.val = j.val ∨ i.val = j.val + 1)
    · rcases hcond with ⟨rfl, h1 | h2⟩
      · have hij : i = j := Fin.ext h1
        rw [hij]; simp [S]
      · have hj : j.val + 1 < mr r' := by omega
        have hi : i = ⟨j.val + 1, hj⟩ := Fin.ext h2
        rw [hi]; simp [S, hj]
    · simp only [ite_eq_right hcond, ne_eq, not_true_eq_false] at ha'
  calc (Finset.univ.filter fun a => queueDiffMat mr a ⟨r, j⟩ ≠ 0).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ({⟨r, j⟩} : Finset (Σ r : Fin q, Fin (mr r))).card +
        (if h : j.val + 1 < mr r then ({⟨r, ⟨j.val + 1, h⟩⟩} : Finset (Σ r : Fin q, Fin (mr r))) else ∅).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add (by simp)
        by_cases hj : j.val + 1 < mr r <;> simp [hj]
    _ = 2 := rfl

lemma diffMat_interval_wt_le {r : ℕ} {s : Fin r → ZMod 2} (hs : IsInterval s) :
    vecWt (diffMat r *ᵥ s) ≤ 2 := by
  obtain ⟨a, b, hab⟩ := hs
  let S : Finset (Fin r) :=
    (if ha : a < r then {⟨a, ha⟩} else ∅) ∪ (if hb : b < r then {⟨b, hb⟩} else ∅)
  have hsub : (Finset.univ.filter fun i : Fin r => (diffMat r *ᵥ s) i ≠ 0) ⊆ S := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, diffMat_mulVec_apply] at hi
    by_cases heqa : i.val = a
    · have ha : a < r := by omega
      have : i = ⟨a, ha⟩ := Fin.ext heqa
      subst this; simp [S, ha]
    · by_cases heqb : i.val = b
      · have hb : b < r := by omega
        have : i = ⟨b, hb⟩ := Fin.ext heqb
        subst this; simp [S, hb]
      · exfalso
        by_cases hpos : 0 < i.val
        · simp only [dite_eq_left hpos] at hi
          have hiff : s i ≠ 0 ↔ s ⟨i.val - 1, by omega⟩ ≠ 0 := by
            rw [hab i, hab ⟨i.val - 1, by omega⟩]; dsimp; omega
          have heq : s i = s ⟨i.val - 1, by omega⟩ := by
            rcases zmod2_cases (s i) with h0 | h1 <;> rcases zmod2_cases (s ⟨i.val - 1, by omega⟩) with h0' | h1'
            · rw [h0, h0']
            · exfalso; have := hiff.mpr (by simp [h1']); simp [h0] at this
            · exfalso; have := hiff.mp (by simp [h1]); simp [h0'] at this
            · rw [h1, h1']
          exact hi (by rw [heq, zmod2_add_self])
        · simp only [dite_eq_right hpos, add_zero] at hi
          have := (hab i).mp hi
          omega
  calc vecWt (diffMat r *ᵥ s) ≤ S.card := Finset.card_le_card hsub
    _ ≤ (if ha : a < r then ({⟨a, ha⟩} : Finset (Fin r)) else ∅).card +
        (if hb : b < r then ({⟨b, hb⟩} : Finset (Fin r)) else ∅).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add <;> (split_ifs <;> simp)
    _ = 2 := rfl

lemma diffMat_union_intervals_wt_le {r p : ℕ} {s : Fin r → ZMod 2} (hs : IsUnionIntervals p s) :
    vecWt (diffMat r *ᵥ s) ≤ 2 * p := by
  obtain ⟨f, hf, hsum⟩ := hs
  have hrew : diffMat r *ᵥ s = fun i => ∑ k : Fin p, (diffMat r *ᵥ f k) i := by
    ext i
    have : s = ∑ k : Fin p, f k := funext fun j => by simpa using hsum j
    rw [this, Matrix.mulVec_sum, Finset.sum_apply]
  rw [hrew]
  calc vecWt (fun i => ∑ k : Fin p, (diffMat r *ᵥ f k) i)
      ≤ ∑ k : Fin p, vecWt (diffMat r *ᵥ f k) := vecWt_sum_le Finset.univ _
    _ ≤ 2 * (Finset.univ : Finset (Fin p)).card :=
        vecWt_le_mul_of_mem _ _ 2 (fun k _ => diffMat_interval_wt_le (hf k))
    _ = 2 * p := by simp

lemma queueDiffMat_mulVec_apply {q : ℕ} (mr : Fin q → ℕ)
    (s : (Σ r : Fin q, Fin (mr r)) → ZMod 2) (r : Fin q) (i : Fin (mr r)) :
    (queueDiffMat mr *ᵥ s) ⟨r, i⟩ = (diffMat (mr r) *ᵥ fun j => s ⟨r, j⟩) i := by
  simp only [mulVec, dotProduct, queueDiffMat, diffMat, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single r (fun r' _ hne => Finset.sum_eq_zero fun j _ => by simp [hne.symm]) (by simp)]
  simp

lemma queueDiffMat_union_intervals_wt_le {q p : ℕ} (mr : Fin q → ℕ)
    (s : (Σ r : Fin q, Fin (mr r)) → ZMod 2)
    (hs : ∀ r, IsUnionIntervals p (fun i => s ⟨r, i⟩)) :
    vecWt (queueDiffMat mr *ᵥ s) ≤ 2 * p * q := by
  unfold vecWt
  have heq : (Finset.univ.filter fun a : Σ r : Fin q, Fin (mr r) => (queueDiffMat mr *ᵥ s) a ≠ 0).card =
      ∑ r : Fin q, vecWt (diffMat (mr r) *ᵥ fun j => s ⟨r, j⟩) := by
    rw [show (Finset.univ.filter fun a : Σ r : Fin q, Fin (mr r) => (queueDiffMat mr *ᵥ s) a ≠ 0) =
        Finset.univ.sigma fun r : Fin q =>
          Finset.univ.filter fun i : Fin (mr r) => (diffMat (mr r) *ᵥ fun j => s ⟨r, j⟩) i ≠ 0 by
      ext ⟨r, i⟩; simp [queueDiffMat_mulVec_apply]]
    rw [Finset.card_sigma]; rfl
  rw [heq]
  calc ∑ r : Fin q, vecWt (diffMat (mr r) *ᵥ fun j => s ⟨r, j⟩)
      ≤ ∑ _r : Fin q, (2 * p) := Finset.sum_le_sum fun r _ => diffMat_union_intervals_wt_le (hs r)
    _ = q * (2 * p) := by simp
    _ = 2 * p * q := mul_comm _ _

lemma isInterval_of_convex {r : ℕ} (s : Fin r → ZMod 2)
    (hconv : ∀ i k j : Fin r, i ≤ k → k ≤ j → s i ≠ 0 → s j ≠ 0 → s k ≠ 0) :
    IsInterval s := by
  let S := Finset.univ.filter fun i : Fin r => s i ≠ 0
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    let b := S.max' hne
    refine ⟨a.val, b.val + 1, fun i => ⟨fun hi => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
    · have hiS : i ∈ S := by simp [S, hi]
      exact ⟨Finset.min'_le S i hiS, Nat.lt_succ_of_le (Finset.le_max' S i hiS)⟩
    · have ha : s a ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      have hb : s b ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      exact hconv a i b (by exact h1) (by exact Nat.le_of_lt_succ h2) ha hb
  · refine ⟨0, 0, fun i => ⟨fun hi => ?_, fun ⟨h1, h2⟩ => by omega⟩⟩
    exact absurd ⟨i, by simp [S, hi]⟩ hne

lemma incMat_prefix_ne_zero_iff {n : ℕ} (G : BipartiteGraph n) (t : ℕ) (e : G.E) :
    (G.incMat *ᵥ prefixVec t) e ≠ 0 ↔ (G.leftEnd e).val < t ∧ t ≤ (G.rightEnd e).val := by
  have hlt := G.lt_ends e
  have hne : G.leftEnd e ≠ G.rightEnd e := ne_of_lt hlt
  have heq : (G.incMat *ᵥ prefixVec t) e = prefixVec t (G.leftEnd e) + prefixVec t (G.rightEnd e) := by
    simp only [mulVec, dotProduct, BipartiteGraph.incMat, Matrix.of_apply]
    have hsub : (∑ v : Fin (2 * n), (if v = G.leftEnd e ∨ v = G.rightEnd e then (1 : ZMod 2) else 0) * prefixVec t v) =
        ∑ v ∈ ({G.leftEnd e, G.rightEnd e} : Finset (Fin (2 * n))),
          (if v = G.leftEnd e ∨ v = G.rightEnd e then (1 : ZMod 2) else 0) * prefixVec t v := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
    rw [hsub, Finset.sum_pair hne]; simp
  rw [heq]; unfold prefixVec
  by_cases h1 : (G.leftEnd e).val < t <;> by_cases h2 : (G.rightEnd e).val < t
  · simp [h1, h2, zmod2_add_self, show ¬t ≤ (G.rightEnd e).val by omega]
  · simp [h1, h2, show t ≤ (G.rightEnd e).val by omega]
  · exfalso; omega
  · simp [h1, h2]

/-- **Lemma 10 (Cuts of a queue layout are intervals).** -/
theorem queue_prefix_cut_is_interval {n q : ℕ} {mr : Fin q → ℕ}
    (G : BipartiteGraph n) (QL : QueueLayout G q mr) (t : ℕ) (r : Fin q) :
    IsInterval (fun i => (QL.ordInc *ᵥ prefixVec t) ⟨r, i⟩) := by
  refine isInterval_of_convex _ fun i k j hik hkj hi hj => ?_
  have hrow : ∀ x : Fin (mr r), (QL.ordInc *ᵥ prefixVec t) ⟨r, x⟩ =
      (G.incMat *ᵥ prefixVec t) (QL.eIdx ⟨r, x⟩) := fun x => by
    simp [QueueLayout.ordInc, mulVec, dotProduct]
  rw [hrow] at hi hj ⊢
  rw [incMat_prefix_ne_zero_iff] at hi hj ⊢
  rcases eq_or_lt_of_le hik with rfl | hlt_ik
  · exact hi
  · rcases eq_or_lt_of_le hkj with rfl | hlt_kj
    · exact hj
    · have hlex1 := QL.lex r i k hlt_ik
      have hlex2 := QL.lex r k j hlt_kj
      have hak : (G.leftEnd (QL.eIdx ⟨r, k⟩)).val < t := by
        rcases hlex2 with h | ⟨h, _⟩ <;> omega
      refine ⟨hak, ?_⟩
      by_contra hbk
      push Not at hbk
      rcases hlex1 with hlt_a | ⟨heq_a, hle_b⟩
      · exact QL.no_nest r i k ⟨hlt_a, by omega⟩
      · omega

/-- **Theorem 8 & Lemma 10 (Queue Differentiators and Prefix Cuts).** -/
theorem queue_differentiator_proof {q w c p : ℕ} {mr : Fin q → ℕ} {V : Type} [Fintype V]
    (H : Matrix (Σ r : Fin q, Fin (mr r)) V (ZMod 2)) (hw : rowWtLe H w) (hc : colWtLe H c) :
    queueDiffMat mr * queueAccumMat mr = 1 ∧ queueAccumMat mr * queueDiffMat mr = 1 ∧
    rowWtLe (queueDiffMat mr) 2 ∧ colWtLe (queueDiffMat mr) 2 ∧
    rowWtLe (queueDiffMat mr * H) (2 * w) ∧ colWtLe (queueDiffMat mr * H) (2 * c) ∧
    (∀ s, (∀ r, IsUnionIntervals p (fun i => s ⟨r, i⟩)) →
      vecWt (queueDiffMat mr *ᵥ s) ≤ 2 * p * q) ∧
    (∀ {n : ℕ} (G : BipartiteGraph n) (QL : QueueLayout G q mr) (t : ℕ) (r : Fin q),
      IsInterval (fun i => (QL.ordInc *ᵥ prefixVec t) ⟨r, i⟩)) := by
  classical
  have hrm := queueDiffMat_rowWtLe mr
  have hcm := queueDiffMat_colWtLe mr
  exact ⟨queueDiffMat_mul_accum mr, queueAccumMat_mul_diff mr, hrm, hcm,
    rowWtLe_mul _ _ 2 w hrm hw, colWtLe_mul _ _ 2 c hcm hc,
    queueDiffMat_union_intervals_wt_le mr,
    fun G QL t r => queue_prefix_cut_is_interval G QL t r⟩

end QLDPCEnergyBarrier
end
