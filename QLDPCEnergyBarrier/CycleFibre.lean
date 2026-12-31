module

public import QLDPCEnergyBarrier.ChainMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
set_option autoImplicit false

/-!
# Cycle-Fibre Bundle Codes (Lemmas 19–21, Theorem 22, Lemma 23, Corollary 24)
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

/-! ## Cycle Graph `C_L` (`L ≥ 3`): Kernel, Image, Arc Sliding, and Sweeps -/
lemma cycBdry_mulVec_apply {L : ℕ} [NeZero L] (hL : 3 ≤ L) (w : ZMod L → ZMod 2) (f : ZMod L) :
    (cycBdry L *ᵥ w) f = w f + w (f - 1) := by
  have hne : f ≠ f - 1 := by
    intro h
    have h1 : (1 : ZMod L) = 0 := by
      have h0 : f - (f - 1) = 0 := sub_eq_zero.mpr h
      simpa using h0
    have hd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by rw [Nat.cast_one]; exact h1)
    have := Nat.le_of_dvd (by omega) hd; omega
  simp only [mulVec, dotProduct, cycBdry, Matrix.of_apply]
  have hsub : (∑ g : ZMod L, (if f = g ∨ f = g + 1 then (1 : ZMod 2) else 0) * w g) =
      ∑ g ∈ ({f, f - 1} : Finset (ZMod L)),
        (if f = g ∨ f = g + 1 then (1 : ZMod 2) else 0) * w g := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    have h1 : f ≠ g := Ne.symm hg.1
    have h2 : f ≠ g + 1 := fun h => hg.2 (by rw [h]; ring)
    simp [h1, h2]
  rw [hsub, Finset.sum_pair hne]
  have hcond : f = f - 1 + 1 := by ring
  rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr hcond), one_mul, one_mul]

lemma cycBdry_single_apply {L : ℕ} [NeZero L] (hL : 3 ≤ L) (g : ZMod L) :
    cycBdry L *ᵥ Pi.single g 1 = Pi.single g 1 + Pi.single (g + 1) 1 := by
  ext f; rw [cycBdry_mulVec_apply hL]
  simp only [Pi.add_apply, Pi.single_apply]
  have : f - 1 = g ↔ f = g + 1 := ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  simp [this]

lemma cycBdry_ker_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L) (w : ZMod L → ZMod 2) :
    cycBdry L *ᵥ w = 0 ↔ w = 0 ∨ w = fun _ => 1 := by
  constructor
  · intro hw
    have hstep : ∀ f : ZMod L, w f = w (f - 1) := fun f =>
      (zmod2_add_eq_zero_iff _ _).mp (by rw [← cycBdry_mulVec_apply hL w f]; exact congrFun hw f)
    have hconst : ∀ k : ℕ, w (k : ZMod L) = w 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have h := hstep ((k + 1 : ℕ) : ZMod L)
        push_cast at h
        simpa [ih] using h
    have hall : ∀ f : ZMod L, w f = w 0 := fun f => by
      have hf : (f.val : ZMod L) = f := ZMod.natCast_zmod_val f
      rw [← hf]; exact hconst f.val
    rcases zmod2_cases (w 0) with h0 | h1
    · left; ext f; rw [hall f, h0]; rfl
    · right; ext f; rw [hall f, h1]
  · rintro (rfl | rfl)
    · exact Matrix.mulVec_zero _
    · ext f; rw [cycBdry_mulVec_apply hL]; exact zmod2_add_self 1

lemma cycBdry_sum_zero {L : ℕ} [NeZero L] (hL : 3 ≤ L) (w : ZMod L → ZMod 2) :
    ∑ f : ZMod L, (cycBdry L *ᵥ w) f = 0 := by
  simp_rw [cycBdry_mulVec_apply hL, Finset.sum_add_distrib]
  have hshift : ∑ f : ZMod L, w (f - 1) = ∑ f : ZMod L, w f :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) w
  rw [hshift, zmod2_add_self]

lemma cycBdry_mem_range_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L) (v : ZMod L → ZMod 2) :
    (∃ w : ZMod L → ZMod 2, cycBdry L *ᵥ w = v) ↔ ∑ f : ZMod L, v f = 0 := by
  constructor
  · rintro ⟨w, rfl⟩; exact cycBdry_sum_zero hL w
  · intro hsum
    let w : ZMod L → ZMod 2 := fun f => ∑ j ∈ Finset.range (f.val + 1), v (j : ZMod L)
    refine ⟨w, funext fun f => ?_⟩
    rw [cycBdry_mulVec_apply hL]
    by_cases hf0 : f.val = 0
    · have hf : f = 0 := by rw [← ZMod.natCast_zmod_val f, hf0]; simp
      subst hf
      have hm1 : ((-1 : ZMod L)).val = L - 1 := by
        have h : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by omega : 1 ≤ L), ZMod.natCast_self, zero_sub]; simp
        rw [h, ZMod.val_natCast_of_lt (by omega)]
      have hw0 : w 0 = v 0 := by simp [w]
      have hwm1 : w (0 - 1) = ∑ j ∈ Finset.range L, v (j : ZMod L) := by
        simp [w, hm1, show L - 1 + 1 = L by omega]
      have hall : ∑ j ∈ Finset.range L, v (j : ZMod L) = ∑ x : ZMod L, v x := by
        refine Finset.sum_bij (fun j _ => (j : ZMod L)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a ha b hb heq
          simp only [Finset.mem_range] at ha hb
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
        · intro x _; exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
      rw [hw0, hwm1, hall, hsum, add_zero]
    · have hpos : 0 < f.val := Nat.pos_of_ne_zero hf0
      have hm1 : (f - 1).val = f.val - 1 := by
        have h1 : f - 1 = ((f.val - 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by omega : 1 ≤ f.val), ZMod.natCast_zmod_val]; simp
        rw [h1, ZMod.val_natCast_of_lt (by have := f.val_lt; omega)]
      have hwf : w f = v f + w (f - 1) := by
        have hstep := Finset.sum_range_succ (fun j => v (j : ZMod L)) f.val
        have h1 : w f = ∑ j ∈ Finset.range (f.val + 1), v (j : ZMod L) := rfl
        have h2 : w (f - 1) = ∑ j ∈ Finset.range f.val, v (j : ZMod L) := by
          dsimp [w]; rw [hm1, show f.val - 1 + 1 = f.val by omega]
        rw [h1, h2, hstep, ZMod.natCast_zmod_val, add_comm]
      rw [hwf, add_assoc, zmod2_add_self, add_zero]

/-- **Arc sliding on `C_L`:** any syndrome `s` with `|s| ≥ 2` can be reduced to `|s'| ≤ 1` by
    a list of edge flips while keeping intermediate syndrome weight `≤ |s|`. -/
lemma cycBdry_arc_slide {L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : ZMod L → ZMod 2) :
    ∃ (w : ZMod L → ZMod 2) (p : List (ZMod L → ZMod 2)),
      IsFlipPath 0 w p ∧
      (∀ u ∈ p, vecWt (s + cycBdry L *ᵥ u) ≤ vecWt s) ∧
      vecWt (s + cycBdry L *ᵥ w) ≤ 1 := by
  suffices hstep : ∀ (s : ZMod L → ZMod 2), 2 ≤ vecWt s →
      ∃ (w : ZMod L → ZMod 2) (p : List (ZMod L → ZMod 2)),
        IsFlipPath 0 w p ∧
        (∀ u ∈ p, vecWt (s + cycBdry L *ᵥ u) ≤ vecWt s) ∧
        vecWt (s + cycBdry L *ᵥ w) + 2 = vecWt s by
    suffices hrec : ∀ (k : ℕ) (s : ZMod L → ZMod 2), vecWt s = k →
        ∃ (w : ZMod L → ZMod 2) (p : List (ZMod L → ZMod 2)),
          IsFlipPath 0 w p ∧
          (∀ u ∈ p, vecWt (s + cycBdry L *ᵥ u) ≤ vecWt s) ∧
          vecWt (s + cycBdry L *ᵥ w) ≤ 1 from hrec (vecWt s) s rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s hk
      by_cases hle : vecWt s ≤ 1
      · exact ⟨0, [0], isFlipPath_refl 0, by simp [Matrix.mulVec_zero], by simpa [Matrix.mulVec_zero] using hle⟩
      · obtain ⟨w₁, p₁, hp₁, hpk₁, hdec⟩ := hstep s (by omega)
        let s₁ := s + cycBdry L *ᵥ w₁
        have hlt : vecWt s₁ < k := by
          have : vecWt s₁ + 2 = vecWt s := hdec
          omega
        obtain ⟨w₂, p₂, hp₂, hpk₂, hfin⟩ := ih (vecWt s₁) hlt s₁ rfl
        have hp₂' : IsFlipPath w₁ (w₁ + w₂) (p₂.map (w₁ + ·)) := by
          simpa [add_zero] using isFlipPath_map_add w₁ hp₂
        refine ⟨w₁ + w₂, p₁ ++ (p₂.map (w₁ + ·)).tail, isFlipPath_append hp₁ hp₂', fun u hu => ?_, ?_⟩
        · rcases List.mem_append.mp hu with h1 | h2
          · exact hpk₁ u h1
          · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail h2)
            have hrew : s + cycBdry L *ᵥ (w₁ + u') = s₁ + cycBdry L *ᵥ u' := by
              rw [Matrix.mulVec_add]; ext i; simp [s₁, add_assoc]
            rw [hrew]; exact le_trans (hpk₂ u' hu') (by omega)
        · have hrew : s + cycBdry L *ᵥ (w₁ + w₂) = s₁ + cycBdry L *ᵥ w₂ := by
            rw [Matrix.mulVec_add]; ext i; simp [s₁, add_assoc]
          rwa [hrew]
  intro s hs
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < vecWt s by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hx
  have hex_k : ∃ k : ℕ, 1 ≤ k ∧ k < L ∧ s (x + (k : ZMod L)) = 1 := by
    have hgt1 : 1 < (Finset.univ.filter fun y : ZMod L => s y ≠ 0).card := by change 1 < vecWt s; omega
    obtain ⟨y, hy, hyne⟩ := Finset.exists_mem_ne hgt1 x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hy
    refine ⟨(y - x).val, ?_, (y - x).val_lt, ?_⟩
    · have hne0 : y - x ≠ 0 := sub_ne_zero.mpr hyne
      exact Nat.pos_of_ne_zero fun h => hne0 (by rw [← ZMod.natCast_zmod_val (y - x), h]; simp)
    · rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hy
  let k₀ := Nat.find hex_k
  have hk₀ := Nat.find_spec hex_k
  have hk₀_min : ∀ j : ℕ, 1 ≤ j → j < k₀ → s (x + (j : ZMod L)) = 0 := fun j hj1 hjk => by
    rcases zmod2_cases (s (x + (j : ZMod L))) with h0 | h1
    · exact h0
    · exact absurd ⟨hj1, lt_trans hjk hk₀.2.1, h1⟩ (Nat.find_min hex_k hjk)
  let arcVec (j : ℕ) : ZMod L → ZMod 2 := fun g =>
    if (g - x).val < j then 1 else 0
  have harc_bdry : ∀ j : ℕ, 1 ≤ j → j ≤ k₀ →
      cycBdry L *ᵥ arcVec j = Pi.single x 1 + Pi.single (x + (j : ZMod L)) 1 := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ m ih =>
      have hdiff : arcVec (m + 1) = arcVec m + Pi.single (x + (m : ZMod L)) 1 := by
        ext g; simp only [arcVec, Pi.add_apply, Pi.single_apply]
        by_cases hg : g = x + (m : ZMod L)
        · subst hg
          have hval : (x + (m : ZMod L) - x).val = m := by
            rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (show m < L by omega)]
          rw [hval]
          simp
        · have hne : (g - x).val ≠ m := fun h => hg (by
            have : (g - x) = (m : ZMod L) := by rw [← ZMod.natCast_zmod_val (g - x), h]
            rw [← this]; ring)
          simp only [ite_eq_right hg, add_zero]
          by_cases hlt : (g - x).val < m
          · simp [hlt, show (g - x).val < m + 1 by omega]
          · simp [hlt, show ¬(g - x).val < m + 1 by omega]
      rw [hdiff, Matrix.mulVec_add, cycBdry_single_apply hL]
      by_cases hm0 : m = 0
      · subst hm0
        have harc0 : arcVec 0 = 0 := by ext g; simp [arcVec]
        simp [harc0, Matrix.mulVec_zero]
      · rw [ih (by omega) (by omega)]
        ext f; simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]
        have hadd : x + (m : ZMod L) + 1 = x + ((m : ZMod L) + 1) := add_assoc _ _ _
        rw [hadd]
        set a := (Pi.single x (1 : ZMod 2) : ZMod L → ZMod 2) f
        set b := (Pi.single (x + (m : ZMod L)) (1 : ZMod 2) : ZMod L → ZMod 2) f
        set c := (Pi.single (x + ((m : ZMod L) + 1)) (1 : ZMod 2) : ZMod L → ZMod 2) f
        calc (a + b) + (b + c) = a + (b + b) + c := by ring
          _ = a + c := by simp [zmod2_add_self]
  let p : List (ZMod L → ZMod 2) := (List.range (k₀ + 1)).map arcVec
  have hp : IsFlipPath 0 (arcVec k₀) p := by
    have hch : ∀ m : ℕ, m ≤ k₀ →
        ((List.range (m + 1)).map arcVec).IsChain (fun a b => vecWt (a + b) = 1) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [List.range_succ, List.map_append, List.map_singleton]
        refine List.IsChain.append (ih (by omega)) (List.isChain_singleton _) fun a ha b hb => ?_
        have hgl : ((List.range (j + 1)).map arcVec).getLast? = some (arcVec j) := by
          rw [List.getLast?_map, List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
        rw [hgl] at ha
        have ha' : a = arcVec j := Option.some.inj (Option.mem_def.mp ha).symm
        have hb' : b = arcVec (j + 1) := Option.some.inj (Option.mem_def.mp hb).symm
        subst ha'; subst hb'
        have hstep : arcVec j + arcVec (j + 1) = (Pi.single (x + (j : ZMod L)) (1 : ZMod 2) : ZMod L → ZMod 2) := by
          ext g; simp only [arcVec, Pi.add_apply, Pi.single_apply]
          by_cases hg : g = x + (j : ZMod L)
          · subst g
            have hval : (x + (j : ZMod L) - x).val = j := by
              rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (show j < L by omega)]
            rw [hval]
            simp
          · have hne : (g - x).val ≠ j := fun h => hg (by
              have : (g - x) = (j : ZMod L) := by rw [← ZMod.natCast_zmod_val (g - x), h]
              rw [← this]; ring)
            rw [ite_eq_right hg]
            by_cases hlt : (g - x).val < j
            · simp [hlt, show (g - x).val < j + 1 by omega, zmod2_add_self]
            · simp [hlt, show ¬(g - x).val < j + 1 by omega]
        rw [hstep, vecWt_single]
    refine ⟨?_, ?_, hch k₀ le_rfl⟩
    · simp only [p, List.head?_map, List.range_succ_eq_map, List.head?_cons, Option.map_some]
      exact congrArg some (funext fun g => by simp [arcVec])
    · simp only [p, List.getLast?_map, List.range_succ,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.map_some]
  refine ⟨arcVec k₀, p, hp, fun u hu => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    simp only [List.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; have : arcVec 0 = 0 := funext fun g => by simp [arcVec]
      rw [this, Matrix.mulVec_zero, add_zero]
    · rw [harc_bdry j (by omega) (by omega)]
      by_cases hjk : j = k₀
      · subst j
        have hne_xy : x ≠ x + (k₀ : ZMod L) := fun h => by
          have h0 : (k₀ : ZMod L) = 0 := by have h' := sub_eq_zero.mpr h.symm; simpa using h'
          have hd := (ZMod.natCast_eq_zero_iff k₀ L).mp h0
          have := Nat.le_of_dvd (by omega) hd; omega
        have hsub : (Finset.univ.filter fun f =>
            (s + ((Pi.single x (1 : ZMod 2) : ZMod L → ZMod 2) +
              (Pi.single (x + (k₀ : ZMod L)) (1 : ZMod 2) : ZMod L → ZMod 2))) f ≠ 0) ⊆
            Finset.univ.filter fun f => s f ≠ 0 := by
          intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hf ⊢
          by_cases hfx : f = x
          · subst f; simp [hx, Pi.single_eq_of_ne hne_xy, zmod2_add_self] at hf
          · by_cases hfy : f = x + (k₀ : ZMod L)
            · subst f
              rw [Pi.single_eq_of_ne hfx, Pi.single_eq_same, hk₀.2.2, zero_add, zmod2_add_self] at hf
              exact False.elim (hf rfl)
            · simpa [Pi.single_eq_of_ne hfx, Pi.single_eq_of_ne hfy] using hf
        exact Finset.card_le_card hsub
      · have hzero := hk₀_min j (by omega) (by omega)
        have hne_xj : x ≠ x + (j : ZMod L) := fun h => by
          have h0 : (j : ZMod L) = 0 := by have h' := sub_eq_zero.mpr h.symm; simpa using h'
          have hd := (ZMod.natCast_eq_zero_iff j L).mp h0
          have := Nat.le_of_dvd (by omega) hd; omega
        let S_s := Finset.univ.filter fun f : ZMod L => s f ≠ 0
        have hsub : (Finset.univ.filter fun f =>
            (s + ((Pi.single x (1 : ZMod 2) : ZMod L → ZMod 2) +
              (Pi.single (x + (j : ZMod L)) (1 : ZMod 2) : ZMod L → ZMod 2))) f ≠ 0) ⊆
            insert (x + (j : ZMod L)) (S_s.erase x) := by
          intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hf
          by_cases hfx : f = x
          · subst f; simp [hx, Pi.single_eq_of_ne hne_xj, zmod2_add_self] at hf
          · by_cases hfy : f = x + (j : ZMod L)
            · subst f; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfx, ?_⟩)
              simp only [S_s, Finset.mem_filter, Finset.mem_univ, true_and]
              simpa [Pi.single_eq_of_ne hfx, Pi.single_eq_of_ne hfy] using hf
        have hx_in : x ∈ S_s := by simp [S_s, hx]
        have hle1 : vecWt (s + (Pi.single x 1 + Pi.single (x + (j : ZMod L)) 1)) ≤
            (insert (x + (j : ZMod L)) (S_s.erase x)).card := Finset.card_le_card hsub
        have hle2 : (insert (x + (j : ZMod L)) (S_s.erase x)).card ≤ (S_s.erase x).card + 1 :=
          Finset.card_insert_le _ _
        have hle3 : (S_s.erase x).card + 1 = S_s.card := Finset.card_erase_add_one hx_in
        calc vecWt (s + (Pi.single x 1 + Pi.single (x + (j : ZMod L)) 1))
            ≤ (insert (x + (j : ZMod L)) (S_s.erase x)).card := hle1
          _ ≤ (S_s.erase x).card + 1 := hle2
          _ = S_s.card := hle3
  · rw [harc_bdry k₀ hk₀.1 le_rfl]
    have hne : x ≠ x + (k₀ : ZMod L) := fun h => by
      have h0 : (k₀ : ZMod L) = 0 := by have := congrArg (· - x) h; simpa using this.symm
      have hd := (ZMod.natCast_eq_zero_iff k₀ L).mp h0
      have := Nat.le_of_dvd (by omega) hd; omega
    have hx_in : x ∈ Finset.univ.filter fun f => s f ≠ 0 := by simp [hx]
    have hy_in : x + (k₀ : ZMod L) ∈ (Finset.univ.filter fun f => s f ≠ 0).erase x :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk₀.2.2]; exact one_ne_zero⟩⟩
    have heq : (Finset.univ.filter fun f =>
        (s + ((Pi.single x (1 : ZMod 2) : ZMod L → ZMod 2) +
          (Pi.single (x + (k₀ : ZMod L)) (1 : ZMod 2) : ZMod L → ZMod 2))) f ≠ 0) =
        ((Finset.univ.filter fun f => s f ≠ 0).erase x).erase (x + (k₀ : ZMod L)) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.add_apply]
      by_cases hfx : f = x
      · subst hfx
        rw [hx, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero, zmod2_add_self]
        simp
      · by_cases hfy : f = x + (k₀ : ZMod L)
        · subst hfy
          rw [hk₀.2.2, Pi.single_eq_of_ne hfx, Pi.single_eq_same, zero_add, zmod2_add_self]
          simp
        · rw [Pi.single_eq_of_ne hfx, Pi.single_eq_of_ne hfy, add_zero, add_zero]
          simp [hfx, hfy]
    unfold vecWt; rw [heq]
    have h1 := Finset.card_erase_add_one hy_in
    have h2 := Finset.card_erase_add_one hx_in
    omega

/-- Sweep the entire cycle `C_L` in order `0, 1, ..., L - 1`, keeping boundary weight `≤ 2`. -/
lemma cycBdry_sweep_full {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ p : List (ZMod L → ZMod 2), IsFlipPath 0 (fun _ => 1) p ∧
      ∀ u ∈ p, vecWt (cycBdry L *ᵥ u) ≤ 2 := by
  let pref (j : ℕ) : ZMod L → ZMod 2 := fun g => if g.val < j then 1 else 0
  let p : List (ZMod L → ZMod 2) := (List.range (L + 1)).map pref
  have hch : ∀ m : ℕ, m ≤ L → ((List.range (m + 1)).map pref).IsChain (fun a b => vecWt (a + b) = 1) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine List.IsChain.append (ih (by omega)) (List.isChain_singleton _) fun a ha b hb => ?_
      have hgl : ((List.range (j + 1)).map pref).getLast? = some (pref j) := by
        rw [List.getLast?_map, List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
      rw [hgl] at ha
      have ha' : a = pref j := Option.some.inj (Option.mem_def.mp ha).symm
      have hb' : b = pref (j + 1) := Option.some.inj (Option.mem_def.mp hb).symm
      subst ha'; subst hb'
      have hstep : pref j + pref (j + 1) = (Pi.single (j : ZMod L) (1 : ZMod 2) : ZMod L → ZMod 2) := by
        ext g; simp only [pref, Pi.add_apply, Pi.single_apply]
        by_cases hg : g = (j : ZMod L)
        · subst g; simp [ZMod.val_natCast_of_lt (show j < L by omega)]
        · have hne : g.val ≠ j := fun h => hg (by rw [← ZMod.natCast_zmod_val g, h])
          rw [ite_eq_right hg]
          by_cases hlt : g.val < j
          · simp [hlt, show g.val < j + 1 by omega, zmod2_add_self]
          · simp [hlt, show ¬g.val < j + 1 by omega]
      rw [hstep, vecWt_single]
  have hp : IsFlipPath 0 (fun _ => 1) p := by
    refine ⟨?_, ?_, hch L le_rfl⟩
    · simp only [p, List.head?_map, List.range_succ_eq_map, List.head?_cons, Option.map_some]
      exact congrArg some (funext fun g => by simp [pref])
    · simp only [p, List.getLast?_map, List.range_succ,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.map_some]
      exact congrArg some (funext fun g => by simp [pref, ZMod.val_lt g])
  refine ⟨p, hp, fun u hu => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
  simp only [List.mem_range] at hj
  have hsub : (Finset.univ.filter fun f : ZMod L => (cycBdry L *ᵥ pref j) f ≠ 0) ⊆ {0, (j : ZMod L)} := by
    intro f hf; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycBdry_mulVec_apply hL, pref] at hf
    by_cases hf0 : f = 0
    · simp [hf0]
    · by_cases hfj : f = (j : ZMod L)
      · simp [hfj]
      · exfalso
        have hpos : 0 < f.val := Nat.pos_of_ne_zero fun h => hf0 (by rw [← ZMod.natCast_zmod_val f, h]; simp)
        have hne_j : f.val ≠ j := fun h => hfj (by rw [← ZMod.natCast_zmod_val f, h])
        have hm1 : (f - 1).val = f.val - 1 := by
          have h1 : f - 1 = ((f.val - 1 : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by omega : 1 ≤ f.val), ZMod.natCast_zmod_val]; simp
          rw [h1, ZMod.val_natCast_of_lt (by have := f.val_lt; omega)]
        rw [hm1] at hf
        by_cases hlt : f.val < j
        · simp [hlt, show f.val - 1 < j by omega, zmod2_add_self] at hf
        · simp [hlt, show ¬f.val - 1 < j by omega] at hf
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _ |>.trans (by simp))

/-! ## Bundle Matrix Identities, Dual Bundle, and Lemmas 19–21 -/
lemma bundle_HX_mul_HZ_T_zero (T : TannerBase) (L : ℕ) [NeZero L] (twist : T.KE → CycleAut L) :
    bundleHX T L twist * (bundleHZ T L twist)ᵀ = 0 := by
  ext ⟨c, f⟩ ⟨b, g⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bundleHX, bundleHZ, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.zero_apply]
  have h1 : (∑ b' : T.B1, ∑ f' : ZMod L,
      ((Finset.univ.filter fun κ : T.KE => T.src κ = b' ∧ T.dst κ = c ∧ (twist κ).vMap f' = f).card : ZMod 2) *
      (if b = b' then cycBdry L f' g else 0)) =
      ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c),
        cycBdry L ((twist κ).vMap.symm f) g := by
    rw [Finset.sum_eq_single b (fun b' _ hne => Finset.sum_eq_zero fun f' _ => by simp [hne.symm]) (by simp)]
    simp only [ite_true]
    have hcard : ∀ f' : ZMod L,
        ((Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c ∧ (twist κ).vMap f' = f).card : ZMod 2) =
        ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c),
          if (twist κ).vMap f' = f then (1 : ZMod 2) else 0 := fun f' => by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.filter_filter]
      congr 2; ext κ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    simp_rw [hcard, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_eq_single ((twist κ).vMap.symm f) (fun f' _ hne => by
      have : (twist κ).vMap f' ≠ f := fun h => hne (by rw [← h]; simp)
      simp [this]) (by simp)]
    simp
  have h2 : (∑ c' : T.B0, ∑ g' : ZMod L,
      (if c = c' then cycBdry L f g' else 0) *
      ((Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c' ∧ (twist κ).eMap g = g').card : ZMod 2)) =
      ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c),
        cycBdry L f ((twist κ).eMap g) := by
    rw [Finset.sum_eq_single c (fun c' _ hne => Finset.sum_eq_zero fun g' _ => by simp [hne.symm]) (by simp)]
    simp only [ite_true]
    have hcard : ∀ g' : ZMod L,
        ((Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c ∧ (twist κ).eMap g = g').card : ZMod 2) =
        ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c),
          if (twist κ).eMap g = g' then (1 : ZMod 2) else 0 := fun g' => by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.filter_filter]
      congr 2; ext κ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_eq_single ((twist κ).eMap g) (fun g' _ hne => by simp [hne.symm]) (by simp)]
    simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun κ _ => ?_
  have hc := (twist κ).comm ((twist κ).vMap.symm f) g
  simp only [Equiv.apply_symm_apply] at hc
  rw [hc, zmod2_add_self]

/-- Base Tanner graph transpose (swapping bits `B1` and checks `B0`). -/
abbrev TannerBase.dual (T : TannerBase) : TannerBase where
  B1 := T.B0; B0 := T.B1; KE := T.KE
  instFintypeB1 := T.instFintypeB0; instFintypeB0 := T.instFintypeB1; instFintypeKE := T.instFintypeKE
  instDecidableEqB1 := T.instDecidableEqB0; instDecidableEqB0 := T.instDecidableEqB1
  src := T.dst; dst := T.src; cB := T.rB; rB := T.cB
  bit_deg_le := T.chk_deg_le; chk_deg_le := T.bit_deg_le

lemma cycBdry_neg (L : ℕ) (f g : ZMod L) : cycBdry L (-g) (-f) = cycBdry L f g := by
  simp only [cycBdry, Matrix.of_apply]
  have h1 : (-g = -f) ↔ (f = g) := by constructor <;> intro h <;> [exact (neg_inj.mp h).symm; exact congrArg Neg.neg h.symm]
  have h2 : (-g = -f + 1) ↔ (f = g + 1) := by
    constructor <;> intro h
    · have := congrArg (fun x => x + f + g) h; simpa [add_comm, add_left_comm] using this
    · rw [h]; ring
  simp [h1, h2]

/-- Dual cycle automorphism realizing the X-sector as a cycle-fibre bundle over `T.dual`. -/
abbrev CycleAut.dual {L : ℕ} (φ : CycleAut L) : CycleAut L where
  vMap := Equiv.neg (ZMod L) |>.trans (φ.eMap.symm.trans (Equiv.neg (ZMod L)))
  eMap := Equiv.neg (ZMod L) |>.trans (φ.vMap.symm.trans (Equiv.neg (ZMod L)))
  comm := fun f g => by
    simp only [Equiv.trans_apply, Equiv.neg_apply]
    rw [cycBdry_neg]
    have h := φ.comm (φ.vMap.symm (-g)) (φ.eMap.symm (-f))
    simp only [Equiv.apply_symm_apply] at h
    rw [← h, cycBdry_neg]

lemma bundle_dual_reindex_eq (T : TannerBase) (L : ℕ) [NeZero L] (twist : T.KE → CycleAut L) :
    let eQ : ((T.B0 × ZMod L) ⊕ (T.B1 × ZMod L)) ≃ ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) :=
      { toFun := fun | Sum.inl (c, g) => Sum.inr (c, -g) | Sum.inr (b, f) => Sum.inl (b, -f)
        invFun := fun | Sum.inl (b, f) => Sum.inr (b, -f) | Sum.inr (c, g) => Sum.inl (c, -g)
        left_inv := fun | Sum.inl (c, g) => by simp | Sum.inr (b, f) => by simp
        right_inv := fun | Sum.inl (b, f) => by simp | Sum.inr (c, g) => by simp }
    let eX : (T.B1 × ZMod L) ≃ (T.B1 × ZMod L) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
    let eZ : (T.B0 × ZMod L) ≃ (T.B0 × ZMod L) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
    T.dual.checkMat = T.checkMatᵀ ∧
    (∀ r c, bundleHX T.dual L (fun κ => (twist κ).dual) r c = bundleHZ T L twist (eX r) (eQ c)) ∧
    (∀ r c, bundleHZ T.dual L (fun κ => (twist κ).dual) r c = bundleHX T L twist (eZ r) (eQ c)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext b c
    dsimp only [TannerBase.dual, TannerBase.checkMat, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.card_filter, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun κ _ => ?_
    exact if_congr and_comm rfl rfl
  · rintro ⟨b, g⟩ (⟨c, g'⟩ | ⟨b', f⟩)
    · dsimp only [bundleHX, bundleHZ, Matrix.of_apply, Equiv.coe_fn_mk,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply]
      rw [Finset.card_filter, Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun κ _ => ?_
      dsimp only [TannerBase.dual, CycleAut.dual, Equiv.trans_apply, Equiv.neg_apply]
      have heq : -((twist κ).eMap.symm (-g')) = g ↔ (twist κ).eMap (-g) = -g' := by
        constructor
        · intro h; have := congrArg (fun x => (twist κ).eMap (-x)) h; simpa using this.symm
        · intro h; have := congrArg (fun x => -(twist κ).eMap.symm x) h; simpa using this.symm
      exact if_congr (by simp only [Equiv.neg_apply, Equiv.prodCongr_apply]; rw [heq]; tauto) rfl rfl
    · change (if b = b' then cycBdry L g f else 0) = if b = b' then cycBdry L (-f) (-g) else 0
      by_cases hbb : b = b'
      · subst hbb; simp only [ite_true]; exact (cycBdry_neg L g f).symm
      · simp only [ite_eq_right hbb]
  · rintro ⟨c, f⟩ (⟨c', g⟩ | ⟨b, f'⟩)
    · change (if c = c' then cycBdry L g f else 0) = if c = c' then cycBdry L (-f) (-g) else 0
      by_cases hcc : c = c'
      · subst hcc; simp only [ite_true]; exact (cycBdry_neg L g f).symm
      · simp only [ite_eq_right hcc]
    · dsimp only [bundleHX, bundleHZ, Matrix.of_apply, Equiv.coe_fn_mk,
        Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply]
      rw [Finset.card_filter, Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun κ _ => ?_
      dsimp only [TannerBase.dual, CycleAut.dual, Equiv.trans_apply, Equiv.neg_apply]
      have heq : -((twist κ).vMap.symm (-f)) = f' ↔ (twist κ).vMap (-f') = -f := by
        constructor
        · intro h; have := congrArg (fun x => (twist κ).vMap (-x)) h; simpa using this.symm
        · intro h; have := congrArg (fun x => -(twist κ).vMap.symm x) h; simpa using this.symm
      exact if_congr (by simp only [Equiv.neg_apply, Equiv.prodCongr_apply]; rw [heq]; tauto) rfl rfl

lemma bundle_syndrome_apply (T : TannerBase) (L : ℕ) [NeZero L] (twist : T.KE → CycleAut L)
    (z : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2) (c : T.B0) (f : ZMod L) :
    (bundleHX T L twist *ᵥ z) (c, f) =
      (∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
        z (Sum.inl (T.src κ, (twist κ).vMap.symm f))) +
      (cycBdry L *ᵥ fun g => z (Sum.inr (c, g))) f := by
  simp only [mulVec, dotProduct, bundleHX, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · have hcard : ∀ (b : T.B1) (f' : ZMod L),
        ((Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c ∧ (twist κ).vMap f' = f).card : ZMod 2) =
        ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
          if T.src κ = b ∧ (twist κ).vMap f' = f then (1 : ZMod 2) else 0 := fun b f' => by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.filter_filter]
      congr 2; ext κ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    simp_rw [hcard, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ f' : ZMod L, ∑ b : T.B1, ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
            (if T.src κ = b ∧ (twist κ).vMap f' = f then (1 : ZMod 2) else 0) * z (Sum.inl (b, f'))
        = ∑ f' : ZMod L, ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
            ∑ b : T.B1, (if T.src κ = b ∧ (twist κ).vMap f' = f then (1 : ZMod 2) else 0) * z (Sum.inl (b, f')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
            ∑ f' : ZMod L, ∑ b : T.B1,
              (if T.src κ = b ∧ (twist κ).vMap f' = f then (1 : ZMod 2) else 0) * z (Sum.inl (b, f')) :=
          Finset.sum_comm
      _ = ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
            ∑ f' : ZMod L, (if (twist κ).vMap f' = f then (1 : ZMod 2) else 0) * z (Sum.inl (T.src κ, f')) :=
          Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun f' _ => by
            rw [Finset.sum_eq_single (T.src κ) (fun b _ hne => by simp [hne.symm]) (by simp)]; simp
      _ = ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
            z (Sum.inl (T.src κ, (twist κ).vMap.symm f)) :=
          Finset.sum_congr rfl fun κ _ => by
            rw [Finset.sum_eq_single ((twist κ).vMap.symm f) (fun f' _ hne => by
              have : (twist κ).vMap f' ≠ f := fun h => hne (by rw [← h]; simp)
              simp [this]) (by simp)]; simp
  · rw [Finset.sum_eq_single c (fun c' _ hne => Finset.sum_eq_zero fun g _ => by simp [hne.symm]) (by simp)]
    simp

/-- **Lemma 19 (Fibre integration chain map).** -/
def bundlePi1 (T : TannerBase) (L : ℕ) [NeZero L] :
    (((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2) →ₗ[ZMod 2] (T.B1 → ZMod 2) where
  toFun z b := ∑ f : ZMod L, z (Sum.inl (b, f))
  map_add' x y := funext fun b => by simp [Finset.sum_add_distrib]
  map_smul' c x := funext fun b => by simp [Finset.mul_sum]

def bundlePi0 (T : TannerBase) (L : ℕ) [NeZero L] :
    ((T.B0 × ZMod L) → ZMod 2) →ₗ[ZMod 2] (T.B0 → ZMod 2) where
  toFun s c := ∑ f : ZMod L, s (c, f)
  map_add' x y := funext fun c => by simp [Finset.sum_add_distrib]
  map_smul' c x := funext fun c' => by simp [Finset.mul_sum]

lemma fibre_integration_props (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L) :
    (∀ z, bundlePi0 T L (bundleHX T L twist *ᵥ z) = T.checkMat *ᵥ bundlePi1 T L z) ∧
    (∀ v, bundlePi1 T L ((bundleHZ T L twist)ᵀ *ᵥ v) = 0) ∧
    (∀ s, vecWt (bundlePi0 T L s) ≤ vecWt s) ∧
    (∀ q, vecWt (bundlePi1 T L (Pi.single q 1)) ≤ 1) := by
  refine ⟨fun z => funext fun c => ?_, fun v => funext fun b => ?_, fun s => ?_, fun q => ?_⟩
  · simp only [bundlePi0, bundlePi1, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [bundle_syndrome_apply]
    rw [Finset.sum_add_distrib, cycBdry_sum_zero hL, add_zero]
    rw [Finset.sum_comm]
    have hperm : ∀ κ : T.KE, ∑ f : ZMod L, z (Sum.inl (T.src κ, (twist κ).vMap.symm f)) =
        ∑ f : ZMod L, z (Sum.inl (T.src κ, f)) := fun κ =>
      Equiv.sum_comp (twist κ).vMap.symm (fun f => z (Sum.inl (T.src κ, f)))
    simp_rw [hperm]
    simp only [mulVec, dotProduct, TannerBase.checkMat, Matrix.of_apply]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun κ : T.KE => T.dst κ = c)
      (t := (Finset.univ : Finset T.B1)) (g := T.src) (fun _ _ => Finset.mem_univ _)
      (fun κ => ∑ f : ZMod L, z (Sum.inl (T.src κ, f)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have heq : (Finset.univ.filter fun κ : T.KE => T.dst κ = c).filter (fun κ => T.src κ = b) =
        Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c := by
      ext κ; simp [and_comm]
    rw [heq]
    calc ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c),
            ∑ f : ZMod L, z (Sum.inl (T.src κ, f))
        = ∑ _κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c),
            ∑ f : ZMod L, z (Sum.inl (b, f)) :=
          Finset.sum_congr rfl fun κ hκ => by rw [(Finset.mem_filter.mp hκ).2.1]
      _ = ((Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c).card : ZMod 2) *
            ∑ f : ZMod L, z (Sum.inl (b, f)) := by simp [nsmul_eq_mul]
  · simp only [bundlePi1, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
      Matrix.transpose_apply, bundleHZ, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← Finset.sum_mul]
    by_cases hb : b' = b
    · subst hb
      have hsum : (∑ f : ZMod L, cycBdry L f g) = 0 := by
        have hs := cycBdry_sum_zero hL (Pi.single g (1 : ZMod 2))
        have heq : (fun f : ZMod L => (cycBdry L *ᵥ Pi.single g 1) f) = fun f => cycBdry L f g :=
          funext fun f => by
            simp only [mulVec, dotProduct]
            rw [Finset.sum_eq_single g (fun g' _ hne => by simp [Pi.single_eq_of_ne hne]) (by simp)]
            simp
        rwa [heq] at hs
      simp [hsum]
    · simp [hb]
  · unfold vecWt
    have hsub : (Finset.univ.filter fun c : T.B0 => bundlePi0 T L s c ≠ 0) ⊆
        (Finset.univ.filter fun p : T.B0 × ZMod L => s p ≠ 0).image Prod.fst := by
      intro c hc
      have hc' : bundlePi0 T L s c ≠ 0 := (Finset.mem_filter.mp hc).2
      by_contra hnot
      refine hc' (Finset.sum_eq_zero fun f _ => ?_)
      by_contra hn; exact hnot (Finset.mem_image.mpr ⟨(c, f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  · cases q with
    | inr p =>
      have : bundlePi1 T L (Pi.single (Sum.inr p) 1) = 0 := funext fun b => by simp [bundlePi1]
      rw [this, vecWt_zero]; omega
    | inl p =>
      rcases p with ⟨b₀, f₀⟩
      have hsub : (Finset.univ.filter fun b : T.B1 => bundlePi1 T L (Pi.single (Sum.inl (b₀, f₀)) 1) b ≠ 0) ⊆ {b₀} := by
        intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hb ⊢
        by_contra hne
        refine hb (Finset.sum_eq_zero fun f _ => ?_)
        have hneq : (Sum.inl (b, f) : (T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) ≠ Sum.inl (b₀, f₀) :=
          fun h => hne (congrArg Prod.fst (Sum.inl.inj h))
        exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hneq (1 : ZMod 2)
      exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Fibre-check loop vector `{c} × F₁`. -/
def fibreLoop (T : TannerBase) (L : ℕ) (c : T.B0) : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr (c', _) => if c' = c then 1 else 0

lemma fibreLoop_ker (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (twist : T.KE → CycleAut L)
    (c : T.B0) : bundleHX T L twist *ᵥ fibreLoop T L c = 0 := by
  ext ⟨c', f⟩; rw [bundle_syndrome_apply]
  simp only [fibreLoop, Finset.sum_const_zero, zero_add]
  by_cases hc : c' = c
  · subst hc; simp only [ite_true]; exact congrFun ((cycBdry_ker_iff hL _).mpr (Or.inr rfl)) f
  · simp only [ite_eq_right hc]; exact congrFun (Matrix.mulVec_zero (cycBdry L)) f

lemma fibreLoop_barrier (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (twist : T.KE → CycleAut L)
    (c : T.B0) : HasBarrierLe (bundleHX T L twist) (fibreLoop T L c) 2 := by
  obtain ⟨p, hp, hpk⟩ := cycBdry_sweep_full hL
  let emb (u : ZMod L → ZMod 2) : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2
    | Sum.inl _ => 0 | Sum.inr (c', g) => if c' = c then u g else 0
  have hemp : IsFlipPath 0 (fibreLoop T L c) (p.map emb) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.head?_map, hp.1, Option.map_some]
      exact congrArg some (funext fun col => by cases col <;> simp [emb])
    · simp only [List.getLast?_map, hp.2.1, Option.map_some]
      exact congrArg some (funext fun col => by cases col <;> simp [emb, fibreLoop])
    · rw [List.isChain_map]
      refine hp.2.2.imp fun a b hab => ?_
      obtain ⟨g, hg⟩ := (vecWt_eq_one_iff (a + b)).mp hab
      have hdiff : emb a + emb b = Pi.single (Sum.inr (c, g)) 1 := by
        ext col; cases col with
        | inl _ => simp [emb]
        | inr q =>
          rcases q with ⟨c', g'⟩
          by_cases hc : c' = c
          · subst hc; simpa [emb, Pi.single_apply] using congrFun hg g'
          · simp [emb, hc]
      rw [hdiff, vecWt_single]
  refine ⟨p.map emb, hemp, fun y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
  have hwt : vecWt (bundleHX T L twist *ᵥ emb u) = vecWt (cycBdry L *ᵥ u) := by
    unfold vecWt
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨c', f⟩ hcf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bundle_syndrome_apply, emb] at hcf ⊢
      by_cases hc : c' = c
      · subst hc; simpa using hcf
      · exfalso; apply hcf; simp only [Finset.sum_const_zero, zero_add, ite_eq_right hc]
        exact congrFun (Matrix.mulVec_zero (cycBdry L)) f
    · rintro ⟨c₁, f₁⟩ h₁ ⟨c₂, f₂⟩ h₂ hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bundle_syndrome_apply, emb] at h₁ h₂
      have hc1 : c₁ = c := by
        by_contra h; apply h₁; simp only [Finset.sum_const_zero, zero_add, ite_eq_right h]
        exact congrFun (Matrix.mulVec_zero (cycBdry L)) f₁
      have hc2 : c₂ = c := by
        by_contra h; apply h₂; simp only [Finset.sum_const_zero, zero_add, ite_eq_right h]
        exact congrFun (Matrix.mulVec_zero (cycBdry L)) f₂
      exact Prod.ext (hc1.trans hc2.symm) hf
    · intro f hf; refine ⟨(c, f), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bundle_syndrome_apply, emb] at hf ⊢
      simpa using hf
  rw [hwt]; exact hpk u hu

/-- **Lemma 20 (Lift with exact base syndrome weight).** -/
lemma cycle_fibre_lift (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L) (u : T.B1 → ZMod 2) :
    ∃ z : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2,
      (∀ b f, z (Sum.inl (b, f)) = if f = 0 then u b else 0) ∧
      (∀ c, vecWt (fun f => (bundleHX T L twist *ᵥ z) (c, f)) = if (T.checkMat *ᵥ u) c ≠ 0 then 1 else 0) ∧
      bundlePi1 T L z = u := by
  have hPc : ∀ c : T.B0, ∃ wc : ZMod L → ZMod 2,
      vecWt ((fun f => ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
        if (twist κ).vMap.symm f = 0 then u (T.src κ) else 0) + cycBdry L *ᵥ wc) =
      if (T.checkMat *ᵥ u) c ≠ 0 then 1 else 0 := by
    intro c
    let Pc : ZMod L → ZMod 2 := fun f =>
      ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
        if (twist κ).vMap.symm f = 0 then u (T.src κ) else 0
    obtain ⟨wc, _, _, _, hle1⟩ := cycBdry_arc_slide hL Pc
    refine ⟨wc, ?_⟩
    have hsum_eq : ∑ f : ZMod L, (Pc + cycBdry L *ᵥ wc) f = (T.checkMat *ᵥ u) c := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, cycBdry_sum_zero hL, add_zero, Pc]
      rw [Finset.sum_comm]
      have hterm : ∀ κ : T.KE, ∑ f : ZMod L, (if (twist κ).vMap.symm f = 0 then u (T.src κ) else 0) = u (T.src κ) :=
        fun κ => by
          rw [Finset.sum_eq_single ((twist κ).vMap 0) (fun f _ hne => by
            have : (twist κ).vMap.symm f ≠ 0 := fun h => hne (by rw [← h]; simp)
            simp [this]) (by simp)]; simp
      simp_rw [hterm]
      simp only [mulVec, dotProduct, TannerBase.checkMat, Matrix.of_apply]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun κ : T.KE => T.dst κ = c)
        (t := Finset.univ) (g := T.src) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have heq : (Finset.univ.filter fun κ : T.KE => T.dst κ = c).filter (fun κ => T.src κ = b) =
          Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c := by ext κ; simp [and_comm]
      rw [heq]
      calc ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c), u (T.src κ)
          = ∑ _κ ∈ Finset.univ.filter (fun κ : T.KE => T.src κ = b ∧ T.dst κ = c), u b :=
            Finset.sum_congr rfl fun κ hκ => by rw [(Finset.mem_filter.mp hκ).2.1]
        _ = _ := by simp [nsmul_eq_mul]
    have hle1' : vecWt (Pc + cycBdry L *ᵥ wc) ≤ 1 := hle1
    by_cases h0 : (T.checkMat *ᵥ u) c = 0
    · rw [ite_eq_right (not_not.mpr h0)]
      by_contra hne0
      have hwt1 : vecWt (Pc + cycBdry L *ᵥ wc) = 1 := Nat.le_antisymm hle1' (Nat.pos_of_ne_zero hne0)
      obtain ⟨f₀, hf₀⟩ := (vecWt_eq_one_iff _).mp hwt1
      rw [hf₀] at hsum_eq; simp [h0] at hsum_eq
    · rw [ite_eq_left h0]
      by_contra hne1
      have hwt0 : vecWt (Pc + cycBdry L *ᵥ wc) = 0 := by
        have hlt := lt_of_le_of_ne hle1' hne1
        exact Nat.lt_one_iff.mp hlt
      have hz0 := (vecWt_eq_zero_iff _).mp hwt0
      rw [hz0] at hsum_eq
      simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum_eq
      exact h0 hsum_eq.symm
  choose w hw using hPc
  let z : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2
    | Sum.inl (b, f) => if f = 0 then u b else 0
    | Sum.inr (c, g) => w c g
  refine ⟨z, fun _ _ => rfl, fun c => ?_, funext fun b => by simp [bundlePi1, z]⟩
  have hsyn : (fun f => (bundleHX T L twist *ᵥ z) (c, f)) =
      (fun f => ∑ κ ∈ Finset.univ.filter (fun κ : T.KE => T.dst κ = c),
        if (twist κ).vMap.symm f = 0 then u (T.src κ) else 0) + cycBdry L *ᵥ w c :=
    funext fun f => by rw [bundle_syndrome_apply]; rfl
  rw [hsyn]; exact hw c

/-- **Lemma 21 (Homology classes of a cycle-fibre bundle).** -/
lemma cycle_fibre_classes (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L)
    (z : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2)
    (hz : bundleHX T L twist *ᵥ z = 0)
    (hpi : bundlePi1 T L z = 0) :
    ∃ (lam : T.B0 → ZMod 2) (v : T.B1 × ZMod L → ZMod 2),
      z = (∑ c : T.B0, lam c • fibreLoop T L c) + (bundleHZ T L twist)ᵀ *ᵥ v := by
  have heven : ∀ b : T.B1, ∃ gb : ZMod L → ZMod 2, cycBdry L *ᵥ gb = fun f => z (Sum.inl (b, f)) :=
    fun b => (cycBdry_mem_range_iff hL _).mpr (by simpa [bundlePi1] using congrFun hpi b)
  choose g hg using heven
  let v : T.B1 × ZMod L → ZMod 2 := fun p => g p.1 p.2
  let z' := z + (bundleHZ T L twist)ᵀ *ᵥ v
  have hz'_inl : ∀ b f, z' (Sum.inl (b, f)) = 0 := fun b f => by
    simp only [z', Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply, bundleHZ, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hne => Finset.sum_eq_zero fun g' _ => by simp [hne]) (by simp)]
    simp only [ite_true]
    have : (∑ g' : ZMod L, cycBdry L f g' * v (b, g')) = (cycBdry L *ᵥ g b) f := rfl
    rw [this, hg b, zmod2_add_self]
  have hz'_ker : bundleHX T L twist *ᵥ z' = 0 := by
    rw [Matrix.mulVec_add, hz, Matrix.mulVec_mulVec, bundle_HX_mul_HZ_T_zero, Matrix.zero_mulVec, add_zero]
  have hz'_const : ∀ c : T.B0, (fun g => z' (Sum.inr (c, g))) = 0 ∨
      (fun g => z' (Sum.inr (c, g))) = fun _ => 1 := fun c => by
    refine (cycBdry_ker_iff hL _).mp (funext fun f => ?_)
    have h0 := congrFun hz'_ker (c, f)
    rw [bundle_syndrome_apply] at h0
    simpa [hz'_inl] using h0
  let lam : T.B0 → ZMod 2 := fun c => z' (Sum.inr (c, 0))
  refine ⟨lam, v, funext fun col => ?_⟩
  have hz'_eq : z' col = (∑ c : T.B0, lam c • fibreLoop T L c) col := by
    cases col with
    | inl p => rw [hz'_inl]; simp [fibreLoop]
    | inr p =>
      rcases p with ⟨c, g⟩
      simp only [Finset.sum_apply, Pi.smul_apply, fibreLoop, smul_eq_mul]
      rw [Finset.sum_eq_single c (fun c' _ hne => by simp [hne.symm]) (by simp)]
      simp only [ite_true, mul_one, lam]
      rcases hz'_const c with h0 | h1
      · simp [congrFun h0 g, congrFun h0 0]
      · simp [congrFun h1 g, congrFun h1 0]
  simp only [Pi.add_apply]
  rw [← hz'_eq]
  simp only [z', Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

/-! ## Z-Sector Barrier Theorem & Proof of Theorem 22 -/
private lemma cycle_fibre_Z_upper (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L) (ΔB : ℕ)
    (hbase : ∀ u, T.checkMat *ᵥ u = 0 → HasBarrierLe T.checkMat u ΔB)
    (z : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2)
    (hz : bundleHX T L twist *ᵥ z = 0) :
    HasClassBarrierLe (bundleHX T L twist) (bundleHZ T L twist) z (max 2 (ΔB + T.cB)) := by
  let HX := bundleHX T L twist
  let HZ := bundleHZ T L twist
  let u := bundlePi1 T L z
  have hpi := fibre_integration_props T L hL twist
  have hu_ker : T.checkMat *ᵥ u = 0 := by rw [← hpi.1 z, hz, map_zero]
  obtain ⟨p, hp, hpk⟩ := hbase u hu_ker
  -- Helper: from a valid state at v with |s_c| ≤ 1 for all c, flip b and slide down to |s_c| ≤ 1
  have hstep : ∀ (v : T.B1 → ZMod 2) (b : T.B1)
      (y : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2),
      (∀ b' f, y (Sum.inl (b', f)) = if f = 0 then v b' else 0) →
      (∀ c, vecWt (fun f => (HX *ᵥ y) (c, f)) ≤ 1) →
      vecWt (T.checkMat *ᵥ v) ≤ ΔB →
      ∃ (y' : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2) (q : List _),
        IsFlipPath y y' q ∧
        (∀ w ∈ q, vecWt (HX *ᵥ w) ≤ ΔB + T.cB) ∧
        (∀ b' f, y' (Sum.inl (b', f)) = if f = 0 then (v + (Pi.single b (1 : ZMod 2) : T.B1 → ZMod 2)) b' else 0) ∧
        (∀ c, vecWt (fun f => (HX *ᵥ y') (c, f)) ≤ 1) := by
    intro v b y hy_inl hy_le1 hbv
    let y1 := y + Pi.single (Sum.inl (b, 0)) 1
    have hstep1 : vecWt (y + y1) = 1 := by
      have : y + y1 = Pi.single (Sum.inl (b, 0)) 1 := by ext col; simp [y1, ← add_assoc, zmod2_add_self]
      rw [this, vecWt_single]
    have hwt_y : vecWt (HX *ᵥ y) = vecWt (T.checkMat *ᵥ v) := by
      have hcard_eq : vecWt (HX *ᵥ y) = ∑ c : T.B0, vecWt (fun f => (HX *ᵥ y) (c, f)) := by
        unfold vecWt
        have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun p : T.B0 × ZMod L => (HX *ᵥ y) p ≠ 0)
          (t := (Finset.univ : Finset T.B0)) (f := Prod.fst) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        rw [this]; refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.card_bij (fun p _ => p.2)
          (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rw [← hp.2]; exact hp.1)
          (fun p₁ h₁ p₂ h₂ hf => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hf)
          (fun f hf => ⟨(c, f), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact ⟨hf, trivial⟩, rfl⟩)
      rw [hcard_eq]
      have hpi_y : bundlePi1 T L y = v := funext fun b' => by simp [bundlePi1, hy_inl]
      have hsc_eq : ∀ c, vecWt (fun f => (HX *ᵥ y) (c, f)) = if (T.checkMat *ᵥ v) c ≠ 0 then 1 else 0 := fun c => by
        have hsum_c : ∑ f : ZMod L, (HX *ᵥ y) (c, f) = (T.checkMat *ᵥ v) c := by
          have hh := congrFun (hpi.1 y) c
          rw [hpi_y] at hh
          simpa [bundlePi0] using hh
        have hle1 := hy_le1 c
        by_cases h0 : (T.checkMat *ᵥ v) c = 0
        · rw [ite_eq_right (not_not.mpr h0)]; by_contra hne
          obtain ⟨f₀, hf₀⟩ := (vecWt_eq_one_iff _).mp (by omega : vecWt (fun f => (HX *ᵥ y) (c, f)) = 1)
          rw [hf₀] at hsum_c; simp [h0] at hsum_c
        · rw [ite_eq_left h0]; by_contra hne
          have hz0 := (vecWt_eq_zero_iff _).mp (Nat.lt_one_iff.mp (lt_of_le_of_ne hle1 hne))
          rw [hz0] at hsum_c
          simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum_c
          exact h0 hsum_c.symm
      simp_rw [hsc_eq]
      rw [Finset.sum_boole]
      simp [vecWt]
    have hwt_y1 : vecWt (HX *ᵥ y1) ≤ ΔB + T.cB := by
      have hcol : vecWt (HX *ᵥ Pi.single (Sum.inl (b, 0)) 1) ≤ T.cB := by
        unfold vecWt
        have hsub : (Finset.univ.filter fun p : T.B0 × ZMod L => (HX *ᵥ Pi.single (Sum.inl (b, 0)) 1) p ≠ 0) ⊆
            (Finset.univ.filter fun κ : T.KE => T.src κ = b).image (fun κ => (T.dst κ, (twist κ).vMap 0)) := by
          intro ⟨c, f⟩ hcf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcf
          change (bundleHX T L twist *ᵥ Pi.single (Sum.inl (b, 0)) 1) (c, f) ≠ 0 at hcf
          rw [bundle_syndrome_apply] at hcf
          have hzr : (cycBdry L *ᵥ fun g => (Pi.single (Sum.inl (b, 0)) (1 : ZMod 2) :
              ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2) (Sum.inr (c, g))) f = 0 := by
            have : (fun g : ZMod L => (Pi.single (Sum.inl (b, 0)) (1 : ZMod 2) :
                ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2) (Sum.inr (c, g))) = 0 :=
              funext fun g => by simp
            rw [this, Matrix.mulVec_zero]; rfl
          rw [hzr, add_zero] at hcf
          by_contra hnot
          refine hcf (Finset.sum_eq_zero fun κ hκ => ?_)
          have hdst : T.dst κ = c := (Finset.mem_filter.mp hκ).2
          by_cases hsrc : T.src κ = b
          · have hfv : (twist κ).vMap.symm f ≠ 0 := fun h0 =>
              hnot (Finset.mem_image.mpr ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩,
                Prod.ext hdst (by rw [← h0]; simp)⟩)
            have hneq : (Sum.inl (T.src κ, (twist κ).vMap.symm f) : (T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) ≠ Sum.inl (b, 0) :=
              fun h => hfv (congrArg Prod.snd (Sum.inl.inj h))
            exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hneq (1 : ZMod 2)
          · have hneq : (Sum.inl (T.src κ, (twist κ).vMap.symm f) : (T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) ≠ Sum.inl (b, 0) :=
              fun h => hsrc (congrArg Prod.fst (Sum.inl.inj h))
            exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hneq (1 : ZMod 2)
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (T.bit_deg_le b))
      calc vecWt (HX *ᵥ y1) = vecWt (HX *ᵥ y + HX *ᵥ Pi.single (Sum.inl (b, 0)) 1) := by rw [Matrix.mulVec_add]
        _ ≤ vecWt (HX *ᵥ y) + vecWt (HX *ᵥ Pi.single (Sum.inl (b, 0)) 1) := vecWt_add_le _ _
        _ ≤ ΔB + T.cB := Nat.add_le_add (by rw [hwt_y]; exact hbv) hcol
    -- Slide each fibre c down to weight ≤ 1 independently, never increasing total syndrome
    have hslide_all : ∀ (S : Finset T.B0) (z0 : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2),
        vecWt (HX *ᵥ z0) ≤ ΔB + T.cB →
        (∀ c ∉ S, vecWt (fun f => (HX *ᵥ z0) (c, f)) ≤ 1) →
        ∃ (z1 : _) (q : List _),
          IsFlipPath z0 z1 q ∧
          (∀ w ∈ q, vecWt (HX *ᵥ w) ≤ ΔB + T.cB) ∧
          (∀ b' f, z1 (Sum.inl (b', f)) = z0 (Sum.inl (b', f))) ∧
          (∀ c, vecWt (fun f => (HX *ᵥ z1) (c, f)) ≤ 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro z0 hwt hrest
        exact ⟨z0, [z0], isFlipPath_refl z0, by simpa using hwt, fun _ _ => rfl, fun c => hrest c (by simp)⟩
      | insert c S hcS ih =>
        intro z0 hwt hrest
        let sc := fun f => (HX *ᵥ z0) (c, f)
        obtain ⟨wc, pc, hpc, hpkc, hlec⟩ := cycBdry_arc_slide hL sc
        let emb (u : ZMod L → ZMod 2) : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2
          | Sum.inl _ => 0 | Sum.inr (c', g) => if c' = c then u g else 0
        have hsyn_add : ∀ u c' f, (HX *ᵥ (z0 + emb u)) (c', f) =
            if c' = c then sc f + (cycBdry L *ᵥ u) f else (HX *ᵥ z0) (c', f) := fun u c' f => by
          rw [Matrix.mulVec_add, Pi.add_apply]
          have hbu : (HX *ᵥ emb u) (c', f) = if c' = c then (cycBdry L *ᵥ u) f else 0 := by
            change (bundleHX T L twist *ᵥ emb u) (c', f) = _
            rw [bundle_syndrome_apply]
            simp only [emb, Finset.sum_const_zero, zero_add]
            by_cases hc' : c' = c
            · subst hc'; simp only [ite_true]
            · simp only [ite_eq_right hc']
              exact congrFun (Matrix.mulVec_zero (cycBdry L)) f
          rw [hbu]
          by_cases hc' : c' = c
          · subst hc'; simp only [ite_true, sc]
          · simp only [ite_eq_right hc', add_zero]
        have hwt_add : ∀ u, vecWt (sc + cycBdry L *ᵥ u) ≤ vecWt sc →
            vecWt (HX *ᵥ (z0 + emb u)) ≤ vecWt (HX *ᵥ z0) := fun u hle => by
          have hcard : ∀ z, vecWt (HX *ᵥ z) = ∑ c' : T.B0, vecWt (fun f => (HX *ᵥ z) (c', f)) := fun z => by
            unfold vecWt
            rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun p : T.B0 × ZMod L => (HX *ᵥ z) p ≠ 0)
              (t := Finset.univ) (f := Prod.fst) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
            refine Finset.sum_congr rfl fun c' _ =>
              Finset.card_bij (fun p _ => p.2)
                (fun p hp => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; rw [← hp.2]; exact hp.1)
                (fun p₁ h₁ p₂ h₂ hf => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hf)
                (fun f hf => ⟨(c', f), by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact ⟨hf, trivial⟩, rfl⟩)
          rw [hcard, hcard]
          refine Finset.sum_le_sum fun c' _ => ?_
          by_cases hc' : c' = c
          · subst hc'
            have hfun : (fun f => (HX *ᵥ (z0 + emb u)) (c', f)) = sc + cycBdry L *ᵥ u :=
              funext fun f => by rw [hsyn_add, ite_eq_left rfl]; rfl
            rw [hfun]; exact hle
          · have hfun : (fun f => (HX *ᵥ (z0 + emb u)) (c', f)) = fun f => (HX *ᵥ z0) (c', f) :=
              funext fun f => by rw [hsyn_add, ite_eq_right hc']
            rw [hfun]
        have hp_emb : IsFlipPath z0 (z0 + emb wc) (pc.map (fun u => z0 + emb u)) := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.head?_map, hpc.1, Option.map_some]
            exact congrArg some (funext fun col => by cases col <;> simp [emb])
          · simp only [List.getLast?_map, hpc.2.1, Option.map_some]
          · rw [List.isChain_map]
            refine hpc.2.2.imp fun a b hab => ?_
            obtain ⟨g, hg⟩ := (vecWt_eq_one_iff (a + b)).mp hab
            have hdiff : (z0 + emb a) + (z0 + emb b) = Pi.single (Sum.inr (c, g)) 1 := by
              ext col; simp only [Pi.add_apply]
              rw [show z0 col + emb a col + (z0 col + emb b col) = emb a col + emb b col by
                calc _ = (z0 col + z0 col) + (emb a col + emb b col) := by ring
                  _ = _ := by simp [zmod2_add_self]]
              cases col with
              | inl _ => simp [emb]
              | inr q =>
                rcases q with ⟨c', g'⟩
                by_cases hc' : c' = c
                · subst hc'; simpa [emb, Pi.single_apply] using congrFun hg g'
                · simp [emb, hc']
            rw [hdiff, vecWt_single]
        have hpk_emb : ∀ w ∈ pc.map (fun u => z0 + emb u), vecWt (HX *ᵥ w) ≤ ΔB + T.cB := fun w hw => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
          exact le_trans (hwt_add u (hpkc u hu)) hwt
        have hrest' : ∀ c' ∉ S, vecWt (fun f => (HX *ᵥ (z0 + emb wc)) (c', f)) ≤ 1 := fun c' hc' => by
          by_cases heq : c' = c
          · subst heq
            have hfun : (fun f => (HX *ᵥ (z0 + emb wc)) (c', f)) = sc + cycBdry L *ᵥ wc :=
              funext fun f => by rw [hsyn_add, ite_eq_left rfl]; rfl
            rw [hfun]; exact hlec
          · have hfun : (fun f => (HX *ᵥ (z0 + emb wc)) (c', f)) = fun f => (HX *ᵥ z0) (c', f) :=
              funext fun f => by rw [hsyn_add, ite_eq_right heq]
            rw [hfun]; exact hrest c' (by simp [heq, hc'])
        obtain ⟨z1, q2, hq2, hpk2, hkeep, hfin⟩ :=
          ih (z0 + emb wc) (le_trans (hwt_add wc (hpkc wc (isFlipPath_last_mem hpc))) hwt) hrest'
        exact ⟨z1, pc.map (fun u => z0 + emb u) ++ q2.tail, isFlipPath_append hp_emb hq2,
          fun w hw => by
            rcases List.mem_append.mp hw with h1 | h2
            · exact hpk_emb w h1
            · exact hpk2 w (List.mem_of_mem_tail h2),
          fun b' f => by rw [hkeep]; simp [emb],
          hfin⟩
    obtain ⟨y', q, hq, hpkq, hkeep, hle1⟩ := hslide_all Finset.univ y1 hwt_y1 (by simp)
    have hstep_path : IsFlipPath y y1 [y, y1] :=
      ⟨rfl, rfl, List.isChain_cons_cons.mpr ⟨hstep1, List.isChain_singleton y1⟩⟩
    refine ⟨y', [y, y1] ++ q.tail, isFlipPath_append hstep_path hq, fun w hw => ?_, fun b' f => ?_, hle1⟩
    · rcases List.mem_append.mp hw with h1 | h2
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
        rcases h1 with rfl | rfl
        · rw [hwt_y]; omega
        · exact hwt_y1
      · exact hpkq w (List.mem_of_mem_tail h2)
    · rw [hkeep]; simp only [y1, Pi.add_apply, hy_inl, Pi.single_apply]
      by_cases hf : f = 0
      · subst hf; by_cases hb' : b' = b <;> simp [hb']
      · simp [hf]
  -- Induct along the optimal base path p : 0 → u
  have hind : ∀ (l : List (T.B1 → ZMod 2)) (v0 : T.B1 → ZMod 2),
      l.head? = some v0 → l.getLast? = some u →
      l.IsChain (fun a b => vecWt (a + b) = 1) →
      (∀ v ∈ l, vecWt (T.checkMat *ᵥ v) ≤ ΔB) →
      ∀ (y0 : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2),
        (∀ b' f, y0 (Sum.inl (b', f)) = if f = 0 then v0 b' else 0) →
        (∀ c, vecWt (fun f => (HX *ᵥ y0) (c, f)) ≤ 1) →
        ∃ (zstar : _) (q : List _),
          IsFlipPath y0 zstar q ∧
          (∀ w ∈ q, vecWt (HX *ᵥ w) ≤ ΔB + T.cB) ∧
          bundlePi1 T L zstar = u ∧
          HX *ᵥ zstar = 0 := by
    intro l; induction l with
    | nil => intro _ ha; simp at ha
    | cons v vs ih =>
      intro v0 ha hb hch hpk y0 hy0 hle1
      have hv : v = v0 := Option.some.inj (by simpa using ha)
      subst hv
      cases vs with
      | nil =>
        have hvu : v = u := Option.some.inj (by simpa using hb)
        subst hvu
        have hpi_y0 : bundlePi1 T L y0 = u := funext fun b' => by simp [bundlePi1, hy0]
        have hz0 : HX *ᵥ y0 = 0 := by
          ext ⟨c, f⟩
          have hsum_c : ∑ f' : ZMod L, (HX *ᵥ y0) (c, f') = 0 := by
            have hh := congrFun (hpi.1 y0) c
            rw [hpi_y0, congrFun hu_ker c, Pi.zero_apply] at hh
            simpa [bundlePi0] using hh
          have hc1 : vecWt (fun f' => (HX *ᵥ y0) (c, f')) ≤ 1 := hle1 c
          by_contra hne
          have hpos : 0 < vecWt (fun f' => (HX *ᵥ y0) (c, f')) :=
            Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
          obtain ⟨f₀, hf₀⟩ := (vecWt_eq_one_iff _).mp (by omega : vecWt (fun f' => (HX *ᵥ y0) (c, f')) = 1)
          rw [hf₀] at hsum_c; simp at hsum_c
        exact ⟨y0, [y0], isFlipPath_refl y0, fun w hw => by
          simp only [List.mem_singleton] at hw; subst hw; rw [hz0, vecWt_zero]; omega,
          hpi_y0, hz0⟩
      | cons v2 vs2 =>
        have hch' := List.isChain_cons_cons.mp hch
        obtain ⟨b, hb_eq⟩ := (vecWt_eq_one_iff (v + v2)).mp hch'.1
        have hv2 : v2 = v + Pi.single b 1 := by
          ext i
          have h := congrFun hb_eq i
          simp only [Pi.add_apply] at h ⊢
          calc v2 i = (v i + v i) + v2 i := by rw [zmod2_add_self, zero_add]
            _ = v i + (v i + v2 i) := by ring
            _ = v i + (Pi.single b (1 : ZMod 2) : T.B1 → ZMod 2) i := by rw [h]
        obtain ⟨y1, q1, hq1, hpk1, hy1_inl, hy1_le1⟩ :=
          hstep v b y0 hy0 hle1 (hpk v (by simp))
        have hy1_inl' : ∀ b' f, y1 (Sum.inl (b', f)) = if f = 0 then v2 b' else 0 := by
          intro b' f; rw [hy1_inl b' f, hv2]
        obtain ⟨zstar, q2, hq2, hpk2, hpi_s, hker_s⟩ :=
          ih v2 rfl (by simpa using hb) hch'.2 (fun x hx => hpk x (List.mem_cons_of_mem v hx))
            y1 hy1_inl' hy1_le1
        exact ⟨zstar, q1 ++ q2.tail, isFlipPath_append hq1 hq2,
          fun w hw => by
            rcases List.mem_append.mp hw with h1 | h2
            · exact hpk1 w h1
            · exact hpk2 w (List.mem_of_mem_tail h2),
          hpi_s, hker_s⟩
  obtain ⟨zstar, q, hq, hpkq, hpi_s, hker_s⟩ :=
    hind p 0 hp.1 hp.2.1 hp.2.2 hpk 0 (by simp)
      (by intro c; rw [Matrix.mulVec_zero]; change vecWt (0 : ZMod L → ZMod 2) ≤ 1; rw [vecWt_zero]; omega)
  have hbar_s : HasClassBarrierLe HX HZ zstar (max 2 (ΔB + T.cB)) :=
    classBarrierLe_of_barrierLe HX HZ ⟨q, hq, fun w hw => le_trans (hpkq w hw) (le_max_right _ _)⟩
  have hrem_ker : HX *ᵥ (z + zstar) = 0 := by rw [Matrix.mulVec_add, hz, hker_s, add_zero]
  have hrem_pi : bundlePi1 T L (z + zstar) = 0 := by
    rw [map_add, hpi_s]; exact funext fun b => zmod2_add_self (u b)
  obtain ⟨lam, v, hrem_eq⟩ := cycle_fibre_classes T L hL twist (z + zstar) hrem_ker hrem_pi
  have hloops : HasClassBarrierLe HX HZ (∑ c : T.B0, lam c • fibreLoop T L c) (max 2 (ΔB + T.cB)) :=
    classBarrierLe_finset_sum HX HZ (bundle_HX_mul_HZ_T_zero T L twist) Finset.univ
      (fun c => lam c • fibreLoop T L c) (max 2 (ΔB + T.cB))
      (fun c _ => by
        rcases zmod2_cases (lam c) with h0 | h1
        · rw [h0, zero_smul, Matrix.mulVec_zero]
        · rw [h1, one_smul]; exact fibreLoop_ker T L hL twist c)
      (fun c _ => by
        rcases zmod2_cases (lam c) with h0 | h1
        · simp [h0]; exact classBarrierLe_of_barrierLe HX HZ (hasBarrierLe_mono HX (Nat.zero_le _) (hasBarrierLe_zero HX))
        · simp [h1]; exact classBarrierLe_of_barrierLe HX HZ
            (hasBarrierLe_mono HX (le_max_left _ _) (fibreLoop_barrier T L hL twist c)))
  have htot := classBarrierLe_concat HX HZ (bundle_HX_mul_HZ_T_zero T L twist) hker_s hbar_s hloops
  rw [max_self] at htot
  have hcl_eq : zstar + (∑ c : T.B0, lam c • fibreLoop T L c) + HZᵀ *ᵥ v = z := by
    have : (z + zstar) = (∑ c : T.B0, lam c • fibreLoop T L c) + HZᵀ *ᵥ v := hrem_eq
    ext col; have h := congrFun this col
    simp only [Pi.add_apply] at h ⊢
    calc zstar col + (∑ c : T.B0, lam c • fibreLoop T L c) col + (HZᵀ *ᵥ v) col
        = zstar col + ((∑ c : T.B0, lam c • fibreLoop T L c) col + (HZᵀ *ᵥ v) col) := by ring
      _ = zstar col + (z col + zstar col) := by rw [← h]
      _ = z col + (zstar col + zstar col) := by ring
      _ = z col := by simp [zmod2_add_self]
  simpa [hcl_eq] using classBarrierLe_add_stab HX HZ v htot

private lemma cycle_fibre_Z_lower (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L) (ΔB : ℕ)
    (h : ∃ u, T.checkMat *ᵥ u = 0 ∧ HasBarrierGe T.checkMat u ΔB) :
    ∃ z, bundleHX T L twist *ᵥ z = 0 ∧ HasClassBarrierGe (bundleHX T L twist) (bundleHZ T L twist) z ΔB := by
  obtain ⟨u, hu_ker, hu_ge⟩ := h
  obtain ⟨z, _, hsyn, hpi_z⟩ := cycle_fibre_lift T L hL twist u
  have hz_ker : bundleHX T L twist *ᵥ z = 0 := by
    ext ⟨c, f⟩
    have hc := hsyn c; rw [congrFun hu_ker c] at hc; simp at hc
    exact congrFun ((vecWt_eq_zero_iff _).mp hc) f
  have hp := fibre_integration_props T L hL twist
  exact ⟨z, hz_ker, chain_map_lower_bound (bundleHX T L twist) (bundleHZ T L twist) T.checkMat
    (bundlePi1 T L) (bundlePi0 T L) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 (hpi_z.symm ▸ hu_ge)⟩

private lemma cycle_fibre_Z_zero_ker (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (twist : T.KE → CycleAut L) (hker0 : ∀ u, T.checkMat *ᵥ u = 0 → u = 0)
    (z : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2)
    (hz : bundleHX T L twist *ᵥ z = 0) :
    HasClassBarrierLe (bundleHX T L twist) (bundleHZ T L twist) z 2 := by
  have hp := fibre_integration_props T L hL twist
  have hpi0 : bundlePi1 T L z = 0 := hker0 _ (by rw [← hp.1 z, hz, map_zero])
  obtain ⟨lam, v, hz_eq⟩ := cycle_fibre_classes T L hL twist z hz hpi0
  have hloops : HasClassBarrierLe (bundleHX T L twist) (bundleHZ T L twist)
      (∑ c : T.B0, lam c • fibreLoop T L c) 2 :=
    classBarrierLe_finset_sum _ _ (bundle_HX_mul_HZ_T_zero T L twist) Finset.univ
      (fun c => lam c • fibreLoop T L c) 2
      (fun c _ => by
        rcases zmod2_cases (lam c) with h0 | h1
        · simp [h0, Matrix.mulVec_zero]
        · simp [h1, fibreLoop_ker T L hL twist c])
      (fun c _ => by
        rcases zmod2_cases (lam c) with h0 | h1
        · simp [h0]; exact classBarrierLe_of_barrierLe _ _ (hasBarrierLe_mono _ (Nat.zero_le _) (hasBarrierLe_zero _))
        · simp [h1]; exact classBarrierLe_of_barrierLe _ _ (fibreLoop_barrier T L hL twist c))
  rw [hz_eq]; exact classBarrierLe_add_stab _ _ v hloops

/-- Transport `IsFlipPath` across an equivalence on coordinates. -/
private lemma reindex_classBarrierLe {mX mZ n mX' mZ' n' : Type}
    [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    [Fintype mX'] [Fintype mZ'] [Fintype n'] [DecidableEq n']
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (HX' : Matrix mX' n' (ZMod 2)) (HZ' : Matrix mZ' n' (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eQ : n' ≃ n)
    (hHX : ∀ r c, HX' r c = HX (eX r) (eQ c))
    (hHZ : ∀ r c, HZ' r c = HZ (eZ r) (eQ c))
    (z : n → ZMod 2) (B : ℕ)
    (hb : HasClassBarrierLe HX' HZ' (z ∘ eQ) B) :
    HasClassBarrierLe HX HZ z B := by
  obtain ⟨z', ⟨v, hz'⟩, p, hp, hpk⟩ := hb
  let f (w : n' → ZMod 2) : n → ZMod 2 := w ∘ eQ.symm
  refine ⟨f z', ⟨v ∘ eZ.symm, funext fun q => ?_⟩, p.map f, ?_, ?_⟩
  · have h := congrFun hz' (eQ.symm q)
    simp only [f, Function.comp_apply, Equiv.apply_symm_apply, Pi.add_apply] at h ⊢
    rw [h]; congr 1
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hHZ]
    rw [Equiv.apply_symm_apply]
    exact (Finset.sum_congr rfl fun x _ => by simp only [Equiv.symm_apply_apply]).trans
      (Equiv.sum_comp eZ (fun i => HZ i q * v (eZ.symm i)))
  · refine ⟨?_, ?_, ?_⟩
    · simp only [List.head?_map, hp.1, Option.map_some]
      exact congrArg some (funext fun q => by simp [f])
    · simp only [List.getLast?_map, hp.2.1, Option.map_some]
    · rw [List.isChain_map]
      refine hp.2.2.imp fun a b hab => ?_
      have : f a + f b = (a + b) ∘ eQ.symm := rfl
      rw [this, vecWt_congr_equiv eQ.symm]; exact hab
  · intro w hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have hsyn : HX *ᵥ f u = (HX' *ᵥ u) ∘ eX.symm := funext fun r => by
      simp only [Function.comp_apply, mulVec, dotProduct, hHX, f, Equiv.apply_symm_apply]
      exact (Equiv.sum_comp eQ (fun x => HX r x * u (eQ.symm x))).symm.trans
        (Finset.sum_congr rfl fun x _ => by simp)
    rw [hsyn, vecWt_congr_equiv eX.symm]; exact hpk u hu

private lemma reindex_classBarrierGe {mX mZ n mX' mZ' n' : Type}
    [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    [Fintype mX'] [Fintype mZ'] [Fintype n'] [DecidableEq n']
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (HX' : Matrix mX' n' (ZMod 2)) (HZ' : Matrix mZ' n' (ZMod 2))
    (eX : mX' ≃ mX) (eZ : mZ' ≃ mZ) (eQ : n' ≃ n)
    (hHX : ∀ r c, HX' r c = HX (eX r) (eQ c))
    (hHZ : ∀ r c, HZ' r c = HZ (eZ r) (eQ c))
    (z' : n' → ZMod 2) (B : ℕ)
    (hb : HasClassBarrierGe HX' HZ' z' B) :
    HasClassBarrierGe HX HZ (z' ∘ eQ.symm) B := by
  rintro w ⟨v, rfl⟩ p hp
  let g (u : n → ZMod 2) : n' → ZMod 2 := u ∘ eQ
  have hcl : ∃ v', g (z' ∘ eQ.symm + HZᵀ *ᵥ v) = z' + HZ'ᵀ *ᵥ v' := ⟨v ∘ eZ, funext fun q' => by
    simp only [g, Function.comp_apply, Pi.add_apply, Equiv.symm_apply_apply]
    congr 1; simp only [mulVec, dotProduct, Matrix.transpose_apply, hHZ]
    exact (Equiv.sum_comp eZ (fun r => HZ r (eQ q') * v r)).symm⟩
  have hgp : IsFlipPath 0 (g (z' ∘ eQ.symm + HZᵀ *ᵥ v)) (p.map g) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.head?_map, hp.1, Option.map_some]
      exact congrArg some (funext fun q' => by simp [g])
    · simp only [List.getLast?_map, hp.2.1, Option.map_some]
    · rw [List.isChain_map]
      refine hp.2.2.imp fun a b hab => ?_
      have : g a + g b = (a + b) ∘ eQ := rfl
      rw [this, vecWt_congr_equiv eQ]; exact hab
  obtain ⟨u', hu', hB⟩ := hb _ hcl (p.map g) hgp
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
  refine ⟨u, hu, ?_⟩
  have hsyn : HX' *ᵥ g u = (HX *ᵥ u) ∘ eX := funext fun r' => by
    simp only [Function.comp_apply, mulVec, dotProduct, hHX, g]
    exact Equiv.sum_comp eQ (fun c => HX (eX r') c * u c)
  rwa [hsyn, vecWt_congr_equiv eX] at hB

/-- **Theorem 22 (Cycle-Fibre Bundle Barriers).** -/
theorem cycle_fibre_barrier_proof (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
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
    ((∀ w, HBᵀ *ᵥ w = 0 → w = 0) → ∀ x, HZ *ᵥ x = 0 → HasClassBarrierLe HZ HX x 2) := by
  let eQ : ((T.B0 × ZMod L) ⊕ (T.B1 × ZMod L)) ≃ ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) :=
    { toFun := fun | Sum.inl (c, g) => Sum.inr (c, -g) | Sum.inr (b, f) => Sum.inl (b, -f)
      invFun := fun | Sum.inl (b, f) => Sum.inr (b, -f) | Sum.inr (c, g) => Sum.inl (c, -g)
      left_inv := fun | Sum.inl (c, g) => by simp | Sum.inr (b, f) => by simp
      right_inv := fun | Sum.inl (b, f) => by simp | Sum.inr (c, g) => by simp }
  let eX : (T.B1 × ZMod L) ≃ (T.B1 × ZMod L) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
  let eZ : (T.B0 × ZMod L) ≃ (T.B0 × ZMod L) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
  obtain ⟨hHBd, hHXd, hHZd⟩ := bundle_dual_reindex_eq T L twist
  have hker_comp : ∀ x, bundleHZ T L twist *ᵥ x = 0 →
      bundleHX T.dual L (fun κ => (twist κ).dual) *ᵥ (x ∘ eQ) = 0 := fun x hx => funext fun r' => by
    have : (bundleHX T.dual L (fun κ => (twist κ).dual) *ᵥ (x ∘ eQ)) r' =
        (bundleHZ T L twist *ᵥ x) (eX r') := by
      simp only [mulVec, dotProduct, hHXd]
      exact Equiv.sum_comp eQ (fun c => bundleHZ T L twist (eX r') c * x c)
    rw [this, hx]; rfl
  refine ⟨bundle_HX_mul_HZ_T_zero T L twist,
    cycle_fibre_Z_lower T L hL twist,
    cycle_fibre_Z_upper T L hL twist,
    fun ΔBT h => by
      obtain ⟨x', hx'_ker, hx'_ge⟩ :=
        cycle_fibre_Z_lower T.dual L hL (fun κ => (twist κ).dual) ΔBT (hHBd ▸ h)
      refine ⟨x' ∘ eQ.symm, funext fun r => ?_,
        reindex_classBarrierGe (bundleHZ T L twist) (bundleHX T L twist)
          (bundleHX T.dual L (fun κ => (twist κ).dual)) (bundleHZ T.dual L (fun κ => (twist κ).dual))
          eX eZ eQ hHXd hHZd x' ΔBT hx'_ge⟩
      have : (bundleHZ T L twist *ᵥ (x' ∘ eQ.symm)) r =
          (bundleHX T.dual L (fun κ => (twist κ).dual) *ᵥ x') (eX.symm r) := by
        simp only [mulVec, dotProduct]
        calc ∑ c : (T.B1 × ZMod L) ⊕ (T.B0 × ZMod L), bundleHZ T L twist r c * x' (eQ.symm c)
            = ∑ c' : (T.B0 × ZMod L) ⊕ (T.B1 × ZMod L), bundleHZ T L twist r (eQ c') * x' (eQ.symm (eQ c')) :=
              (Equiv.sum_comp eQ _).symm
          _ = ∑ c' : (T.B0 × ZMod L) ⊕ (T.B1 × ZMod L),
                bundleHX T.dual L (fun κ => (twist κ).dual) (eX.symm r) c' * x' c' :=
              Finset.sum_congr rfl fun c' _ => by
                rw [Equiv.symm_apply_apply, hHXd (eX.symm r) c', Equiv.apply_symm_apply]
      rw [this, hx'_ker]; rfl,
    fun ΔBT hbase x hx =>
      reindex_classBarrierLe (bundleHZ T L twist) (bundleHX T L twist)
        (bundleHX T.dual L (fun κ => (twist κ).dual)) (bundleHZ T.dual L (fun κ => (twist κ).dual))
        eX eZ eQ hHXd hHZd x (max 2 (ΔBT + T.rB))
        (cycle_fibre_Z_upper T.dual L hL (fun κ => (twist κ).dual) ΔBT (hHBd ▸ hbase) (x ∘ eQ) (hker_comp x hx)),
    cycle_fibre_Z_zero_ker T L hL twist,
    fun hker0 x hx =>
      reindex_classBarrierLe (bundleHZ T L twist) (bundleHX T L twist)
        (bundleHX T.dual L (fun κ => (twist κ).dual)) (bundleHZ T.dual L (fun κ => (twist κ).dual))
        eX eZ eQ hHXd hHZd x 2
        (cycle_fibre_Z_zero_ker T.dual L hL (fun κ => (twist κ).dual) (hHBd ▸ hker0) (x ∘ eQ) (hker_comp x hx))⟩

/-! ## Lemma 23 & Corollary 24 -/
lemma trivial_barrier_le_rows {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (z : n → ZMod 2) : HasBarrierLe H z (Fintype.card m) := by
  obtain ⟨p, hp⟩ := exists_flipPath 0 z
  exact ⟨p, hp, fun y _ => vecWt_le_card (H *ᵥ y)⟩

lemma exists_exact_logical_dist {mX mZ n : Type}
    [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (hex : ∃ z, HX *ᵥ z = 0 ∧ ∀ v, HZᵀ *ᵥ v ≠ z) :
    ∃ d, IsExactLogicalDist HX HZ d := by
  classical
  have hP : ∃ d : ℕ, ∃ z, (HX *ᵥ z = 0 ∧ ∀ v, HZᵀ *ᵥ v ≠ z) ∧ vecWt z = d :=
    let ⟨z, hz⟩ := hex; ⟨vecWt z, z, hz, rfl⟩
  let d := Nat.find hP
  refine ⟨d, Nat.find_spec hP, fun z hz => Nat.find_min' hP ⟨z, hz, rfl⟩⟩

lemma css_rank_symmetry {mX mZ n : Type}
    [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (hcomm : HX * HZᵀ = 0) :
    0 < cssNumLogicals HX HZ → ∃ x, HZ *ᵥ x = 0 ∧ ∀ w, HXᵀ *ᵥ w ≠ x := by
  intro hpos
  have hsubZ : LinearMap.range HZᵀ.mulVecLin ≤ LinearMap.ker HX.mulVecLin := by
    rintro _ ⟨v, rfl⟩; show HX *ᵥ (HZᵀ *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hcomm, Matrix.zero_mulVec]
  have hsubX : LinearMap.range HXᵀ.mulVecLin ≤ LinearMap.ker HZ.mulVecLin := by
    rintro _ ⟨w, rfl⟩; show HZ *ᵥ (HXᵀ *ᵥ w) = 0
    have hT : HZ * HXᵀ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hcomm
    rw [Matrix.mulVec_mulVec, hT, Matrix.zero_mulVec]
  have hK_eq : cssNumLogicals HX HZ + Module.finrank (ZMod 2) (LinearMap.range HZᵀ.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker HX.mulVecLin) := by
    have h := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype)
    have hcomap : Module.finrank (ZMod 2)
        ((LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype) =
        Module.finrank (ZMod 2) (LinearMap.range HZᵀ.mulVecLin) := by
      let e : ((LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype) ≃ₗ[ZMod 2]
          LinearMap.range HZᵀ.mulVecLin :=
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun y => ⟨⟨y.val, hsubZ y.property⟩, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    simpa [cssNumLogicals, hcomap] using h
  have hKX_eq : cssNumLogicals HZ HX + Module.finrank (ZMod 2) (LinearMap.range HXᵀ.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker HZ.mulVecLin) := by
    have h := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range HXᵀ.mulVecLin).comap (LinearMap.ker HZ.mulVecLin).subtype)
    have hcomap : Module.finrank (ZMod 2)
        ((LinearMap.range HXᵀ.mulVecLin).comap (LinearMap.ker HZ.mulVecLin).subtype) =
        Module.finrank (ZMod 2) (LinearMap.range HXᵀ.mulVecLin) := by
      let e : ((LinearMap.range HXᵀ.mulVecLin).comap (LinearMap.ker HZ.mulVecLin).subtype) ≃ₗ[ZMod 2]
          LinearMap.range HXᵀ.mulVecLin :=
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun y => ⟨⟨y.val, hsubX y.property⟩, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    simpa [cssNumLogicals, hcomap] using h
  have hrkX : Module.finrank (ZMod 2) (LinearMap.range HX.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range HXᵀ.mulVecLin) := by
    simpa [Matrix.rank] using Matrix.rank_transpose HX |>.symm
  have hrkZ : Module.finrank (ZMod 2) (LinearMap.range HZ.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range HZᵀ.mulVecLin) := by
    simpa [Matrix.rank] using Matrix.rank_transpose HZ |>.symm
  have hrnX := LinearMap.finrank_range_add_finrank_ker HX.mulVecLin
  have hrnZ := LinearMap.finrank_range_add_finrank_ker HZ.mulVecLin
  have hKX_pos : 0 < cssNumLogicals HZ HX := by omega
  obtain ⟨q, hq_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hKX_pos
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨x.val, x.property, fun w hw => hq_ne ?_⟩
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨w, hw⟩

/-- **Lemma 23 & Corollary 24 (Consequences for Cycle-Fibre Bundles).** -/
theorem cycle_fibre_corollaries_proof (T : TannerBase) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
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
       (∃ z, HX *ᵥ z = 0 ∧ (∀ v, HZᵀ *ᵥ v ≠ z) ∧ HasClassBarrierLe HX HZ z 2))) := by
  have hthm := cycle_fibre_barrier_proof T L hL twist
  have hcomm : bundleHX T L twist * (bundleHZ T L twist)ᵀ = 0 := hthm.1
  refine ⟨hthm.2.2.1 (Fintype.card T.B0) (fun u _ => trivial_barrier_le_rows T.checkMat u),
    hthm.2.2.2.2.1 (Fintype.card T.B1) (fun w _ => trivial_barrier_le_rows T.checkMatᵀ w),
    ?_, ?_⟩
  · -- Lemma 23: expanding base barrier
    intro α β hα hβ hexp u hu hne p hp
    have hu_gt : β * (Fintype.card T.B1 : ℝ) < (vecWt u : ℝ) := by
      by_contra hle; push Not at hle
      have h0 := hexp u hle; rw [hu, vecWt_zero, Nat.cast_zero] at h0
      have hpos : (0 : ℝ) < (vecWt u : ℝ) := by exact_mod_cast (vecWt_pos_iff u).mpr hne
      nlinarith
    let k := Nat.floor (β * (Fintype.card T.B1 : ℝ))
    have hk_le : (k : ℝ) ≤ β * (Fintype.card T.B1 : ℝ) := Nat.floor_le (by linarith)
    have hk_le_u : k ≤ vecWt u := by exact_mod_cast (le_trans hk_le (le_of_lt hu_gt))
    obtain ⟨w, hw, hwk⟩ := isFlipPath_intermediate_wt hp (k := k) (Or.inl ⟨by rw [vecWt_zero]; omega, hk_le_u⟩)
    refine ⟨w, hw, ?_⟩
    have := hexp w (by rw [hwk]; exact hk_le)
    rwa [hwk] at this
  · -- Corollary 24(d),(e)
    intro hKpos
    set HB := T.checkMat; set HX := bundleHX T L twist; set HZ := bundleHZ T L twist
    set K := cssNumLogicals HX HZ
    have hpi := fibre_integration_props T L hL twist
    -- Step 1: K ≤ nB + mB via spanning set [lift(b_i)] and [{c} × F1]
    have hK_le : K ≤ Fintype.card T.B1 + Fintype.card T.B0 := by
      let B := Module.finBasis (ZMod 2) (LinearMap.ker HB.mulVecLin)
      let d := Module.finrank (ZMod 2) (LinearMap.ker HB.mulVecLin)
      have hlift : ∀ i : Fin d, ∃ z : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2,
          HX *ᵥ z = 0 ∧ bundlePi1 T L z = (B i).val := fun i => by
        obtain ⟨z, _, hsyn, hpi_z⟩ := cycle_fibre_lift T L hL twist (B i).val
        refine ⟨z, funext fun ⟨c, f⟩ => ?_, hpi_z⟩
        have hc := hsyn c
        have hBi : (T.checkMat *ᵥ (B i).val) c = 0 := congrFun (B i).property c
        rw [hBi] at hc; simp at hc
        exact congrFun ((vecWt_eq_zero_iff _).mp hc) f
      choose liftB hliftB_ker hliftB_pi using hlift
      let gens : Fin d ⊕ T.B0 → (LinearMap.ker HX.mulVecLin ⧸
          (LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype)
        | Sum.inl i => Submodule.Quotient.mk ⟨liftB i, hliftB_ker i⟩
        | Sum.inr c => Submodule.Quotient.mk ⟨fibreLoop T L c, fibreLoop_ker T L hL twist c⟩
      let φ : ((Fin d ⊕ T.B0) → ZMod 2) →ₗ[ZMod 2]
          (LinearMap.ker HX.mulVecLin ⧸
            (LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype) :=
        { toFun := fun coeff => ∑ x : Fin d ⊕ T.B0, coeff x • gens x
          map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r a => by simp [Finset.smul_sum, mul_smul] }
      have hsurj : Function.Surjective φ := by
        intro q
        obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hu_ker : bundlePi1 T L z ∈ LinearMap.ker HB.mulVecLin := by
          show HB *ᵥ bundlePi1 T L z = 0
          rw [← hpi.1 z, show bundleHX T L twist *ᵥ z = 0 from hz, map_zero]
        let α := B.repr ⟨bundlePi1 T L z, hu_ker⟩
        have hα_sum : (∑ i : Fin d, α i • (B i).val) = bundlePi1 T L z := by
          have h := B.sum_repr ⟨bundlePi1 T L z, hu_ker⟩
          calc (∑ i : Fin d, α i • (B i).val)
              = (∑ i : Fin d, α i • B i).val := by simp
            _ = (⟨bundlePi1 T L z, hu_ker⟩ : LinearMap.ker HB.mulVecLin).val := congrArg Subtype.val h
        let zrem := z + ∑ i : Fin d, α i • liftB i
        have hzrem_ker : HX *ᵥ zrem = 0 := by
          rw [Matrix.mulVec_add, show HX *ᵥ z = 0 from hz, zero_add]
          show HX.mulVecLin (∑ i : Fin d, α i • liftB i) = 0
          rw [map_sum]
          exact Finset.sum_eq_zero fun i _ => by rw [map_smul, show HX.mulVecLin (liftB i) = 0 from hliftB_ker i, smul_zero]
        have hzrem_pi : bundlePi1 T L zrem = 0 := by
          rw [map_add, map_sum]
          have : (∑ i : Fin d, bundlePi1 T L (α i • liftB i)) = bundlePi1 T L z := by
            simp_rw [map_smul, hliftB_pi]; exact hα_sum
          rw [this]; exact funext fun b => zmod2_add_self _
        obtain ⟨lam, v, hzrem_eq⟩ := cycle_fibre_classes T L hL twist zrem hzrem_ker hzrem_pi
        refine ⟨Sum.elim (fun i => α i) lam, ?_⟩
        have hsub_eq : (⟨z, hz⟩ : LinearMap.ker HX.mulVecLin) -
            ((∑ i : Fin d, α i • ⟨liftB i, hliftB_ker i⟩) +
             (∑ c : T.B0, lam c • ⟨fibreLoop T L c, fibreLoop_ker T L hL twist c⟩)) ∈
            (LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype := by
          refine ⟨v, ?_⟩
          ext col
          have h1 := congrFun hzrem_eq col
          simp only [zrem, Pi.add_apply, Finset.sum_apply, Pi.smul_apply] at h1
          simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, Submodule.coe_add,
            Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply,
            Finset.sum_apply, Pi.smul_apply]
          change (HZᵀ *ᵥ v) col = z col - ((∑ i : Fin d, α i • liftB i col) +
            (∑ c : T.B0, lam c • fibreLoop T L c col))
          rw [zmod2_sub, show z col + ((∑ i : Fin d, α i • liftB i col) +
              (∑ c : T.B0, lam c • fibreLoop T L c col)) =
            (z col + ∑ i : Fin d, α i • liftB i col) + ∑ c : T.B0, lam c • fibreLoop T L c col by ring,
            h1, show (∑ c : T.B0, lam c • fibreLoop T L c col) + (HZᵀ *ᵥ v) col +
              ∑ c : T.B0, lam c • fibreLoop T L c col =
            (HZᵀ *ᵥ v) col + ((∑ c : T.B0, lam c • fibreLoop T L c col) +
              ∑ c : T.B0, lam c • fibreLoop T L c col) by ring, zmod2_add_self, add_zero]
        have hq0 := (Submodule.Quotient.eq _).mpr hsub_eq
        let Q : Submodule (ZMod 2) (LinearMap.ker HX.mulVecLin) :=
          (LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype
        have hstep_mk : Q.mkQ ⟨z, hz⟩ =
            Q.mkQ ((∑ i : Fin d, α i • ⟨liftB i, hliftB_ker i⟩) +
              (∑ c : T.B0, lam c • ⟨fibreLoop T L c, fibreLoop_ker T L hL twist c⟩)) := hq0
        rw [map_add, map_sum, map_sum] at hstep_mk
        symm
        change Q.mkQ ⟨z, hz⟩ = ∑ x : Fin d ⊕ T.B0, Sum.elim (fun i => α i) lam x • gens x
        rw [Fintype.sum_sum_type]
        simpa only [map_smul, Submodule.mkQ_apply, Sum.elim_inl, Sum.elim_inr, gens] using hstep_mk
      have hcard_le : K ≤ Fintype.card (Fin d ⊕ T.B0) := by
        calc K = Module.finrank (ZMod 2) (LinearMap.ker HX.mulVecLin ⧸
                (LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype) := rfl
          _ ≤ Module.finrank (ZMod 2) ((Fin d ⊕ T.B0) → ZMod 2) :=
              LinearMap.finrank_le_finrank_of_surjective hsurj
          _ = Fintype.card (Fin d ⊕ T.B0) := by simp
      have hd_le : d ≤ Fintype.card T.B1 := by
        calc d ≤ Module.finrank (ZMod 2) (T.B1 → ZMod 2) := Submodule.finrank_le _
          _ = Fintype.card T.B1 := by simp
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard_le
      omega
    -- Step 2: Obtain exact distances dX, dZ (guaranteed nonempty by hKpos and rank symmetry)
    have hexZ : ∃ z, HX *ᵥ z = 0 ∧ ∀ v, HZᵀ *ᵥ v ≠ z := by
      obtain ⟨q, hq_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hKpos
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨z.val, z.property, fun v hv => hq_ne ?_⟩
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨v, hv⟩
    have hexX := css_rank_symmetry HX HZ hcomm hKpos
    obtain ⟨dZ, hdZ⟩ := exists_exact_logical_dist HX HZ hexZ
    obtain ⟨dX, hdX⟩ := exists_exact_logical_dist HZ HX hexX
    -- Step 3: X-sector loops {b} × F0 have weight L, lie in ker HZ, and have barrier ≤ 2
    let xLoop (b : T.B1) : ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2
      | Sum.inl (b', _) => if b' = b then 1 else 0
      | Sum.inr _ => 0
    have hxLoop_wt : ∀ b : T.B1, vecWt (xLoop b) = L := fun b => by
      unfold vecWt
      refine Finset.card_bij (fun col _ => match col with | Sum.inl (_, f) => f | Sum.inr _ => 0)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · rintro (⟨b₁, f₁⟩ | _) h₁ (⟨b₂, f₂⟩ | _) h₂ hf
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, xLoop, ne_eq,
            ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h₁ h₂
          exact congrArg Sum.inl (Prod.ext (h₁.trans h₂.symm) hf)
        · simp [xLoop] at h₂
        · simp [xLoop] at h₁
        · simp [xLoop] at h₁
      · intro f _; exact ⟨Sum.inl (b, f), by simp [xLoop], rfl⟩
    have hxLoop_ker : ∀ b : T.B1, HZ *ᵥ xLoop b = 0 := fun b => by
      ext ⟨b', g⟩
      simp only [mulVec, dotProduct, HZ, bundleHZ, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, xLoop, mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply]
      by_cases hb : b' = b
      · subst hb
        rw [Finset.sum_eq_single b' (fun b'' _ hne => Finset.sum_eq_zero fun f _ => by simp [hne.symm]) (by simp)]
        simp only [ite_true, mul_one]
        have hs := cycBdry_sum_zero hL (Pi.single g (1 : ZMod 2))
        have heq : (fun f : ZMod L => (cycBdry L *ᵥ Pi.single g 1) f) = fun f => cycBdry L f g :=
          funext fun f => by
            simp only [mulVec, dotProduct]
            rw [Finset.sum_eq_single g (fun g' _ hne => by simp [Pi.single_eq_of_ne hne]) (by simp)]
            simp
        rwa [heq] at hs
      · exact Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun f _ => by
          by_cases h1 : b' = b''
          · subst h1; simp [hb]
          · simp [h1]
    have hxLoop_bar : ∀ b : T.B1, HasBarrierLe HZ (xLoop b) 2 := fun b => by
      let eQ : ((T.dual.B1 × ZMod L) ⊕ (T.dual.B0 × ZMod L)) ≃ ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) :=
        { toFun := fun | Sum.inl (c, g) => Sum.inr (c, -g) | Sum.inr (b', f) => Sum.inl (b', -f)
          invFun := fun | Sum.inl (b', f) => Sum.inr (b', -f) | Sum.inr (c, g) => Sum.inl (c, -g)
          left_inv := fun | Sum.inl (c, g) => by simp | Sum.inr (b', f) => by simp
          right_inv := fun | Sum.inl (b', f) => by simp | Sum.inr (c, g) => by simp }
      let eX : (T.dual.B0 × ZMod L) ≃ (T.B1 × ZMod L) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
      let twD : T.dual.KE → CycleAut L := fun κ => (twist κ).dual
      obtain ⟨_, hHXd, _⟩ := bundle_dual_reindex_eq T L twist
      obtain ⟨p, hp, hpk⟩ := fibreLoop_barrier T.dual L hL twD b
      let f (w : ((T.dual.B1 × ZMod L) ⊕ (T.dual.B0 × ZMod L)) → ZMod 2) :
          ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) → ZMod 2 := w ∘ eQ.symm
      have hf_end : f (fibreLoop T.dual L b) = xLoop b := funext fun col => by
        cases col with
        | inl p =>
          rcases p with ⟨b', g⟩
          simp only [f, eQ, Function.comp_apply, Equiv.coe_fn_symm_mk, fibreLoop, xLoop]
        | inr p => rcases p with ⟨c, g⟩; simp [f, eQ, fibreLoop, xLoop]
      refine ⟨p.map f, ⟨?_, ?_, ?_⟩, fun y hy => ?_⟩
      · simp only [List.head?_map, hp.1, Option.map_some]
        exact congrArg some (funext fun col => by simp [f])
      · simp only [List.getLast?_map, hp.2.1, Option.map_some, hf_end]
      · rw [List.isChain_map]; refine hp.2.2.imp fun a b' hab => ?_
        have : f a + f b' = (a + b') ∘ eQ.symm := rfl
        rw [this, vecWt_congr_equiv eQ.symm]; exact hab
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        have hsyn : HZ *ᵥ f u = (bundleHX T.dual L twD *ᵥ u) ∘ eX.symm :=
          funext fun r => by
            simp only [Function.comp_apply, mulVec, dotProduct, f]
            have hrew : ∀ c', bundleHX T.dual L twD (eX.symm r) c' = HZ r (eQ c') := fun c' => by
              have h := hHXd (eX.symm r) c'
              have hX : eX (eX.symm r) = r := eX.apply_symm_apply r
              change bundleHX T.dual L twD (eX.symm r) c' = HZ (eX (eX.symm r)) (eQ c') at h
              rwa [hX] at h
            simp_rw [hrew]
            exact (Equiv.sum_comp eQ (fun c => HZ r c * u (eQ.symm c))).symm.trans
              (Finset.sum_congr rfl fun c' _ => by rw [Equiv.symm_apply_apply])
        rw [hsyn, vecWt_congr_equiv eX.symm]; exact hpk u hu
    -- Step 4: Case split on whether some {b} × F0 is a nontrivial X-logical
    by_cases hntX : ∃ b : T.B1, ∀ w, HXᵀ *ᵥ w ≠ xLoop b
    · obtain ⟨b, hb⟩ := hntX
      have hdX_le : dX ≤ L := by rw [← hxLoop_wt b]; exact hdX.2 (xLoop b) ⟨hxLoop_ker b, hb⟩
      refine ⟨hK_le, ⟨dX, dZ, hdX, hdZ, by
        calc K * min dX dZ ≤ (Fintype.card T.B1 + Fintype.card T.B0) * L :=
          Nat.mul_le_mul hK_le (le_trans (min_le_left _ _) hdX_le)⟩,
        Or.inl ⟨xLoop b, hxLoop_ker b, hb, classBarrierLe_of_barrierLe HZ HX (hxLoop_bar b)⟩⟩
    · push Not at hntX
      -- Every {b} × F0 ∈ rowsp HX, forcing ker HB = 0
      have hker0 : ∀ u, HB *ᵥ u = 0 → u = 0 := by
        intro u hu
        obtain ⟨z, hz_inl, hsyn, hpi_z⟩ := cycle_fibre_lift T L hL twist u
        have hz_ker : HX *ᵥ z = 0 := by
          ext ⟨c, f⟩
          have hc := hsyn c; rw [congrFun hu c] at hc; simp at hc
          exact congrFun ((vecWt_eq_zero_iff _).mp hc) f
        ext b
        obtain ⟨w, hw⟩ := hntX b
        have hdot : dotProduct (xLoop b) z = u b := by
          have : dotProduct (xLoop b) z = ∑ f : ZMod L, z (Sum.inl (b, f)) := by
            simp only [dotProduct, xLoop, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
              Finset.sum_const_zero, add_zero]
            rw [Finset.sum_eq_single b (fun b' _ hne => Finset.sum_eq_zero fun f _ => by simp [hne]) (by simp)]
            simp
          rw [this]; simpa [bundlePi1] using congrFun hpi_z b
        have h0 : dotProduct (xLoop b) z = 0 := by
          rw [← hw]
          have htr : dotProduct (HXᵀ *ᵥ w) z = dotProduct w (HX *ᵥ z) := by
            simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
          rw [htr, hz_ker, dotProduct_zero]
        rw [← hdot, h0]; rfl
      -- Since ker HB = 0, every Z-logical is in span({c} × F1) + im HZᵀ, so some {c} × F1 is nontrivial
      have hntZ : ∃ c : T.B0, ∀ v, HZᵀ *ᵥ v ≠ fibreLoop T L c := by
        by_contra hall; push Not at hall
        obtain ⟨z, hz_ker, hz_nt⟩ := hexZ
        have hpi0 : bundlePi1 T L z = 0 := hker0 _ (by rw [← hpi.1 z, hz_ker, map_zero])
        obtain ⟨lam, v₀, hz_eq⟩ := cycle_fibre_classes T L hL twist z hz_ker hpi0
        choose wc hwc using hall
        apply hz_nt (v₀ + ∑ c : T.B0, lam c • wc c)
        rw [Matrix.mulVec_add, hz_eq, add_comm ((∑ c, lam c • fibreLoop T L c))]
        congr 1
        show HZᵀ.mulVecLin (∑ c : T.B0, lam c • wc c) = _
        rw [map_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, show HZᵀ.mulVecLin (wc c) = fibreLoop T L c from hwc c]
      obtain ⟨c, hc⟩ := hntZ
      have hc_wt : vecWt (fibreLoop T L c) = L := by
        unfold vecWt
        refine Finset.card_bij (fun col _ => match col with | Sum.inr (_, g) => g | Sum.inl _ => 0)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
        · rintro (⟨_, _⟩ | ⟨c₁, g₁⟩) h₁ (⟨_, _⟩ | ⟨c₂, g₂⟩) h₂ hg
          · rw [Finset.mem_filter] at h₁; exact absurd rfl h₁.2
          · rw [Finset.mem_filter] at h₁; exact absurd rfl h₁.2
          · rw [Finset.mem_filter] at h₂; exact absurd rfl h₂.2
          · rw [Finset.mem_filter] at h₁ h₂
            have hc1 : c₁ = c := by by_contra h; exact h₁.2 (by dsimp [fibreLoop]; exact ite_eq_right h)
            have hc2 : c₂ = c := by by_contra h; exact h₂.2 (by dsimp [fibreLoop]; exact ite_eq_right h)
            exact congrArg Sum.inr (Prod.ext (hc1.trans hc2.symm) hg)
        · intro g _; exact ⟨Sum.inr (c, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fibreLoop]⟩, rfl⟩
      have hdZ_le : dZ ≤ L := by rw [← hc_wt]; exact hdZ.2 (fibreLoop T L c) ⟨fibreLoop_ker T L hL twist c, hc⟩
      refine ⟨hK_le, ⟨dX, dZ, hdX, hdZ, by
        calc K * min dX dZ ≤ (Fintype.card T.B1 + Fintype.card T.B0) * L :=
          Nat.mul_le_mul hK_le (le_trans (min_le_right _ _) hdZ_le)⟩,
        Or.inr ⟨fibreLoop T L c, fibreLoop_ker T L hL twist c, hc,
          classBarrierLe_of_barrierLe HX HZ (fibreLoop_barrier T L hL twist c)⟩⟩

end QLDPCEnergyBarrier
end
