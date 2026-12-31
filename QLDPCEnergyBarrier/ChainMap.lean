module

public import QLDPCEnergyBarrier.Basic
set_option autoImplicit false

/-!
# Chain-Map Lower Bound (Lemma 7)
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

/-- Drop consecutive duplicate elements from a list. -/
def dedupAdj {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs => if x = y then dedupAdj (y :: xs) else x :: dedupAdj (y :: xs)

lemma dedupAdj_head? {α : Type} [DecidableEq α] (l : List α) :
    (dedupAdj l).head? = l.head? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [dedupAdj]
      split_ifs with h
      · rw [ih, List.head?_cons, List.head?_cons, h]
      · rfl

lemma dedupAdj_getLast? {α : Type} [DecidableEq α] (l : List α) :
    (dedupAdj l).getLast? = l.getLast? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [dedupAdj]
      split_ifs with h
      · simpa [List.getLast?_cons_cons] using ih
      · have hne : dedupAdj (y :: ys) ≠ [] := by
          intro he
          have : (dedupAdj (y :: ys)).head? = none := by simp [he]
          rw [dedupAdj_head?] at this; simp at this
        rw [List.getLast?_cons_of_ne_nil hne, ih, List.getLast?_cons_cons]

lemma dedupAdj_mem {α : Type} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ dedupAdj l) : a ∈ l := by
  induction l with
  | nil => simp [dedupAdj] at ha
  | cons x xs ih =>
    cases xs with
    | nil => exact ha
    | cons y ys =>
      simp only [dedupAdj] at ha
      split_ifs at ha with h
      · exact List.mem_cons_of_mem x (ih ha)
      · rcases List.mem_cons.mp ha with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih hrest)

lemma dedupAdj_isChain {n : Type} [Fintype n] [DecidableEq n] (l : List (n → ZMod 2))
    (hl : l.IsChain (fun a b => vecWt (a + b) ≤ 1)) :
    (dedupAdj l).IsChain (fun a b => vecWt (a + b) = 1) := by
  induction l with
  | nil => simp [dedupAdj]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupAdj]
    | cons y ys =>
      have hch := List.isChain_cons_cons.mp hl
      simp only [dedupAdj]
      split_ifs with h
      · exact ih hch.2
      · have htail := ih hch.2
        have hhd : (dedupAdj (y :: ys)).head? = some y := dedupAdj_head? (y :: ys)
        cases hq : dedupAdj (y :: ys) with
        | nil => simp [hq] at hhd
        | cons z zs =>
          have hzy : z = y := Option.some.inj (by simpa [hq] using hhd)
          subst hzy
          rw [hq] at htail
          refine List.isChain_cons_cons.mpr ⟨?_, htail⟩
          have hne : vecWt (x + z) ≠ 0 := by
            intro h0
            have := (vecWt_eq_zero_iff (x + z)).mp h0
            exact h (funext fun i => (zmod2_add_eq_zero_iff _ _).mp (congrFun this i))
          omega

/-- **Lemma 7 (Chain-map lower bound, real threshold):** a non-increasing chain map sending
    single flips to weight `≤ 1` transfers classical energy barrier lower bounds to CSS classes. -/
theorem chain_map_lower_bound_R {E2 E1 E0 B1 B0 : Type}
    [Fintype E2] [Fintype E1] [Fintype E0] [Fintype B1] [Fintype B0]
    [DecidableEq E1] [DecidableEq B1]
    (HX : Matrix E0 E1 (ZMod 2)) (HZ : Matrix E2 E1 (ZMod 2)) (H : Matrix B0 B1 (ZMod 2))
    (π1 : (E1 → ZMod 2) →ₗ[ZMod 2] (B1 → ZMod 2))
    (π0 : (E0 → ZMod 2) →ₗ[ZMod 2] (B0 → ZMod 2))
    (hcomm : ∀ y, π0 (HX *ᵥ y) = H *ᵥ π1 y)
    (hkill : ∀ v, π1 (HZᵀ *ᵥ v) = 0)
    (hwt0 : ∀ s, vecWt (π0 s) ≤ vecWt s)
    (hwt1 : ∀ q : E1, vecWt (π1 (Pi.single q 1)) ≤ 1)
    {z : E1 → ZMod 2} {r : ℝ} (hB : HasBarrierGeR H (π1 z) r) :
    HasClassBarrierGeR HX HZ z r := by
  rintro z' ⟨v, rfl⟩ p hp
  let q := dedupAdj (p.map π1)
  have hq_path : IsFlipPath 0 (π1 z) q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [dedupAdj_head?, List.head?_map, hp.1]; simp
    · rw [dedupAdj_getLast?, List.getLast?_map, hp.2.1]; simp [map_add, hkill v]
    · refine dedupAdj_isChain (p.map π1) ?_
      rw [List.isChain_map]
      refine hp.2.2.imp fun a b hab => ?_
      obtain ⟨i, hi⟩ := (vecWt_eq_one_iff (a + b)).mp hab
      rw [← map_add, hi]; exact hwt1 i
  obtain ⟨u, hu, hru⟩ := hB q hq_path
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (dedupAdj_mem hu)
  refine ⟨y, hy, le_trans hru ?_⟩
  exact_mod_cast (show vecWt (H *ᵥ π1 y) ≤ vecWt (HX *ᵥ y) by rw [← hcomm y]; exact hwt0 _)

/-- **Lemma 7 (Chain-map lower bound, natural threshold).** -/
theorem chain_map_lower_bound {E2 E1 E0 B1 B0 : Type}
    [Fintype E2] [Fintype E1] [Fintype E0] [Fintype B1] [Fintype B0]
    [DecidableEq E1] [DecidableEq B1]
    (HX : Matrix E0 E1 (ZMod 2)) (HZ : Matrix E2 E1 (ZMod 2)) (H : Matrix B0 B1 (ZMod 2))
    (π1 : (E1 → ZMod 2) →ₗ[ZMod 2] (B1 → ZMod 2))
    (π0 : (E0 → ZMod 2) →ₗ[ZMod 2] (B0 → ZMod 2))
    (hcomm : ∀ y, π0 (HX *ᵥ y) = H *ᵥ π1 y)
    (hkill : ∀ v, π1 (HZᵀ *ᵥ v) = 0)
    (hwt0 : ∀ s, vecWt (π0 s) ≤ vecWt s)
    (hwt1 : ∀ q : E1, vecWt (π1 (Pi.single q 1)) ≤ 1)
    {z : E1 → ZMod 2} {B : ℕ} (hB : HasBarrierGe H (π1 z) B) :
    HasClassBarrierGe HX HZ z B := by
  have hR : HasBarrierGeR H (π1 z) (B : ℝ) := fun p hp =>
    let ⟨y, hy, h⟩ := hB p hp; ⟨y, hy, by exact_mod_cast h⟩
  intro z' hz' p hp
  obtain ⟨y, hy, h⟩ := chain_map_lower_bound_R HX HZ H π1 π0 hcomm hkill hwt0 hwt1 hR z' hz' p hp
  exact ⟨y, hy, by exact_mod_cast h⟩

end QLDPCEnergyBarrier
end
