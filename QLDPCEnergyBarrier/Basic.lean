module

public import QLDPCEnergyBarrier.Spec
set_option autoImplicit false

/-!
# Basic Lemmas, Concatenation (Lemma 3), Transfer (Lemma 4), and Column Weight Two (Prop. 5)
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

/-! ## Binary Arithmetic over `ZMod 2` -/
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
lemma zmod2_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl
lemma zmod2_sub (a b : ZMod 2) : a - b = a + b := by rw [sub_eq_add_neg, zmod2_neg]
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp
lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [zmod2_add_self]

/-! ## Hamming Weight -/
lemma vecWt_zero {ι : Type} [Fintype ι] : vecWt (0 : ι → ZMod 2) = 0 := by
  simp [vecWt]

lemma vecWt_eq_zero_iff {ι : Type} [Fintype ι] (v : ι → ZMod 2) : vecWt v = 0 ↔ v = 0 := by
  simp [vecWt, Finset.filter_eq_empty_iff, funext_iff]

lemma vecWt_pos_iff {ι : Type} [Fintype ι] (v : ι → ZMod 2) : 0 < vecWt v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, vecWt_eq_zero_iff]

lemma vecWt_le_card {ι : Type} [Fintype ι] (v : ι → ZMod 2) : vecWt v ≤ Fintype.card ι := by
  simpa [vecWt] using Finset.card_filter_le (Finset.univ : Finset ι) (fun i => v i ≠ 0)

lemma vecWt_congr_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : κ → ZMod 2) :
    vecWt (v ∘ e) = vecWt v := by
  unfold vecWt
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
  · intro i₁ _ i₂ _ h; exact e.injective h
  · intro k hk; refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    simpa using hk

lemma vecWt_add_le {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ZMod 2) :
    vecWt (u + v) ≤ vecWt u + vecWt v := by
  unfold vecWt
  have hsub : (Finset.univ.filter fun i => (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i => u i ≠ 0) ∪ (Finset.univ.filter fun i => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
    by_contra h
    have hu : u i = 0 := by by_contra hn; exact h (Or.inl hn)
    have hv : v i = 0 := by by_contra hn; exact h (Or.inr hn)
    exact hi (by simp [hu, hv])
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

lemma vecWt_sum_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset κ) (f : κ → ι → ZMod 2) :
    vecWt (fun i => ∑ k ∈ s, f k i) ≤ ∑ k ∈ s, vecWt (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : ι => (0 : ZMod 2)) = 0 from rfl, vecWt_zero]
  | insert a s ha ih =>
    have heq : (fun i => ∑ k ∈ insert a s, f k i) = f a + (fun i => ∑ k ∈ s, f k i) := by
      ext i; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact le_trans (vecWt_add_le _ _) (Nat.add_le_add_left ih _)

lemma vecWt_single {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    vecWt (Pi.single i (1 : ZMod 2)) = 1 := by
  unfold vecWt
  have heq : (Finset.univ.filter fun j => (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j ≠ 0) = {i} := by
    ext j; simp [Pi.single_apply, eq_comm]
  rw [heq, Finset.card_singleton]

lemma vecWt_eq_one_iff {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    vecWt v = 1 ↔ ∃ i, v = Pi.single i 1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      have hm : j ∈ Finset.univ.filter (fun k => v k ≠ 0) := by simp [hi]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hm
      simp [hm]
    · have hm : j ∉ Finset.univ.filter (fun k => v k ≠ 0) := by simp [hi, hji]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
      simp [Pi.single_eq_of_ne hji, hm]
  · rintro ⟨i, rfl⟩; exact vecWt_single i

lemma vecWt_add_single_of_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) (i : ι) (hi : v i = 0) :
    vecWt (v + Pi.single i 1) = vecWt v + 1 := by
  unfold vecWt
  have hmem : i ∉ Finset.univ.filter (fun j => v j ≠ 0) := by simp [hi]
  have heq : (Finset.univ.filter fun j => (v + (Pi.single i (1 : ZMod 2) : ι → ZMod 2)) j ≠ 0) =
      insert i (Finset.univ.filter fun j => v j ≠ 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Pi.add_apply]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  rw [heq, Finset.card_insert_of_notMem hmem]

lemma vecWt_add_single_of_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) (i : ι) (hi : v i = 1) :
    vecWt (v + Pi.single i 1) + 1 = vecWt v := by
  have h := vecWt_add_single_of_zero (v + Pi.single i 1) i (by simp [hi, zmod2_add_self])
  have hback : v + Pi.single i 1 + Pi.single i 1 = v := by
    ext j; simp [add_assoc, zmod2_add_self]
  simpa [hback] using h.symm

lemma vecWt_step_pm_one {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → ZMod 2)
    (h : vecWt (a + b) = 1) : vecWt b = vecWt a + 1 ∨ vecWt a = vecWt b + 1 := by
  obtain ⟨i, hi⟩ := (vecWt_eq_one_iff (a + b)).mp h
  have hb : b = a + Pi.single i 1 := by
    ext j
    have hj := congrFun hi j
    simp only [Pi.add_apply] at hj ⊢
    calc b j = (a j + a j) + b j := by rw [zmod2_add_self, zero_add]
      _ = a j + (a j + b j) := by rw [add_assoc]
      _ = a j + (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j := by rw [hj]
  subst hb
  rcases zmod2_cases (a i) with h0 | h1
  · left; exact vecWt_add_single_of_zero a i h0
  · right; exact (vecWt_add_single_of_one a i h1).symm

lemma vecWt_le_mul_of_mem {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι → ZMod 2) (s : Finset κ) (c : ℕ) (hc : ∀ k ∈ s, vecWt (f k) ≤ c) :
    ∑ k ∈ s, vecWt (f k) ≤ c * s.card := by
  calc ∑ k ∈ s, vecWt (f k) ≤ ∑ _k ∈ s, c := Finset.sum_le_sum hc
    _ = s.card * c := by simp
    _ = c * s.card := mul_comm _ _

lemma vecWt_kron_vec {α β : Type} [Fintype α] [Fintype β]
    (x : α → ZMod 2) (y : β → ZMod 2) :
    vecWt (fun p : α × β => x p.1 * y p.2) = vecWt x * vecWt y := by
  unfold vecWt
  have heq : (Finset.univ.filter fun p : α × β => x p.1 * y p.2 ≠ 0) =
      (Finset.univ.filter fun a => x a ≠ 0) ×ˢ (Finset.univ.filter fun b => y b ≠ 0) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · intro h; exact ⟨fun h0 => h (by simp [h0]), fun h0 => h (by simp [h0])⟩
    · rintro ⟨ha, hb⟩; rw [zmod2_ne_zero_iff] at ha hb; simp [ha, hb]
  rw [heq, Finset.card_product]

lemma vecWt_mulVec_le_colWt {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n (ZMod 2)) (c : ℕ) (hc : colWtLe M c) (v : n → ZMod 2) :
    vecWt (M *ᵥ v) ≤ c * vecWt v := by
  let supp := Finset.univ.filter fun j : n => v j ≠ 0
  have hmv : M *ᵥ v = fun i => ∑ j ∈ supp, M i j := by
    ext i
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j ≠ 0)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j => ¬v j ≠ 0), M i j * v j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [hj]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hj
    rw [hj, mul_one]
  rw [hmv]
  calc vecWt (fun i => ∑ j ∈ supp, M i j)
      ≤ ∑ j ∈ supp, vecWt (fun i => M i j) := vecWt_sum_le supp (fun j i => M i j)
    _ ≤ c * supp.card := vecWt_le_mul_of_mem (fun j i => M i j) supp c (fun j _ => hc j)
    _ = c * vecWt v := rfl

lemma rowWtLe_mul {m' m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m' m (ZMod 2)) (H : Matrix m n (ZMod 2)) (wM wH : ℕ)
    (hM : rowWtLe M wM) (hH : rowWtLe H wH) : rowWtLe (M * H) (wM * wH) := by
  intro i
  have hrow : (M * H) i = Hᵀ *ᵥ (M i) := by
    ext k; simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [hrow]
  have h := le_trans (vecWt_mulVec_le_colWt Hᵀ wH (fun j => hH j) (M i))
    (Nat.mul_le_mul_left wH (hM i))
  rwa [mul_comm] at h

lemma colWtLe_mul {m' m n : Type} [Fintype m'] [Fintype m] [DecidableEq m'] [DecidableEq m]
    (M : Matrix m' m (ZMod 2)) (H : Matrix m n (ZMod 2)) (cM cH : ℕ)
    (hM : colWtLe M cM) (hH : colWtLe H cH) : colWtLe (M * H) (cM * cH) := by
  intro j
  have hcol : (fun i => (M * H) i j) = M *ᵥ (fun k => H k j) := by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  exact le_trans (vecWt_mulVec_le_colWt M cM hM _) (Nat.mul_le_mul_left cM (hH j))

lemma vecWt_add_one_eq_card_sub {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    vecWt ((fun _ : ι => (1 : ZMod 2)) + v) = Fintype.card ι - vecWt v := by
  unfold vecWt
  have heq : (Finset.univ.filter fun i => ((fun _ : ι => (1 : ZMod 2)) + v) i ≠ 0) =
      (Finset.univ.filter fun i => v i ≠ 0)ᶜ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Pi.add_apply]
    rcases zmod2_cases (v i) with h0 | h1
    · simp [h0]
    · simp [h1, zmod2_add_self]
  rw [heq, Finset.card_compl]

lemma vecWt_finset_ind {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    vecWt (fun i : ι => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
  unfold vecWt
  have heq : (Finset.univ.filter fun i => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
    ext i; simp
  rw [heq]

/-! ## Single-Flip Paths and Concatenation (Lemma 3) -/
lemma isFlipPath_refl {n : Type} [Fintype n] (y : n → ZMod 2) : IsFlipPath y y [y] :=
  ⟨rfl, rfl, List.isChain_singleton y⟩

lemma isFlipPath_nonempty {n : Type} [Fintype n] {y z : n → ZMod 2} {p : List (n → ZMod 2)}
    (hp : IsFlipPath y z p) : p ≠ [] := by
  rintro rfl; simp [IsFlipPath] at hp

lemma isFlipPath_head_mem {n : Type} [Fintype n] {y z : n → ZMod 2} {p : List (n → ZMod 2)}
    (hp : IsFlipPath y z p) : y ∈ p :=
  List.mem_of_head? hp.1

lemma isFlipPath_last_mem {n : Type} [Fintype n] {y z : n → ZMod 2} {p : List (n → ZMod 2)}
    (hp : IsFlipPath y z p) : z ∈ p :=
  List.mem_of_getLast? hp.2.1

lemma isFlipPath_map_add {n : Type} [Fintype n] (c : n → ZMod 2) {y z : n → ZMod 2}
    {p : List (n → ZMod 2)} (hp : IsFlipPath y z p) :
    IsFlipPath (c + y) (c + z) (p.map (c + ·)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [List.head?_map, hp.1]
  · simp [List.getLast?_map, hp.2.1]
  · rw [List.isChain_map]
    refine hp.2.2.imp fun a b hab => ?_
    have : c + a + (c + b) = a + b := by
      ext i; simp only [Pi.add_apply]
      calc c i + a i + (c i + b i) = (c i + c i) + (a i + b i) := by ring
        _ = a i + b i := by simp [zmod2_add_self]
    rwa [this]

lemma isFlipPath_append {n : Type} [Fintype n] {x y z : n → ZMod 2}
    {p q : List (n → ZMod 2)} (hp : IsFlipPath x y p) (hq : IsFlipPath y z q) :
    IsFlipPath x z (p ++ q.tail) := by
  cases q with
  | nil => simp [IsFlipPath] at hq
  | cons hd tl =>
    have hhd : hd = y := Option.some.inj (by simpa using hq.1)
    subst hd
    cases tl with
    | nil =>
      have hyz : y = z := Option.some.inj (by simpa using hq.2.1)
      subst hyz; simpa using hp
    | cons hd2 tl2 =>
      refine ⟨?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ (isFlipPath_nonempty hp)]; exact hp.1
      · simp only [List.tail_cons]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using hq.2.1
      · simp only [List.tail_cons]
        have hchq := List.isChain_cons_cons.mp hq.2.2
        refine List.IsChain.append hp.2.2 hchq.2 ?_
        intro a ha b hb
        have hay : a = y := Option.some.inj (by rw [← hp.2.1]; exact ha.symm)
        have hbh : b = hd2 := Option.some.inj (by simpa using hb.symm)
        subst hay; subst hbh; exact hchq.1

lemma exists_flipPath {n : Type} [Fintype n] [DecidableEq n] (y z : n → ZMod 2) :
    ∃ p, IsFlipPath y z p := by
  suffices h : ∀ (d : ℕ) (a b : n → ZMod 2), vecWt (a + b) = d → ∃ p, IsFlipPath a b p from
    h (vecWt (y + z)) y z rfl
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := funext fun i => (zmod2_add_eq_zero_iff _ _).mp (congrFun ((vecWt_eq_zero_iff _).mp hab) i)
    subst this; exact ⟨[a], isFlipPath_refl a⟩
  | succ k ih =>
    intro a b hab
    have hne : vecWt (a + b) ≠ 0 := by omega
    have hpos : (Finset.univ.filter fun i => (a + b) i ≠ 0).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨i, hi⟩ := hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hi
    let a' : n → ZMod 2 := a + Pi.single i 1
    have hstep : vecWt (a + a') = 1 := by
      have : a + a' = Pi.single i 1 := by ext j; simp [a', ← add_assoc, zmod2_add_self]
      rw [this, vecWt_single]
    have hdec : vecWt (a' + b) = k := by
      have hrew : a' + b = (a + b) + Pi.single i 1 := by ext j; simp only [a', Pi.add_apply]; ring
      have h1 := vecWt_add_single_of_one (a + b) i hi
      rw [← hrew, hab] at h1; omega
    obtain ⟨p, hp⟩ := ih a' b hdec
    refine ⟨a :: p, rfl, ?_, ?_⟩
    · cases p with
      | nil => exact absurd rfl (isFlipPath_nonempty hp)
      | cons hd tl => simpa using hp.2.1
    · cases p with
      | nil => exact absurd rfl (isFlipPath_nonempty hp)
      | cons hd tl =>
        have hhd : hd = a' := Option.some.inj (by simpa using hp.1)
        subst hd; exact List.isChain_cons_cons.mpr ⟨hstep, hp.2.2⟩

lemma isFlipPath_intermediate_wt {n : Type} [Fintype n] [DecidableEq n]
    {y z : n → ZMod 2} {p : List (n → ZMod 2)} (hp : IsFlipPath y z p)
    {k : ℕ} (hk : (vecWt y ≤ k ∧ k ≤ vecWt z) ∨ (vecWt z ≤ k ∧ k ≤ vecWt y)) :
    ∃ w ∈ p, vecWt w = k := by
  have haux : ∀ (l : List (n → ZMod 2)) (a b : n → ZMod 2),
      l.head? = some a → l.getLast? = some b →
      l.IsChain (fun u v => vecWt (u + v) = 1) →
      ((vecWt a ≤ k ∧ k ≤ vecWt b) ∨ (vecWt b ≤ k ∧ k ≤ vecWt a)) →
      ∃ w ∈ l, vecWt w = k := by
    intro l
    induction l with
    | nil => intro _ _ ha; simp at ha
    | cons x xs ih =>
      intro a b ha hb hch hbk
      have hxa : x = a := Option.some.inj (by simpa using ha)
      subst x
      cases xs with
      | nil =>
        have hxb : a = b := Option.some.inj (by simpa using hb)
        subst hxb
        have hwk : vecWt a = k := by omega
        exact ⟨a, by simp, hwk⟩
      | cons x2 xs2 =>
        have hch' := List.isChain_cons_cons.mp hch
        by_cases heq : vecWt a = k
        · exact ⟨a, by simp, heq⟩
        · have hstep := vecWt_step_pm_one a x2 hch'.1
          have hbk2 : (vecWt x2 ≤ k ∧ k ≤ vecWt b) ∨ (vecWt b ≤ k ∧ k ≤ vecWt x2) := by omega
          obtain ⟨w, hw, hwk⟩ := ih x2 b rfl (by simpa using hb) hch'.2 hbk2
          exact ⟨w, List.mem_cons_of_mem a hw, hwk⟩
  exact haux p y z hp.1 hp.2.1 hp.2.2 hk

lemma hasBarrierLe_zero {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) : HasBarrierLe H 0 0 :=
  ⟨[0], isFlipPath_refl 0, by simp [vecWt_zero]⟩

lemma hasBarrierLe_mono {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) {z : n → ZMod 2} {B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    (hb : HasBarrierLe H z B₁) : HasBarrierLe H z B₂ :=
  let ⟨p, hp, hpk⟩ := hb; ⟨p, hp, fun y hy => le_trans (hpk y hy) h⟩

/-- **Lemma 3 (Concatenation):** if `z₁ ∈ ker H`, then `E_H(z₁ + z₂) ≤ max(E_H(z₁), E_H(z₂))`. -/
theorem barrier_concat {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) {z₁ z₂ : n → ZMod 2} {B₁ B₂ : ℕ}
    (hk : H *ᵥ z₁ = 0) (h₁ : HasBarrierLe H z₁ B₁) (h₂ : HasBarrierLe H z₂ B₂) :
    HasBarrierLe H (z₁ + z₂) (max B₁ B₂) := by
  obtain ⟨p₁, hp₁, hpk₁⟩ := h₁
  obtain ⟨p₂, hp₂, hpk₂⟩ := h₂
  have hp₂' : IsFlipPath z₁ (z₁ + z₂) (p₂.map (z₁ + ·)) := by
    simpa [add_zero] using isFlipPath_map_add z₁ hp₂
  refine ⟨p₁ ++ (p₂.map (z₁ + ·)).tail, isFlipPath_append hp₁ hp₂', fun y hy => ?_⟩
  rcases List.mem_append.mp hy with hy₁ | hy₂
  · exact le_trans (hpk₁ y hy₁) (le_max_left _ _)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail hy₂)
    rw [Matrix.mulVec_add, hk, zero_add]
    exact le_trans (hpk₂ u hu) (le_max_right _ _)

lemma barrier_finset_sum_le {m n ι : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (s : Finset ι) (f : ι → n → ZMod 2) (B : ℕ)
    (hker : ∀ k ∈ s, H *ᵥ f k = 0) (hb : ∀ k ∈ s, HasBarrierLe H (f k) B) :
    HasBarrierLe H (∑ k ∈ s, f k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBarrierLe_mono H (Nat.zero_le B) (hasBarrierLe_zero H)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hb a (Finset.mem_insert_self a s)
    have h2 := ih (fun k hk => hker k (Finset.mem_insert_of_mem hk))
                  (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    simpa [max_self] using barrier_concat H (hker a (Finset.mem_insert_self a s)) h1 h2

lemma classBarrierLe_of_barrierLe {mX mZ n : Type} [Fintype mX] [Fintype mZ] [Fintype n]
    [DecidableEq n] (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    {z : n → ZMod 2} {B : ℕ} (hb : HasBarrierLe HX z B) : HasClassBarrierLe HX HZ z B :=
  ⟨z, ⟨0, by simp⟩, hb⟩

lemma classBarrierLe_add_stab {mX mZ n : Type} [Fintype mX] [Fintype mZ] [Fintype n]
    [DecidableEq n] (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    {z : n → ZMod 2} (v : mZ → ZMod 2) {B : ℕ} (hb : HasClassBarrierLe HX HZ z B) :
    HasClassBarrierLe HX HZ (z + HZᵀ *ᵥ v) B := by
  obtain ⟨z', ⟨w, rfl⟩, hbz⟩ := hb
  refine ⟨z + HZᵀ *ᵥ w, ⟨v + w, ?_⟩, hbz⟩
  rw [Matrix.mulVec_add]; ext i
  simp only [Pi.add_apply]
  calc z i + (HZᵀ *ᵥ w) i
      = z i + ((HZᵀ *ᵥ v) i + (HZᵀ *ᵥ v) i) + (HZᵀ *ᵥ w) i := by simp [zmod2_add_self]
    _ = z i + (HZᵀ *ᵥ v) i + ((HZᵀ *ᵥ v) i + (HZᵀ *ᵥ w) i) := by ring

lemma classBarrierLe_concat {mX mZ n : Type} [Fintype mX] [Fintype mZ] [Fintype n]
    [DecidableEq n] (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (hcomm : HX * HZᵀ = 0) {z₁ z₂ : n → ZMod 2} {B₁ B₂ : ℕ}
    (hk₁ : HX *ᵥ z₁ = 0) (h₁ : HasClassBarrierLe HX HZ z₁ B₁)
    (h₂ : HasClassBarrierLe HX HZ z₂ B₂) :
    HasClassBarrierLe HX HZ (z₁ + z₂) (max B₁ B₂) := by
  obtain ⟨z₁', ⟨v₁, rfl⟩, hbz₁⟩ := h₁
  obtain ⟨z₂', ⟨v₂, rfl⟩, hbz₂⟩ := h₂
  have hk₁' : HX *ᵥ (z₁ + HZᵀ *ᵥ v₁) = 0 := by
    rw [Matrix.mulVec_add, hk₁, Matrix.mulVec_mulVec, hcomm, Matrix.zero_mulVec, add_zero]
  refine ⟨(z₁ + HZᵀ *ᵥ v₁) + (z₂ + HZᵀ *ᵥ v₂), ⟨v₁ + v₂, ?_⟩, barrier_concat HX hk₁' hbz₁ hbz₂⟩
  rw [Matrix.mulVec_add]; ext i; simp only [Pi.add_apply]; ring

lemma classBarrierLe_finset_sum {mX mZ n ι : Type} [Fintype mX] [Fintype mZ] [Fintype n]
    [DecidableEq n] (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (hcomm : HX * HZᵀ = 0) (s : Finset ι) (f : ι → n → ZMod 2) (B : ℕ)
    (hker : ∀ k ∈ s, HX *ᵥ f k = 0) (hb : ∀ k ∈ s, HasClassBarrierLe HX HZ (f k) B) :
    HasClassBarrierLe HX HZ (∑ k ∈ s, f k) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using classBarrierLe_of_barrierLe HX HZ (hasBarrierLe_mono HX (Nat.zero_le B) (hasBarrierLe_zero HX))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hb a (Finset.mem_insert_self a s)
    have h2 := ih (fun k hk => hker k (Finset.mem_insert_of_mem hk))
                  (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    simpa [max_self] using classBarrierLe_concat HX HZ hcomm (hker a (Finset.mem_insert_self a s)) h1 h2

/-! ## Presentation Transfer (Lemma 4) -/
theorem presentation_transfer_proof {m m' n mZ : Type} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype mZ] [DecidableEq m] [DecidableEq m'] [DecidableEq n]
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
          ∀ p, IsFlipPath 0 z' p → ∃ y ∈ p, B ≤ cMinv * vecWt ((M * H) *ᵥ y))) := by
  have hfwd : ∀ e, vecWt ((M * H) *ᵥ e) ≤ cM * vecWt (H *ᵥ e) := fun e => by
    rw [← Matrix.mulVec_mulVec]; exact vecWt_mulVec_le_colWt M cM hM (H *ᵥ e)
  have hbar : ∀ z B, HasBarrierLe H z B → HasBarrierLe (M * H) z (cM * B) := by
    rintro z B ⟨p, hp, hpk⟩
    exact ⟨p, hp, fun y hy => le_trans (hfwd y) (Nat.mul_le_mul_left cM (hpk y hy))⟩
  refine ⟨hfwd, hbar, ?_, ?_⟩
  · rintro HZ z B ⟨z', hcl, hb⟩; exact ⟨z', hcl, hbar z' B hb⟩
  · intro Minv cMinv hLM hRM hMinv
    have hback : ∀ e, vecWt (H *ᵥ e) ≤ cMinv * vecWt ((M * H) *ᵥ e) := fun e => by
      have : H *ᵥ e = Minv *ᵥ ((M * H) *ᵥ e) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hLM, Matrix.one_mul]
      rw [this]; exact vecWt_mulVec_le_colWt Minv cMinv hMinv _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z; constructor
      · intro h; rw [← Matrix.one_mul H, ← hLM, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      · intro h; rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    · intro w; refine ⟨Mᵀ *ᵥ w, ?_⟩
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    · intro v; refine ⟨Minvᵀ *ᵥ v, ?_⟩
      rw [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hLM, Matrix.transpose_one, Matrix.mul_one]
    · rintro z B ⟨p, hp, hpk⟩
      exact ⟨p, hp, fun y hy => le_trans (hback y) (Nat.mul_le_mul_left cMinv (hpk y hy))⟩
    · intro z B hge p hp
      obtain ⟨y, hy, hB⟩ := hge p hp
      exact ⟨y, hy, le_trans hB (hback y)⟩
    · intro HZ z B hge z' hcl p hp
      obtain ⟨y, hy, hB⟩ := hge z' hcl p hp
      exact ⟨y, hy, le_trans hB (hback y)⟩

/-! ## Column Weight Two (Proposition 5) -/
private lemma col_wt_two_step {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (hc : colWtLe H 2) (j : n) (r : m) (hr : H r j = 1) :
    vecWt (fun i => H i j) = 1 ∧ (∀ i, H i j ≠ 0 → i = r) ∨
    ∃ r' : m, r' ≠ r ∧ H r' j = 1 ∧ ∀ i, H i j ≠ 0 → i = r ∨ i = r' := by
  have hle : vecWt (fun i => H i j) ≤ 2 := hc j
  let S := Finset.univ.filter fun i : m => H i j ≠ 0
  have hrS : r ∈ S := by simp [S, hr]
  have hrem : (S.erase r).card ≤ 1 := by
    have := Finset.card_erase_of_mem hrS
    change S.card ≤ 2 at hle; omega
  by_cases he : (S.erase r).card = 0
  · left
    have hEq : S = {r} := by
      have h0 : S.erase r = ∅ := Finset.card_eq_zero.mp he
      ext i; by_cases hir : i = r
      · subst hir; simp [hrS]
      · have : i ∉ S.erase r := by simp [h0]
        simp [Finset.mem_erase, hir] at this; simp [this, hir]
    refine ⟨by change S.card = 1; simp [hEq], fun i hi => ?_⟩
    have : i ∈ S := by simp [S, hi]
    simpa [hEq] using this
  · right
    have h1 : (S.erase r).card = 1 := by omega
    obtain ⟨r', hr'⟩ := Finset.card_eq_one.mp h1
    have hmem : r' ∈ S.erase r := by simp [hr']
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hmem
    refine ⟨r', hmem.1, hmem.2, fun i hi => ?_⟩
    by_cases hir : i = r
    · exact Or.inl hir
    · right
      have : i ∈ S.erase r := Finset.mem_erase.mpr ⟨hir, by simp [S, hi]⟩
      simpa [hr'] using this

private lemma col_wt_two_find_unflipped {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2))
    (z y : n → ZMod 2) (hsub : ∀ j, y j ≠ 0 → z j ≠ 0)
    (hz : H *ᵥ z = 0) (r : m) (hy : (H *ᵥ y) r = 1) :
    ∃ j : n, z j = 1 ∧ y j = 0 ∧ H r j = 1 := by
  by_contra h
  push Not at h
  have hsum : (H *ᵥ (z + y)) r = 0 := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hzj : z j = 0
    · have hyj : y j = 0 := by
        by_contra hne; exact hsub j hne hzj
      simp [hzj, hyj]
    · have hz1 : z j = 1 := (zmod2_ne_zero_iff _).mp hzj
      by_cases hyj : y j = 0
      · have hHr := h j hz1 hyj
        have hHr0 : H r j = 0 := by
          rcases zmod2_cases (H r j) with h0 | h1
          · exact h0
          · exact absurd h1 hHr
        simp [hHr0]
      · have hy1 : y j = 1 := (zmod2_ne_zero_iff _).mp hyj
        simp [hz1, hy1, zmod2_add_self]
  rw [Matrix.mulVec_add, Pi.add_apply, congrFun hz r, Pi.zero_apply, zero_add, hy] at hsum
  exact one_ne_zero hsum

private lemma col_wt_two_extract_cycle {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix m n (ZMod 2)) (hc : colWtLe H 2)
    (z : n → ZMod 2) (hz : H *ᵥ z = 0) (j₀ : n) (hj₀ : z j₀ = 1) :
    ∃ c : n → ZMod 2, c ≠ 0 ∧ (∀ j, c j ≠ 0 → z j ≠ 0) ∧ H *ᵥ c = 0 ∧ HasBarrierLe H c 2 := by
  let y₀ : n → ZMod 2 := Pi.single j₀ 1
  have hsub₀ : ∀ j, y₀ j ≠ 0 → z j ≠ 0 := by
    intro j hj; by_cases hjj : j = j₀
    · subst hjj; simp [hj₀]
    · simp [y₀, Pi.single_eq_of_ne hjj] at hj
  have hy₀_ne : y₀ ≠ 0 := fun h => by
    have : (1 : ZMod 2) = 0 := by simpa [y₀] using congrFun h j₀
    exact one_ne_zero this
  have hy₀_wt : vecWt (H *ᵥ y₀) ≤ 2 := by
    have : H *ᵥ y₀ = fun i => H i j₀ := by
      ext i; simp [y₀, mulVec, dotProduct, Pi.single_apply]
    rw [this]; exact hc j₀
  have hloop : ∀ (k : ℕ) (y : n → ZMod 2) (p : List (n → ZMod 2)),
      vecWt z - vecWt y = k → y ≠ 0 → (∀ j, y j ≠ 0 → z j ≠ 0) →
      vecWt (H *ᵥ y) ≤ 2 → IsFlipPath 0 y p → (∀ u ∈ p, vecWt (H *ᵥ u) ≤ 2) →
      ∃ c : n → ZMod 2, c ≠ 0 ∧ (∀ j, c j ≠ 0 → z j ≠ 0) ∧ H *ᵥ c = 0 ∧ HasBarrierLe H c 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y p hk hy_ne hsub hwt hp hpk
      by_cases hsyn : H *ᵥ y = 0
      · exact ⟨y, hy_ne, hsub, hsyn, p, hp, hpk⟩
      · have hpos : (Finset.univ.filter fun i : m => (H *ᵥ y) i ≠ 0).Nonempty :=
          Finset.card_pos.mp ((vecWt_pos_iff _).mpr hsyn)
        obtain ⟨r, hr⟩ := hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hr
        obtain ⟨j, hzj, hyj, hHrj⟩ := col_wt_two_find_unflipped H z y hsub hz r hr
        let y' : n → ZMod 2 := y + Pi.single j 1
        have hstep : vecWt (y + y') = 1 := by
          have : y + y' = Pi.single j 1 := by ext i; simp [y', ← add_assoc, zmod2_add_self]
          rw [this, vecWt_single]
        have hsub' : ∀ i, y' i ≠ 0 → z i ≠ 0 := by
          intro i hi; by_cases hij : i = j
          · subst hij; simp [hzj]
          · exact hsub i (by simpa [y', Pi.single_eq_of_ne hij] using hi)
        have hle_wt : vecWt y < vecWt z := by
          have hsub_fin : (Finset.univ.filter fun i => y i ≠ 0) ⊆
              (Finset.univ.filter fun i => z i ≠ 0) := fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hsub i hi
          have hj_in : j ∈ Finset.univ.filter fun i => z i ≠ 0 := by simp [hzj]
          have hj_out : j ∉ Finset.univ.filter fun i => y i ≠ 0 := by simp [hyj]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub_fin, fun h => hj_out (h ▸ hj_in)⟩)
        have hwt_y' : vecWt y' = vecWt y + 1 := vecWt_add_single_of_zero y j hyj
        have hwt_syn' : vecWt (H *ᵥ y') ≤ 2 := by
          have hrew : H *ᵥ y' = (H *ᵥ y) + (fun i => H i j) := by
            ext i; simp [y', Matrix.mulVec_add, mulVec_single]
          rw [hrew]
          rcases col_wt_two_step H hc j r hHrj with ⟨_, honly⟩ | ⟨r', hne, hHr', honly⟩
          · have hsub_s : (Finset.univ.filter fun i => ((H *ᵥ y) + fun i => H i j) i ≠ 0) ⊆
                (Finset.univ.filter fun i => (H *ᵥ y) i ≠ 0) := by
              intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi ⊢
              by_cases hir : i = r
              · subst hir; simp [hr]
              · have h0 : H i j = 0 := by by_contra hn; exact hir (honly i hn)
                simpa [h0] using hi
            exact le_trans (Finset.card_le_card hsub_s) hwt
          · have hsub_s : (Finset.univ.filter fun i => ((H *ᵥ y) + fun i => H i j) i ≠ 0) ⊆
                insert r' ((Finset.univ.filter fun i => (H *ᵥ y) i ≠ 0).erase r) := by
              intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
              by_cases hir : i = r
              · subst hir; simp [hr, hHrj, zmod2_add_self] at hi
              · by_cases hir' : i = r'
                · subst hir'; exact Finset.mem_insert_self _ _
                · have h0 : H i j = 0 := by
                    by_contra hn; rcases honly i hn with h1 | h2 <;> contradiction
                  refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hir, ?_⟩)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa [h0] using hi
            have hr_in : r ∈ Finset.univ.filter fun i => (H *ᵥ y) i ≠ 0 := by simp [hr]
            calc vecWt ((H *ᵥ y) + fun i => H i j)
                ≤ (insert r' ((Finset.univ.filter fun i => (H *ᵥ y) i ≠ 0).erase r)).card :=
                  Finset.card_le_card hsub_s
              _ ≤ ((Finset.univ.filter fun i => (H *ᵥ y) i ≠ 0).erase r).card + 1 :=
                  Finset.card_insert_le _ _
              _ = vecWt (H *ᵥ y) := by unfold vecWt; exact Finset.card_erase_add_one hr_in
              _ ≤ 2 := hwt
        have hy'_ne : y' ≠ 0 := fun h => by
          have : (1 : ZMod 2) = 0 := by simpa [y', hyj] using congrFun h j
          exact one_ne_zero this
        have hp' : IsFlipPath 0 y' (p ++ [y']) := by
          have : IsFlipPath y y' [y, y'] := ⟨rfl, rfl, List.isChain_cons_cons.mpr ⟨hstep, List.isChain_singleton y'⟩⟩
          simpa using isFlipPath_append hp this
        have hpk' : ∀ u ∈ p ++ [y'], vecWt (H *ᵥ u) ≤ 2 := fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hpk u h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hwt_syn'
        exact ih (vecWt z - vecWt y') (by omega) y' (p ++ [y']) rfl hy'_ne hsub' hwt_syn' hp' hpk'
  have hp₀ : IsFlipPath 0 y₀ [0, y₀] := by
    refine ⟨rfl, rfl, List.isChain_cons_cons.mpr ⟨?_, List.isChain_singleton y₀⟩⟩
    simpa [y₀] using vecWt_single j₀
  have hpk₀ : ∀ u ∈ ([0, y₀] : List (n → ZMod 2)), vecWt (H *ᵥ u) ≤ 2 := fun u hu => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · simp [vecWt_zero]
    · exact hy₀_wt
  exact hloop (vecWt z - vecWt y₀) y₀ [0, y₀] rfl hy₀_ne hsub₀ hy₀_wt hp₀ hpk₀

/-- **Proposition 5 (Column Weight Two):** `colw(H) ≤ 2` implies `Δ(H) ≤ 2`. -/
theorem col_weight_two_barrier_proof {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (hc : colWtLe H 2) :
    ∀ z, H *ᵥ z = 0 → HasBarrierLe H z 2 := by
  classical
  suffices h : ∀ (w : ℕ) (z : n → ZMod 2), vecWt z = w → H *ᵥ z = 0 → HasBarrierLe H z 2 from
    fun z hz => h (vecWt z) z rfl hz
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro z hw hz
    by_cases hz0 : z = 0
    · subst hz0; exact hasBarrierLe_mono H (Nat.zero_le 2) (hasBarrierLe_zero H)
    · have hpos : (Finset.univ.filter fun j : n => z j ≠ 0).Nonempty :=
        Finset.card_pos.mp ((vecWt_pos_iff _).mpr hz0)
      obtain ⟨j₀, hj₀⟩ := hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hj₀
      obtain ⟨c, hc_ne, hsub, hck, hcb⟩ := col_wt_two_extract_cycle H hc z hz j₀ hj₀
      let z' := c + z
      have hzk' : H *ᵥ z' = 0 := by rw [Matrix.mulVec_add, hck, hz, add_zero]
      have hlt : vecWt z' < vecWt z := by
        have hsub_fin : (Finset.univ.filter fun j => z' j ≠ 0) ⊂
            (Finset.univ.filter fun j => z j ≠ 0) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, z', Pi.add_apply] at hj ⊢
            by_contra hzj
            have hcj : c j = 0 := by by_contra hn; exact hsub j hn hzj
            exact hj (by simp [hcj, hzj])
          · intro heq
            obtain ⟨j, hj⟩ := Finset.card_pos.mp ((vecWt_pos_iff c).mpr hc_ne)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hj
            have hzj : z j = 1 := (zmod2_ne_zero_iff _).mp (hsub j (by simp [hj]))
            have hmem : j ∈ Finset.univ.filter fun k => z k ≠ 0 := by simp [hzj]
            have hmem' : j ∈ Finset.univ.filter fun k => z' k ≠ 0 := heq ▸ hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, z', Pi.add_apply, hj, hzj,
              zmod2_add_self, ne_eq, not_true_eq_false] at hmem'
        exact Finset.card_lt_card hsub_fin
      have hb' := ih (vecWt z') (by omega) z' rfl hzk'
      have hsum : c + z' = z := by ext j; simp [z', ← add_assoc, zmod2_add_self]
      simpa [hsum, max_self] using barrier_concat H hck hcb hb'

end QLDPCEnergyBarrier
end
