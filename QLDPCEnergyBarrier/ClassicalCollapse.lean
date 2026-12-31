module

public import QLDPCEnergyBarrier.QueueDiff
set_option autoImplicit false

/-!
# Balanced Cuts (Lemma 11), Local Testability (Lemma 12), and Classical Collapse (Theorem 13)
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

/-- The unique endpoint of `e` lying on side `side` (`true` = `L`, `false` = `R`). -/
def BipartiteGraph.endOn {n : ℕ} (G : BipartiteGraph n) (side : Bool) (e : G.E) : Fin (2 * n) :=
  if G.isLeft (G.leftEnd e) = side then G.leftEnd e else G.rightEnd e

lemma BipartiteGraph.isLeft_endOn {n : ℕ} (G : BipartiteGraph n) (side : Bool) (e : G.E) :
    G.isLeft (G.endOn side e) = side := by
  unfold BipartiteGraph.endOn
  split_ifs with h
  · exact h
  · have hb := G.bipartite e
    cases hl : G.isLeft (G.leftEnd e) <;> cases hr : G.isLeft (G.rightEnd e) <;> cases side <;>
      simp_all

lemma BipartiteGraph.endOn_opp {n : ℕ} (G : BipartiteGraph n) (side : Bool) (e : G.E) :
    G.endOn (!side) e = if G.isLeft (G.leftEnd e) = side then G.rightEnd e else G.leftEnd e := by
  unfold BipartiteGraph.endOn
  have hb := G.bipartite e
  cases hl : G.isLeft (G.leftEnd e) <;> cases hr : G.isLeft (G.rightEnd e) <;> cases side <;>
    simp_all

lemma BipartiteGraph.right_card {n : ℕ} (G : BipartiteGraph n) :
    (Finset.univ.filter fun v => G.isLeft v = false).card = n := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
    (fun v => G.isLeft v = true)
  have hnot : (Finset.univ.filter fun v => ¬G.isLeft v = true) =
      Finset.univ.filter fun v => G.isLeft v = false := by
    ext v; cases G.isLeft v <;> simp
  rw [hnot, G.left_card, Finset.card_univ, Fintype.card_fin] at hsum
  omega

lemma BipartiteGraph.incMat_mulVec_ne_zero_iff {n : ℕ} (G : BipartiteGraph n)
    (v : Fin (2 * n) → ZMod 2) (e : G.E) :
    (G.incMat *ᵥ v) e ≠ 0 ↔ v (G.leftEnd e) ≠ v (G.rightEnd e) := by
  have hne : G.leftEnd e ≠ G.rightEnd e := ne_of_lt (G.lt_ends e)
  have heq : (G.incMat *ᵥ v) e = v (G.leftEnd e) + v (G.rightEnd e) := by
    simp only [mulVec, dotProduct, BipartiteGraph.incMat, Matrix.of_apply]
    have hsub : (∑ u : Fin (2 * n), (if u = G.leftEnd e ∨ u = G.rightEnd e then (1 : ZMod 2) else 0) * v u) =
        ∑ u ∈ ({G.leftEnd e, G.rightEnd e} : Finset (Fin (2 * n))),
          (if u = G.leftEnd e ∨ u = G.rightEnd e then (1 : ZMod 2) else 0) * v u := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [hu.1, hu.2]
    rw [hsub, Finset.sum_pair hne]; simp
  rw [heq, ne_eq, zmod2_add_eq_zero_iff]

lemma BipartiteGraph.incMat_wt_eq_bdry {n : ℕ} (G : BipartiteGraph n) (S : Finset (Fin (2 * n))) :
    vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) =
      (Finset.univ.filter fun e : G.E => (G.leftEnd e ∈ S) ≠ (G.rightEnd e ∈ S)).card := by
  unfold vecWt
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.incMat_mulVec_ne_zero_iff]
  by_cases h1 : G.leftEnd e ∈ S <;> by_cases h2 : G.rightEnd e ∈ S <;> simp [h1, h2]

lemma BipartiteGraph.card_nbrs_cross_le {n : ℕ} (G : BipartiteGraph n) (side : Bool)
    (X T : Finset (Fin (2 * n)))
    (hX : ∀ u ∈ X, G.isLeft u = side) (_hT : ∀ w ∈ T, G.isLeft w = !side) :
    (G.nbrs X ∩ T).card ≤
      (Finset.univ.filter fun e : G.E => G.endOn side e ∈ X ∧ G.endOn (!side) e ∈ T).card := by
  set E_cross := Finset.univ.filter fun e : G.E => G.endOn side e ∈ X ∧ G.endOn (!side) e ∈ T
  have hsub : G.nbrs X ∩ T ⊆ E_cross.image (G.endOn (!side)) := by
    intro w hw
    simp only [Finset.mem_inter, BipartiteGraph.nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨⟨e, ⟨hl, hr⟩ | ⟨hr, hl⟩⟩, hwT⟩
    · refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
      · have hls : G.isLeft (G.leftEnd e) = side := hX _ hl
        have hre : G.endOn side e = G.leftEnd e := by simp [BipartiteGraph.endOn, hls]
        have hro : G.endOn (!side) e = G.rightEnd e := by rw [G.endOn_opp]; simp [hls]
        simp [E_cross, hre, hro, hl, hr, hwT]
      · have hls : G.isLeft (G.leftEnd e) = side := hX _ hl
        rw [G.endOn_opp]; simp [hls, hr]
    · refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
      · have hrs : G.isLeft (G.rightEnd e) = side := hX _ hr
        have hls : G.isLeft (G.leftEnd e) ≠ side := fun h => G.bipartite e (h.trans hrs.symm)
        have hre : G.endOn side e = G.rightEnd e := by simp [BipartiteGraph.endOn, hls]
        have hro : G.endOn (!side) e = G.leftEnd e := by rw [G.endOn_opp]; simp [hls]
        simp [E_cross, hre, hro, hr, hl, hwT]
      · have hrs : G.isLeft (G.rightEnd e) = side := hX _ hr
        have hls : G.isLeft (G.leftEnd e) ≠ side := fun h => G.bipartite e (h.trans hrs.symm)
        rw [G.endOn_opp, ite_eq_right hls, hl]
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

lemma BipartiteGraph.nbrs_subset_opp {n : ℕ} (G : BipartiteGraph n) (side : Bool)
    (X : Finset (Fin (2 * n))) (hX : ∀ u ∈ X, G.isLeft u = side) :
    G.nbrs X ⊆ Finset.univ.filter fun w => G.isLeft w = !side := by
  intro w hw
  simp only [BipartiteGraph.nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with ⟨e, ⟨hl, hr⟩ | ⟨hr, hl⟩⟩
  · subst hr; have hb := G.bipartite e; have := hX _ hl
    cases h1 : G.isLeft (G.leftEnd e) <;> cases h2 : G.isLeft (G.rightEnd e) <;> cases side <;> simp_all
  · subst hl; have hb := G.bipartite e; have := hX _ hr
    cases h1 : G.isLeft (G.leftEnd e) <;> cases h2 : G.isLeft (G.rightEnd e) <;> cases side <;> simp_all

lemma BipartiteGraph.cross_le_bdry {n : ℕ} (G : BipartiteGraph n) (side : Bool)
    (S X T : Finset (Fin (2 * n)))
    (hX : ∀ u ∈ X, G.isLeft u = side) (hT : ∀ w ∈ T, G.isLeft w = !side)
    (hsep : (X ⊆ S ∧ Disjoint T S) ∨ (Disjoint X S ∧ T ⊆ S)) :
    (G.nbrs X ∩ T).card ≤
      vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) := by
  rw [G.incMat_wt_eq_bdry]
  refine le_trans (G.card_nbrs_cross_le side X T hX hT) (Finset.card_le_card fun e he => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  have h1 := G.endOn_opp side e
  unfold BipartiteGraph.endOn at he
  by_cases hls : G.isLeft (G.leftEnd e) = side
  · rw [ite_eq_left hls] at he
    have hns : G.isLeft (G.leftEnd e) ≠ !side := by rw [hls]; cases side <;> decide
    rw [ite_eq_right hns] at he
    rcases hsep with ⟨hXS, hTS⟩ | ⟨hXS, hTS⟩
    · have hlS : G.leftEnd e ∈ S := hXS he.1
      have hrS : G.rightEnd e ∉ S := Finset.disjoint_left.mp hTS he.2
      simp [hlS, hrS]
    · have hlS : G.leftEnd e ∉ S := Finset.disjoint_left.mp hXS he.1
      have hrS : G.rightEnd e ∈ S := hTS he.2
      simp [hlS, hrS]
  · rw [ite_eq_right hls] at he
    have hs : G.isLeft (G.leftEnd e) = !side := by
      cases h : G.isLeft (G.leftEnd e) <;> cases side <;> simp_all
    rw [ite_eq_left hs] at he
    rcases hsep with ⟨hXS, hTS⟩ | ⟨hXS, hTS⟩
    · have hrS : G.rightEnd e ∈ S := hXS he.1
      have hlS : G.leftEnd e ∉ S := Finset.disjoint_left.mp hTS he.2
      simp [hlS, hrS]
    · have hrS : G.rightEnd e ∉ S := Finset.disjoint_left.mp hXS he.1
      have hlS : G.leftEnd e ∈ S := hTS he.2
      simp [hlS, hrS]

/-- **Lemma 11 (Balanced cuts):** in a one-sided `ε`-expander, every set of size `n` has
    edge boundary `|∂S| ≥ ε⌊n/2⌋`. -/
theorem balanced_cut_lower_bound {n : ℕ} {ε : ℝ} (G : BipartiteGraph n)
    (hexp : G.IsOneSidedExpander ε) (S : Finset (Fin (2 * n))) (hS : S.card = n) :
    ε * ((n / 2 : ℕ) : ℝ) ≤
      (vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) : ℝ) := by
  let L := Finset.univ.filter fun v => G.isLeft v = true
  let R := Finset.univ.filter fun v => G.isLeft v = false
  have hLcard : L.card = n := G.left_card
  have hRcard : R.card = n := G.right_card
  have hpart : (S ∩ L).card + (S ∩ R).card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, L, R, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases G.isLeft v <;> simp
    · rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_inter, L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.2] at h2; cases h2.2
  have hSL : (L \ S).card + (S ∩ L).card = L.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter L S
  have hSR : (R \ S).card + (S ∩ R).card = R.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter R S
  by_cases ha : (S ∩ L).card ≤ n / 2
  · have hLS : n / 2 ≤ (L \ S).card := by omega
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hLS
    have hXL : ∀ u ∈ X, G.isLeft u = true := fun u hu =>
      (Finset.mem_filter.mp (Finset.sdiff_subset (hXsub hu))).2
    have hdisj : Disjoint X S := Finset.disjoint_left.mpr fun u hu hS =>
      (Finset.mem_sdiff.mp (hXsub hu)).2 hS
    have hcov : G.nbrs X ⊆ (G.nbrs X ∩ (S ∩ R)) ∪ (R \ S) := by
      intro w hw
      have hwR : w ∈ R := G.nbrs_subset_opp true X hXL hw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_inter.mpr ⟨hwS, hwR⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwR, hwS⟩)
    have hcard_le : (G.nbrs X).card ≤ (G.nbrs X ∩ (S ∩ R)).card + (R \ S).card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have hexpX := hexp.2 X hXL (by omega)
    have hRS_le : (R \ S).card ≤ n / 2 := by omega
    have hbdry := G.cross_le_bdry true S X (S ∩ R) hXL
      (fun w hw => (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2)
      (Or.inr ⟨hdisj, Finset.inter_subset_left⟩)
    have h1 : (1 + ε) * ((n / 2 : ℕ) : ℝ) ≤
        ((G.nbrs X ∩ (S ∩ R)).card : ℝ) + ((R \ S).card : ℝ) := by
      rw [hXcard] at hexpX; exact le_trans hexpX (by exact_mod_cast hcard_le)
    have h2 : ((R \ S).card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hRS_le
    have h3 : ((G.nbrs X ∩ (S ∩ R)).card : ℝ) ≤
        (vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) : ℝ) := by exact_mod_cast hbdry
    linarith
  · have hSL_ge : n / 2 ≤ (S ∩ L).card := by omega
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hSL_ge
    have hXL : ∀ u ∈ X, G.isLeft u = true := fun u hu =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp (hXsub hu)).2).2
    have hXS : X ⊆ S := le_trans hXsub Finset.inter_subset_left
    have hcov : G.nbrs X ⊆ (G.nbrs X ∩ (R \ S)) ∪ (S ∩ R) := by
      intro w hw
      have hwR : w ∈ R := G.nbrs_subset_opp true X hXL hw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, hwR⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwR, hwS⟩⟩)
    have hcard_le : (G.nbrs X).card ≤ (G.nbrs X ∩ (R \ S)).card + (S ∩ R).card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have hexpX := hexp.2 X hXL (by omega)
    have hSR_le : (S ∩ R).card ≤ n / 2 := by omega
    have hbdry := G.cross_le_bdry true S X (R \ S) hXL
      (fun w hw => (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2)
      (Or.inl ⟨hXS, Finset.sdiff_disjoint⟩)
    have h1 : (1 + ε) * ((n / 2 : ℕ) : ℝ) ≤
        ((G.nbrs X ∩ (R \ S)).card : ℝ) + ((S ∩ R).card : ℝ) := by
      rw [hXcard] at hexpX; exact le_trans hexpX (by exact_mod_cast hcard_le)
    have h2 : ((S ∩ R).card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hSR_le
    have h3 : ((G.nbrs X ∩ (R \ S)).card : ℝ) ≤
        (vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) : ℝ) := by exact_mod_cast hbdry
    linarith

lemma two_sided_edge_expansion {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (G : BipartiteGraph n)
    (hexp : G.IsTwoSidedExpander ε) (S : Finset (Fin (2 * n))) (hS : S.card ≤ n) :
    (ε / 4) * (S.card : ℝ) ≤
      (vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) : ℝ) := by
  let L := Finset.univ.filter fun v => G.isLeft v = true
  let R := Finset.univ.filter fun v => G.isLeft v = false
  let SA := S ∩ L; let SB := S ∩ R
  have hL : ∀ u ∈ SA, G.isLeft u = true := fun u hu => (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
  have hR : ∀ u ∈ SB, G.isLeft u = false := fun u hu => (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
  have hpart : SA.card + SB.card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, SA, SB, L, R, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases G.isLeft v <;> simp
    · rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_inter, SA, SB, L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.2] at h2; cases h2.2
  let ELR := Finset.univ.filter fun e : G.E => G.endOn true e ∈ SA ∧ G.endOn false e ∈ R \ S
  let ERL := Finset.univ.filter fun e : G.E => G.endOn false e ∈ SB ∧ G.endOn true e ∈ L \ S
  have hdisjE : Disjoint ELR ERL := Finset.disjoint_left.mpr fun e h1 h2 => by
    simp only [ELR, ERL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (Finset.mem_sdiff.mp h2.2).2 (Finset.mem_inter.mp h1.1).1
  have hsubE : ELR ∪ ERL ⊆ Finset.univ.filter fun e : G.E => (G.leftEnd e ∈ S) ≠ (G.rightEnd e ∈ S) := by
    intro e he
    simp only [Finset.mem_union, ELR, ERL, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · unfold BipartiteGraph.endOn at h1 h2
      by_cases hls : G.isLeft (G.leftEnd e) = true
      · have hns : G.isLeft (G.leftEnd e) ≠ false := by rw [hls]; decide
        rw [ite_eq_left hls] at h1; rw [ite_eq_right hns] at h2
        simp [(Finset.mem_inter.mp h1).1, (Finset.mem_sdiff.mp h2).2]
      · have hs : G.isLeft (G.leftEnd e) = false := by cases h : G.isLeft (G.leftEnd e) <;> simp_all
        rw [ite_eq_right hls] at h1; rw [ite_eq_left hs] at h2
        simp [(Finset.mem_inter.mp h1).1, (Finset.mem_sdiff.mp h2).2]
    · unfold BipartiteGraph.endOn at h1 h2
      by_cases hls : G.isLeft (G.leftEnd e) = false
      · have hns : G.isLeft (G.leftEnd e) ≠ true := by rw [hls]; decide
        rw [ite_eq_left hls] at h1; rw [ite_eq_right hns] at h2
        simp [(Finset.mem_inter.mp h1).1, (Finset.mem_sdiff.mp h2).2]
      · have hs : G.isLeft (G.leftEnd e) = true := by cases h : G.isLeft (G.leftEnd e) <;> simp_all
        rw [ite_eq_right hls] at h1; rw [ite_eq_left hs] at h2
        simp [(Finset.mem_inter.mp h1).1, (Finset.mem_sdiff.mp h2).2]
  have hsum_bdry : (G.nbrs SA ∩ (R \ S)).card + (G.nbrs SB ∩ (L \ S)).card ≤
      vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) := by
    rw [G.incMat_wt_eq_bdry]
    have h1 := G.card_nbrs_cross_le true SA (R \ S) hL (fun w hw => (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2)
    have h2 := G.card_nbrs_cross_le false SB (L \ S) hR (fun w hw => (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2)
    calc (G.nbrs SA ∩ (R \ S)).card + (G.nbrs SB ∩ (L \ S)).card
        ≤ ELR.card + ERL.card := Nat.add_le_add h1 h2
      _ = (ELR ∪ ERL).card := (Finset.card_union_of_disjoint hdisjE).symm
      _ ≤ _ := Finset.card_le_card hsubE
  have hε := hexp.1.1
  by_cases ha : 2 * SA.card ≤ n
  · by_cases hb : 2 * SB.card ≤ n
    · have hcA : (G.nbrs SA).card ≤ (G.nbrs SA ∩ (R \ S)).card + SB.card := by
        refine le_trans (Finset.card_le_card fun w hw => ?_) (Finset.card_union_le _ _)
        have hwR : w ∈ R := G.nbrs_subset_opp true SA hL hw
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, hwR⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwR, hwS⟩⟩)
      have hcB : (G.nbrs SB).card ≤ (G.nbrs SB ∩ (L \ S)).card + SA.card := by
        refine le_trans (Finset.card_le_card fun w hw => ?_) (Finset.card_union_le _ _)
        have hwL : w ∈ L := G.nbrs_subset_opp false SB hR hw
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, hwL⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwL, hwS⟩⟩)
      have heA := hexp.1.2 SA hL ha
      have heB := hexp.2 SB hR hb
      have hA' : ((G.nbrs SA).card : ℝ) ≤ ((G.nbrs SA ∩ (R \ S)).card : ℝ) + (SB.card : ℝ) := by exact_mod_cast hcA
      have hB' : ((G.nbrs SB).card : ℝ) ≤ ((G.nbrs SB ∩ (L \ S)).card : ℝ) + (SA.card : ℝ) := by exact_mod_cast hcB
      have hsb : ((G.nbrs SA ∩ (R \ S)).card : ℝ) + ((G.nbrs SB ∩ (L \ S)).card : ℝ) ≤
          (vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) : ℝ) := by exact_mod_cast hsum_bdry
      have hp' : (SA.card : ℝ) + (SB.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hpart
      nlinarith
    · have hSB_ge : n / 2 ≤ SB.card := by omega
      have hSA_le : SA.card ≤ n / 2 := by omega
      obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hSB_ge
      have hYR : ∀ u ∈ Y, G.isLeft u = false := fun u hu => hR u (hYsub hu)
      have hcov : G.nbrs Y ⊆ (G.nbrs Y ∩ (L \ S)) ∪ SA := by
        intro w hw
        have hwL : w ∈ L := G.nbrs_subset_opp false Y hYR hw
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, hwL⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwL, hwS⟩⟩)
      have hcl : (G.nbrs Y).card ≤ (G.nbrs Y ∩ (L \ S)).card + SA.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      have heY := hexp.2 Y hYR (by omega)
      have hbdry := G.cross_le_bdry false S Y (L \ S) hYR
        (fun w hw => (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2)
        (Or.inl ⟨le_trans hYsub Finset.inter_subset_left, Finset.sdiff_disjoint⟩)
      have h1 : (1 + ε) * ((n / 2 : ℕ) : ℝ) ≤ ((G.nbrs Y ∩ (L \ S)).card : ℝ) + (SA.card : ℝ) := by
        rw [hYcard] at heY; exact le_trans heY (by exact_mod_cast hcl)
      have h2 : (SA.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hSA_le
      have h3 : ((G.nbrs Y ∩ (L \ S)).card : ℝ) ≤
          (vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) : ℝ) := by exact_mod_cast hbdry
      have h4 : (S.card : ℝ) ≤ (4 : ℝ) * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show S.card ≤ 4 * (n / 2) by omega)
      nlinarith
  · have hSA_ge : n / 2 ≤ SA.card := by omega
    have hSB_le : SB.card ≤ n / 2 := by omega
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hSA_ge
    have hXL : ∀ u ∈ X, G.isLeft u = true := fun u hu => hL u (hXsub hu)
    have hcov : G.nbrs X ⊆ (G.nbrs X ∩ (R \ S)) ∪ SB := by
      intro w hw
      have hwR : w ∈ R := G.nbrs_subset_opp true X hXL hw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, hwR⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwR, hwS⟩⟩)
    have hcl : (G.nbrs X).card ≤ (G.nbrs X ∩ (R \ S)).card + SB.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have heX := hexp.1.2 X hXL (by omega)
    have hbdry := G.cross_le_bdry true S X (R \ S) hXL
      (fun w hw => (Finset.mem_filter.mp (Finset.sdiff_subset hw)).2)
      (Or.inl ⟨le_trans hXsub Finset.inter_subset_left, Finset.sdiff_disjoint⟩)
    have h1 : (1 + ε) * ((n / 2 : ℕ) : ℝ) ≤ ((G.nbrs X ∩ (R \ S)).card : ℝ) + (SB.card : ℝ) := by
      rw [hXcard] at heX; exact le_trans heX (by exact_mod_cast hcl)
    have h2 : (SB.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hSB_le
    have h3 : ((G.nbrs X ∩ (R \ S)).card : ℝ) ≤
        (vecWt (G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) : ℝ) := by exact_mod_cast hbdry
    have h4 : (S.card : ℝ) ≤ (4 : ℝ) * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show S.card ≤ 4 * (n / 2) by omega)
    nlinarith

/-- **Lemma 12 (Two-Sided Expansion Implies Local Testability and Connectedness).** -/
theorem two_sided_expander_properties_proof {n : ℕ} {ε : ℝ} (hn : 2 ≤ n)
    (G : BipartiteGraph n) (hexp : G.IsTwoSidedExpander ε) :
    (∀ e : Fin (2 * n) → ZMod 2,
      (ε / 4) * (min (vecWt e) (2 * n - vecWt e) : ℝ) ≤ (vecWt (G.incMat *ᵥ e) : ℝ)) ∧
    (∀ v : Fin (2 * n) → ZMod 2, G.incMat *ᵥ v = 0 ↔ v = 0 ∨ v = fun _ => 1) := by
  have hlt : ∀ e : Fin (2 * n) → ZMod 2,
      (ε / 4) * (min (vecWt e) (2 * n - vecWt e) : ℝ) ≤ (vecWt (G.incMat *ᵥ e) : ℝ) := by
    intro e
    let S := Finset.univ.filter fun v : Fin (2 * n) => e v ≠ 0
    have he_eq : e = fun v => if v ∈ S then (1 : ZMod 2) else 0 := funext fun v => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (e v) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hScard : S.card = vecWt e := rfl
    have hcast : min ((vecWt e : ℕ) : ℝ) (2 * (n : ℝ) - ((vecWt e : ℕ) : ℝ)) =
        ((min (vecWt e) (2 * n - vecWt e) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub (by have := vecWt_le_card e; rw [Fintype.card_fin] at this; exact this)]
      push_cast; rfl
    rw [hcast]
    by_cases hle : S.card ≤ n
    · have hmin : min (vecWt e) (2 * n - vecWt e) = S.card := by omega
      rw [hmin]; rw [show G.incMat *ᵥ e = G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0 by rw [← he_eq]]
      exact two_sided_edge_expansion hn G hexp S hle
    · have hcompl : Sᶜ.card ≤ n := by
        have := Finset.card_compl S; rw [Fintype.card_fin] at this; omega
      have hmin : min (vecWt e) (2 * n - vecWt e) = Sᶜ.card := by
        have := Finset.card_compl S; rw [Fintype.card_fin] at this; omega
      have hsyn : G.incMat *ᵥ e = G.incMat *ᵥ fun v => if v ∈ Sᶜ then (1 : ZMod 2) else 0 := by
        rw [he_eq]; ext edge
        have h1 := G.incMat_mulVec_ne_zero_iff (fun v => if v ∈ S then (1 : ZMod 2) else 0) edge
        have h2 := G.incMat_mulVec_ne_zero_iff (fun v => if v ∈ Sᶜ then (1 : ZMod 2) else 0) edge
        rcases zmod2_cases ((G.incMat *ᵥ fun v => if v ∈ S then (1 : ZMod 2) else 0) edge) with ha | ha <;>
        rcases zmod2_cases ((G.incMat *ᵥ fun v => if v ∈ Sᶜ then (1 : ZMod 2) else 0) edge) with hb | hb
        · rw [ha, hb]
        · exfalso; simp [ha] at h1; by_cases hl : G.leftEnd edge ∈ S <;> by_cases hr : G.rightEnd edge ∈ S <;> simp_all
        · exfalso; simp [ha] at h1; by_cases hl : G.leftEnd edge ∈ S <;> by_cases hr : G.rightEnd edge ∈ S <;> simp_all
        · rw [ha, hb]
      rw [hmin, hsyn]; exact two_sided_edge_expansion hn G hexp Sᶜ hcompl
  refine ⟨hlt, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · have h0 := hlt v; rw [hv, vecWt_zero, Nat.cast_zero] at h0
    have hcast : min ((vecWt v : ℕ) : ℝ) (2 * (n : ℝ) - ((vecWt v : ℕ) : ℝ)) =
        ((min (vecWt v) (2 * n - vecWt v) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub (by have := vecWt_le_card v; rw [Fintype.card_fin] at this; exact this)]
      push_cast; rfl
    rw [hcast] at h0
    have hε := hexp.1.1
    have hmin0 : min (vecWt v) (2 * n - vecWt v) = 0 := by
      have hr : ((min (vecWt v) (2 * n - vecWt v) : ℕ) : ℝ) ≤ 0 := by
        have hpos_c : (0 : ℝ) < ε / 4 := by linarith
        nlinarith
      have hn0 : min (vecWt v) (2 * n - vecWt v) ≤ 0 := by exact_mod_cast hr
      omega
    by_cases hw : vecWt v = 0
    · left; exact (vecWt_eq_zero_iff v).mp hw
    · right
      have hwfull : vecWt v = 2 * n := by
        have := vecWt_le_card v; rw [Fintype.card_fin] at this; omega
      have hcomp := vecWt_add_one_eq_card_sub v
      rw [Fintype.card_fin, hwfull, Nat.sub_self] at hcomp
      have hz := (vecWt_eq_zero_iff _).mp hcomp
      funext i
      have := congrFun hz i
      exact (zmod2_add_eq_zero_iff _ _).mp this |>.symm
  · rintro (rfl | rfl)
    · exact Matrix.mulVec_zero _
    · ext e; by_contra hne; exact (G.incMat_mulVec_ne_zero_iff _ e).mp hne rfl

lemma incMat_rowWtLe {n : ℕ} (G : BipartiteGraph n) : rowWtLe G.incMat 2 := by
  intro e
  unfold vecWt
  have hsub : (Finset.univ.filter fun v : Fin (2 * n) => G.incMat e v ≠ 0) ⊆ {G.leftEnd e, G.rightEnd e} := by
    intro v hv
    have hv' : G.incMat e v ≠ 0 := (Finset.mem_filter.mp hv).2
    simp only [BipartiteGraph.incMat, Matrix.of_apply] at hv'
    by_cases h : v = G.leftEnd e ∨ v = G.rightEnd e
    · rcases h with rfl | rfl <;> simp
    · simp only [ite_eq_right h, ne_eq, not_true_eq_false] at hv'
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _ |>.trans (by simp))

lemma incMat_colWtLe {n dmax : ℕ} (G : BipartiteGraph n) (hdeg : G.maxDegLe dmax) :
    colWtLe G.incMat dmax := by
  intro v
  unfold vecWt
  have heq : (Finset.univ.filter fun e : G.E => G.incMat e v ≠ 0) =
      Finset.univ.filter fun e : G.E => G.leftEnd e = v ∨ G.rightEnd e = v := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [BipartiteGraph.incMat, Matrix.of_apply]
    by_cases h : v = G.leftEnd e ∨ v = G.rightEnd e
    · rw [ite_eq_left h]; rcases h with rfl | rfl <;> simp
    · have h' : ¬(G.leftEnd e = v ∨ G.rightEnd e = v) := by
        rintro (rfl | rfl) <;> exact h (by simp)
      rw [ite_eq_right h]; simp [h']
  rw [heq]; exact hdeg v

lemma ordInc_wt_eq {n q : ℕ} {mr : Fin q → ℕ} {G : BipartiteGraph n} (QL : QueueLayout G q mr)
    (v : Fin (2 * n) → ZMod 2) : vecWt (QL.ordInc *ᵥ v) = vecWt (G.incMat *ᵥ v) := by
  have heq : QL.ordInc *ᵥ v = (G.incMat *ᵥ v) ∘ QL.eIdx := funext fun idx => by
    simp [QueueLayout.ordInc, mulVec, dotProduct]
  rw [heq]; exact vecWt_congr_equiv QL.eIdx _

lemma prefixVec_wt {m t : ℕ} (ht : t ≤ m) : vecWt (prefixVec (m := m) t) = t := by
  unfold vecWt prefixVec
  have hbij : (Finset.univ.filter fun v : Fin m => (if v.val < t then (1 : ZMod 2) else 0) ≠ 0).card =
      (Finset.range t).card := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hv ⊢
      by_contra h; simp [h] at hv
    · intro v₁ _ v₂ _ h; exact Fin.ext h
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp [hk]
  rw [hbij, Finset.card_range]

lemma ordInc_prefix_barrier {n q : ℕ} {mr : Fin q → ℕ}
    (G : BipartiteGraph n) (QL : QueueLayout G q mr) :
    HasBarrierLe (queueDiffMat mr * QL.ordInc) (fun _ => 1) (2 * q) := by
  let p : List (Fin (2 * n) → ZMod 2) := (List.range (2 * n + 1)).map prefixVec
  have hpath : IsFlipPath 0 (fun _ => 1) p := by
    have hch : ∀ m : ℕ, m ≤ 2 * n →
        ((List.range (m + 1)).map (prefixVec (m := 2 * n))).IsChain (fun a b => vecWt (a + b) = 1) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton]
        refine List.IsChain.append (ih (by omega)) (List.isChain_singleton _) fun a ha b hb => ?_
        have hgl : ((List.range (k + 1)).map (prefixVec (m := 2 * n))).getLast? =
            some (prefixVec (m := 2 * n) k) := by
          rw [List.getLast?_map, List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp
        rw [hgl] at ha
        have ha' : a = prefixVec (m := 2 * n) k := Option.some.inj (Option.mem_def.mp ha).symm
        have hb' : b = prefixVec (m := 2 * n) (k + 1) := Option.some.inj (Option.mem_def.mp hb).symm
        subst ha'; subst hb'
        have hklt : k < 2 * n := by omega
        have hdiff : prefixVec (m := 2 * n) k + prefixVec (m := 2 * n) (k + 1) =
            Pi.single (⟨k, hklt⟩ : Fin (2 * n)) 1 := by
          ext v; simp only [Pi.add_apply, prefixVec, Pi.single_apply]
          by_cases hv : v.val = k
          · have : v = ⟨k, hklt⟩ := Fin.ext hv
            subst this; simp
          · have hne : v ≠ ⟨k, hklt⟩ := fun h => hv (congrArg Fin.val h)
            rw [ite_eq_right hne]
            by_cases hlt : v.val < k
            · simp [hlt, show v.val < k + 1 by omega, zmod2_add_self]
            · simp [hlt, show ¬v.val < k + 1 by omega]
        rw [hdiff, vecWt_single]
    refine ⟨?_, ?_, hch (2 * n) le_rfl⟩
    · simp only [p, List.head?_map, List.range_succ_eq_map, List.head?_cons, Option.map_some]
      exact congrArg some (funext fun v => by simp [prefixVec])
    · simp only [p, List.getLast?_map, List.range_succ,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, Option.map_some]
      congr 1; ext v; simp [prefixVec, v.isLt]
  refine ⟨p, hpath, fun y hy => ?_⟩
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
  rw [← Matrix.mulVec_mulVec]
  have h1 : ∀ r : Fin q, IsUnionIntervals 1 (fun i => (QL.ordInc *ᵥ prefixVec t) ⟨r, i⟩) := fun r =>
    ⟨fun _ => fun i => (QL.ordInc *ᵥ prefixVec t) ⟨r, i⟩,
     fun _ => queue_prefix_cut_is_interval G QL t r,
     fun i => by simp⟩
  simpa using queueDiffMat_union_intervals_wt_le mr (QL.ordInc *ᵥ prefixVec t) h1

/-- **Lemma 11 & Theorem 13 (Classical Collapse).** -/
theorem classical_collapse_proof {n q dmax : ℕ} {mr : Fin q → ℕ} {ε : ℝ}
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
      (vecWt (H' *ᵥ prefixVec n) : ℝ) / (n : ℝ) ≤ (4 * (q : ℝ)) / ((2 * n : ℕ) : ℝ)) := by
  classical
  have hrowH : rowWtLe QL.ordInc 2 := fun idx => incMat_rowWtLe G (QL.eIdx idx)
  have hcolH : colWtLe QL.ordInc dmax := fun v => by
    have heq : (fun idx => QL.ordInc idx v) = (fun e => G.incMat e v) ∘ QL.eIdx := rfl
    rw [heq, vecWt_congr_equiv QL.eIdx]; exact incMat_colWtLe G hdeg v
  have hLM := queueAccumMat_mul_diff mr
  have hRM := queueDiffMat_mul_accum mr
  have hrm := queueDiffMat_rowWtLe mr
  have hcm := queueDiffMat_colWtLe mr
  have hlow : ∀ z, QL.ordInc *ᵥ z = 0 → z ≠ 0 → HasBarrierGeR QL.ordInc z (ε * ((n / 2 : ℕ) : ℝ)) := by
    intro z hz hne p hp
    have hz1 : z = fun _ => 1 := (hconn z).mp hz |>.resolve_left hne
    subst hz1
    have hwt1 : vecWt (fun _ : Fin (2 * n) => (1 : ZMod 2)) = 2 * n := by
      unfold vecWt; simp
    obtain ⟨w, hw, hww⟩ := isFlipPath_intermediate_wt hp (k := n) (Or.inl ⟨by rw [vecWt_zero]; omega, by rw [hwt1]; omega⟩)
    let S := Finset.univ.filter fun v : Fin (2 * n) => w v ≠ 0
    have hw_eq : w = fun v => if v ∈ S then (1 : ZMod 2) else 0 := funext fun v => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (w v) with h0 | h1
      · simp [h0]
      · simp [h1]
    refine ⟨w, hw, ?_⟩
    rw [ordInc_wt_eq QL w, hw_eq]
    exact balanced_cut_lower_bound G hexp S hww
  have hker : ∀ z, (queueDiffMat mr * QL.ordInc) *ᵥ z = 0 ↔ QL.ordInc *ᵥ z = 0 := fun z =>
    ⟨fun h => by rw [← Matrix.one_mul QL.ordInc, ← hLM, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero],
     fun h => by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hup : ∀ z, (queueDiffMat mr * QL.ordInc) *ᵥ z = 0 →
      HasBarrierLe (queueDiffMat mr * QL.ordInc) z (2 * q) := by
    intro z hz
    rcases (hconn z).mp ((hker z).mp hz) with rfl | rfl
    · exact hasBarrierLe_mono _ (Nat.zero_le _) (hasBarrierLe_zero _)
    · exact ordInc_prefix_barrier G QL
  have hcMinv_bound : ∀ cMinv, colWtLe (queueAccumMat mr) cMinv →
      ε * ((n / 2 : ℕ) : ℝ) ≤ (cMinv : ℝ) * ((2 * q : ℕ) : ℝ) := by
    intro cMinv hcmInv
    have h1_ne : (fun _ : Fin (2 * n) => (1 : ZMod 2)) ≠ 0 := fun h =>
      one_ne_zero (congrFun h ⟨0, by omega⟩)
    have h1_ker : QL.ordInc *ᵥ (fun _ => 1) = 0 := (hconn _).mpr (Or.inr rfl)
    obtain ⟨p, hp, hpk⟩ := ordInc_prefix_barrier G QL
    obtain ⟨y, hy, hge⟩ := hlow _ h1_ker h1_ne p hp
    have hback : vecWt (QL.ordInc *ᵥ y) ≤ cMinv * vecWt ((queueDiffMat mr * QL.ordInc) *ᵥ y) := by
      have : QL.ordInc *ᵥ y = queueAccumMat mr *ᵥ ((queueDiffMat mr * QL.ordInc) *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hLM, Matrix.one_mul]
      rw [this]; exact vecWt_mulVec_le_colWt _ cMinv hcmInv _
    have hle_nat : vecWt (QL.ordInc *ᵥ y) ≤ cMinv * (2 * q) :=
      le_trans hback (Nat.mul_le_mul_left cMinv (hpk y hy))
    exact le_trans hge (by exact_mod_cast hle_nat)
  have hpref_dist : min (vecWt (prefixVec (m := 2 * n) n))
      (vecWt ((fun _ : Fin (2 * n) => (1 : ZMod 2)) + prefixVec (m := 2 * n) n)) = n := by
    rw [vecWt_add_one_eq_card_sub, Fintype.card_fin, prefixVec_wt (by omega)]; omega
  have hpref_syn : vecWt ((queueDiffMat mr * QL.ordInc) *ᵥ prefixVec n) ≤ 2 * q := by
    rw [← Matrix.mulVec_mulVec]
    have h1 : ∀ r : Fin q, IsUnionIntervals 1 (fun i => (QL.ordInc *ᵥ prefixVec n) ⟨r, i⟩) := fun r =>
      ⟨fun _ => fun i => (QL.ordInc *ᵥ prefixVec n) ⟨r, i⟩,
       fun _ => queue_prefix_cut_is_interval G QL n r,
       fun i => by simp⟩
    simpa using queueDiffMat_union_intervals_wt_le mr (QL.ordInc *ᵥ prefixVec n) h1
  have hsound : (vecWt ((queueDiffMat mr * QL.ordInc) *ᵥ prefixVec n) : ℝ) / (n : ℝ) ≤
      (4 * (q : ℝ)) / ((2 * n : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h2n_eq : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [h2n_eq, show (4 * (q : ℝ)) / (2 * (n : ℝ)) = (2 * (q : ℝ)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hpref_syn) (le_of_lt hn_pos)
  exact ⟨hlow, hRM, hLM, hrm, hcm,
    rowWtLe_mul _ _ 2 2 hrm hrowH,
    colWtLe_mul _ _ 2 dmax hcm hcolH,
    hker, hup, hcMinv_bound, ⟨hpref_dist, hpref_syn, hsound⟩⟩

end QLDPCEnergyBarrier
end
