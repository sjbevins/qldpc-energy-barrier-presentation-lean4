module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
set_option autoImplicit false

/-!
# Presentation Dependence of Energy Barriers: Specification

Definitions mirroring `Challenge.lean` verbatim (without unproved `sorry` theorems).
-/
@[expose] public section
namespace QLDPCEnergyBarrier
open Matrix

section Core
/-- Hamming weight of a binary vector. -/
def vecWt {ι : Type} [Fintype ι] (v : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card
/-- Every row of `H` has Hamming weight at most `w`. -/
def rowWtLe {m n : Type} [Fintype n] (H : Matrix m n (ZMod 2)) (w : ℕ) : Prop :=
  ∀ i, vecWt (H i) ≤ w
/-- Every column of `H` has Hamming weight at most `c`. -/
def colWtLe {m n : Type} [Fintype m] (H : Matrix m n (ZMod 2)) (c : ℕ) : Prop :=
  ∀ j, vecWt (fun i => H i j) ≤ c
/-- Single-flip path in `𝔽₂ⁿ` from `y` to `z`. -/
def IsFlipPath {n : Type} [Fintype n] (y z : n → ZMod 2) (p : List (n → ZMod 2)) : Prop :=
  p.head? = some y ∧ p.getLast? = some z ∧ p.IsChain (fun a b => vecWt (a + b) = 1)
/-- Classical energy barrier upper bound `E_H(z) ≤ B` (witnessed by a path). -/
def HasBarrierLe {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (z : n → ZMod 2) (B : ℕ) : Prop :=
  ∃ p, IsFlipPath 0 z p ∧ ∀ y ∈ p, vecWt (H *ᵥ y) ≤ B
/-- Classical energy barrier lower bound `E_H(z) ≥ B` (`ℕ` threshold). -/
def HasBarrierGe {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (z : n → ZMod 2) (B : ℕ) : Prop :=
  ∀ p, IsFlipPath 0 z p → ∃ y ∈ p, B ≤ vecWt (H *ᵥ y)
/-- Classical energy barrier lower bound `E_H(z) ≥ r` (`ℝ` threshold). -/
def HasBarrierGeR {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n (ZMod 2)) (z : n → ZMod 2) (r : ℝ) : Prop :=
  ∀ p, IsFlipPath 0 z p → ∃ y ∈ p, r ≤ (vecWt (H *ᵥ y) : ℝ)
/-- Quantum class barrier upper bound `E_{HX}[z] ≤ B` modulo `rowsp HZ`. -/
def HasClassBarrierLe {mX mZ n : Type} [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (z : n → ZMod 2) (B : ℕ) : Prop :=
  ∃ z', (∃ v, z' = z + HZᵀ *ᵥ v) ∧ HasBarrierLe HX z' B
/-- Quantum class barrier lower bound `E_{HX}[z] ≥ B` modulo `rowsp HZ`. -/
def HasClassBarrierGe {mX mZ n : Type} [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (z : n → ZMod 2) (B : ℕ) : Prop :=
  ∀ z', (∃ v, z' = z + HZᵀ *ᵥ v) → HasBarrierGe HX z' B
/-- Quantum class barrier lower bound `E_{HX}[z] ≥ r` (`ℝ` threshold). -/
def HasClassBarrierGeR {mX mZ n : Type} [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (z : n → ZMod 2) (r : ℝ) : Prop :=
  ∀ z', (∃ v, z' = z + HZᵀ *ᵥ v) → HasBarrierGeR HX z' r
/-- Number of encoded logical qubits `dim(ker HX / rowsp HZ)`. -/
noncomputable def cssNumLogicals {mX mZ n : Type}
    [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (LinearMap.ker HX.mulVecLin ⧸
      (LinearMap.range HZᵀ.mulVecLin).comap (LinearMap.ker HX.mulVecLin).subtype)
/-- Exact CSS Z-distance witness: attained minimum weight of nontrivial Z-logicals. -/
def IsExactLogicalDist {mX mZ n : Type} [Fintype mX] [Fintype mZ] [Fintype n] [DecidableEq n]
    (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (d : ℕ) : Prop :=
  let nt z := HX *ᵥ z = 0 ∧ ∀ v, HZᵀ *ᵥ v ≠ z
  (∃ z, nt z ∧ vecWt z = d) ∧ ∀ z, nt z → d ≤ vecWt z
end Core

section Pillar2Defs
/-- Block-diagonal unit lower-bidiagonal queue differentiator `M = ⨁_r D_r`. -/
def queueDiffMat {q : ℕ} (mr : Fin q → ℕ) :
    Matrix (Σ r : Fin q, Fin (mr r)) (Σ r : Fin q, Fin (mr r)) (ZMod 2) :=
  Matrix.of fun a b => if a.1 = b.1 ∧ (a.2.val = b.2.val ∨ a.2.val = b.2.val + 1) then 1 else 0
/-- Inverse of `queueDiffMat`: block-diagonal lower-triangular accumulator. -/
def queueAccumMat {q : ℕ} (mr : Fin q → ℕ) :
    Matrix (Σ r : Fin q, Fin (mr r)) (Σ r : Fin q, Fin (mr r)) (ZMod 2) :=
  Matrix.of fun a b => if a.1 = b.1 ∧ b.2.val ≤ a.2.val then 1 else 0
/-- Half-open interval indicator on a single linearly ordered check class. -/
def IsInterval {r : ℕ} (s : Fin r → ZMod 2) : Prop :=
  ∃ a b : ℕ, ∀ i : Fin r, s i ≠ 0 ↔ a ≤ i.val ∧ i.val < b
/-- Union of at most `p` intervals on a single linearly ordered check class. -/
def IsUnionIntervals {r : ℕ} (p : ℕ) (s : Fin r → ZMod 2) : Prop :=
  ∃ f : Fin p → (Fin r → ZMod 2), (∀ k, IsInterval (f k)) ∧ ∀ i, s i = ∑ k, f k i
/-- Balanced bipartite (multi)graph on `Fin (2 * n)` with vertex layout order `<`. -/
structure BipartiteGraph (n : ℕ) where
  (E : Type) (instFintypeE : Fintype E) (instDecidableEqE : DecidableEq E)
  (leftEnd rightEnd : E → Fin (2 * n)) (lt_ends : ∀ e, leftEnd e < rightEnd e)
  (isLeft : Fin (2 * n) → Bool)
  (left_card : (Finset.univ.filter fun v => isLeft v = true).card = n)
  (bipartite : ∀ e, isLeft (leftEnd e) ≠ isLeft (rightEnd e))
attribute [instance] BipartiteGraph.instFintypeE BipartiteGraph.instDecidableEqE
/-- Edge-vertex incidence matrix of a `BipartiteGraph`. -/
def BipartiteGraph.incMat {n : ℕ} (G : BipartiteGraph n) : Matrix G.E (Fin (2 * n)) (ZMod 2) :=
  Matrix.of fun e v => if v = G.leftEnd e ∨ v = G.rightEnd e then 1 else 0
/-- Vertex neighborhood of `S` in `G`. -/
def BipartiteGraph.nbrs {n : ℕ} (G : BipartiteGraph n) (S : Finset (Fin (2 * n))) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter fun v =>
    ∃ e : G.E, (G.leftEnd e ∈ S ∧ G.rightEnd e = v) ∨ (G.rightEnd e ∈ S ∧ G.leftEnd e = v)
/-- Maximum vertex degree of `G` (counted with multiplicity). -/
def BipartiteGraph.maxDegLe {n : ℕ} (G : BipartiteGraph n) (dmax : ℕ) : Prop :=
  ∀ v : Fin (2 * n), (Finset.univ.filter fun e : G.E => G.leftEnd e = v ∨ G.rightEnd e = v).card ≤ dmax
/-- One-sided bipartite `ε`-expander (`|N(X)| ≥ (1 + ε)|X|` for `X ⊆ L`, `|X| ≤ n/2`). -/
def BipartiteGraph.IsOneSidedExpander {n : ℕ} (G : BipartiteGraph n) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ X : Finset (Fin (2 * n)),
    (∀ v ∈ X, G.isLeft v = true) → 2 * X.card ≤ n →
    (1 + ε) * (X.card : ℝ) ≤ ((G.nbrs X).card : ℝ)
/-- Two-sided bipartite `ε`-expander. -/
def BipartiteGraph.IsTwoSidedExpander {n : ℕ} (G : BipartiteGraph n) (ε : ℝ) : Prop :=
  G.IsOneSidedExpander ε ∧ ∀ Y : Finset (Fin (2 * n)),
    (∀ v ∈ Y, G.isLeft v = false) → 2 * Y.card ≤ n →
    (1 + ε) * (Y.card : ℝ) ≤ ((G.nbrs Y).card : ℝ)
/-- A `q`-queue layout of `G` along `Fin (2 * n)`, lexicographically ordered per queue. -/
structure QueueLayout {n : ℕ} (G : BipartiteGraph n) (q : ℕ) (mr : Fin q → ℕ) where
  eIdx : (Σ r : Fin q, Fin (mr r)) ≃ G.E
  lex : ∀ r i j, i < j →
    G.leftEnd (eIdx ⟨r, i⟩) < G.leftEnd (eIdx ⟨r, j⟩) ∨
    (G.leftEnd (eIdx ⟨r, i⟩) = G.leftEnd (eIdx ⟨r, j⟩) ∧
      G.rightEnd (eIdx ⟨r, i⟩) ≤ G.rightEnd (eIdx ⟨r, j⟩))
  no_nest : ∀ r i j, ¬ (G.leftEnd (eIdx ⟨r, i⟩) < G.leftEnd (eIdx ⟨r, j⟩) ∧
    G.rightEnd (eIdx ⟨r, j⟩) < G.rightEnd (eIdx ⟨r, i⟩))
/-- Incidence matrix ordered by queue layout classes. -/
def QueueLayout.ordInc {n q : ℕ} {mr : Fin q → ℕ} {G : BipartiteGraph n}
    (QL : QueueLayout G q mr) : Matrix (Σ r : Fin q, Fin (mr r)) (Fin (2 * n)) (ZMod 2) :=
  Matrix.of fun idx v => G.incMat (QL.eIdx idx) v
/-- Prefix indicator vector `1_{V_t}` (`v.val < t`). -/
def prefixVec {m : ℕ} (t : ℕ) : Fin m → ZMod 2 := fun v => if v.val < t then 1 else 0
end Pillar2Defs

section Pillar3Defs
/-- Kronecker product `M ⊗ N` over `𝔽₂`. -/
def kronMat {α : Type} (M N : Matrix α α (ZMod 2)) : Matrix (α × α) (α × α) (ZMod 2) :=
  Matrix.of fun (a₁, a₂) (b₁, b₂) => M a₁ b₁ * N a₂ b₂
/-- Canonical `X`-check matrix `(A ⊗ I_E, I_E ⊗ A)` of the self-hypergraph product of `A`. -/
def hgpHX {E V : Type} [DecidableEq E] (A : Matrix E V (ZMod 2)) :
    Matrix (E × E) ((V × E) ⊕ (E × V)) (ZMod 2) :=
  Matrix.of fun (e₁, e₂) col => match col with
    | Sum.inl (v, e') => if e₂ = e' then A e₁ v else 0
    | Sum.inr (e', v) => if e₁ = e' then A e₂ v else 0
/-- Canonical `Z`-check matrix `(I_V ⊗ A, A ⊗ I_V)ᵀ` of the self-hypergraph product of `A`. -/
def hgpHZ {E V : Type} [DecidableEq V] (A : Matrix E V (ZMod 2)) :
    Matrix (V × V) ((V × E) ⊕ (E × V)) (ZMod 2) :=
  Matrix.of fun (v₁, v₂) col => match col with
    | Sum.inl (v, e) => if v₁ = v then A e v₂ else 0
    | Sum.inr (e, v) => if v₂ = v then A e v₁ else 0
end Pillar3Defs

section Pillar4Defs
/-- Base Tanner (multi)graph with bit set `B1`, check set `B0`, and degree bounds `(cB, rB)`. -/
structure TannerBase where
  (B1 B0 KE : Type) (instFintypeB1 : Fintype B1) (instFintypeB0 : Fintype B0)
  (instFintypeKE : Fintype KE) (instDecidableEqB1 : DecidableEq B1)
  (instDecidableEqB0 : DecidableEq B0) (src : KE → B1) (dst : KE → B0) (cB rB : ℕ)
  (bit_deg_le : ∀ b : B1, (Finset.univ.filter fun κ : KE => src κ = b).card ≤ cB)
  (chk_deg_le : ∀ c : B0, (Finset.univ.filter fun κ : KE => dst κ = c).card ≤ rB)
attribute [instance] TannerBase.instFintypeB1 TannerBase.instFintypeB0 TannerBase.instFintypeKE
  TannerBase.instDecidableEqB1 TannerBase.instDecidableEqB0
/-- Base check matrix `H_B` (edge multiplicities modulo 2). -/
def TannerBase.checkMat (T : TannerBase) : Matrix T.B0 T.B1 (ZMod 2) :=
  Matrix.of fun c b => ((Finset.univ.filter fun κ : T.KE => T.src κ = b ∧ T.dst κ = c).card : ZMod 2)
/-- Boundary matrix `∂ : F₁ → F₀` of the cycle graph `C_L` (edge `g` joins `g` and `g + 1`). -/
def cycBdry (L : ℕ) : Matrix (ZMod L) (ZMod L) (ZMod 2) :=
  Matrix.of fun f g => if f = g ∨ f = g + 1 then 1 else 0
/-- Automorphism of the cycle `C_L` acting compatibly on vertices and edges. -/
structure CycleAut (L : ℕ) where
  (vMap eMap : Equiv.Perm (ZMod L)) (comm : ∀ f g, cycBdry L (vMap f) (eMap g) = cycBdry L f g)
/-- `X`-check matrix of the cycle-fibre bundle over `T` with fibre `C_L` and edge twists. -/
def bundleHX (T : TannerBase) (L : ℕ) [NeZero L] (twist : T.KE → CycleAut L) :
    Matrix (T.B0 × ZMod L) ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) (ZMod 2) :=
  Matrix.of fun (c, f) col => match col with
    | Sum.inl (b, f') => ((Finset.univ.filter fun κ : T.KE =>
        T.src κ = b ∧ T.dst κ = c ∧ (twist κ).vMap f' = f).card : ZMod 2)
    | Sum.inr (c', g) => if c = c' then cycBdry L f g else 0
/-- `Z`-check matrix of the cycle-fibre bundle over `T` with fibre `C_L` and edge twists. -/
def bundleHZ (T : TannerBase) (L : ℕ) [NeZero L] (twist : T.KE → CycleAut L) :
    Matrix (T.B1 × ZMod L) ((T.B1 × ZMod L) ⊕ (T.B0 × ZMod L)) (ZMod 2) :=
  Matrix.of fun (b, g) col => match col with
    | Sum.inl (b', f) => if b = b' then cycBdry L f g else 0
    | Sum.inr (c, g') => ((Finset.univ.filter fun κ : T.KE =>
        T.src κ = b ∧ T.dst κ = c ∧ (twist κ).eMap g = g').card : ZMod 2)
end Pillar4Defs

end QLDPCEnergyBarrier
end
