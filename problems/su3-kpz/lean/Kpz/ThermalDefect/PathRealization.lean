import Kpz.ThermalDefect.ChannelRigidity
import Kpz.ThermalDefect.PathExchange

/-!
# Identifying the restricted row with the normalized spectral gate

The physical space is the classical path with the prescribed contents.
The spin action and the extremal line identify its phase. No assumption
about a projected product of gates occurs in the input.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker ComplexConjugate Topology

namespace Kpz.ThermalDefect.Slots

variable {d k a s b m n : ℕ}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {P : Placement k d b m}

open Kpz.ThermalVertex
variable {N : ℕ} {G : LieAlg N} {F : Rep G (Fin k)}
  {A : Rep G ι} {V : Rep G (Fin d)} {R : RectangleModule ι k a s}
  {J I : Type*} [Fintype J] [Fintype I] {S : PairSpectrum A V J} {C : Coordinates J I}

lemma top_line {r : J} (hr : ∀ i, C.pos r i = 0) {v : ι × Fin d → ℂ}
    (hv : S.P r *ᵥ v = v) (z : ℂ) : spectralGate S C z *ᵥ v = v := by
  have ha : rawComplex C z r = 1 := by simp [rawComplex,hr]
  conv_lhs => rhs; rw [← hv]
  rw [spectralGate,mulVec_mulVec,S.op_right,ha,one_smul,hv]

omit [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
lemma product_vector (j : Matrix μ κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    ((1:Mat ι) ⊗ₖ j) *ᵥ (fun p => x p.1 * y p.2) =
        (fun p => x p.1 * (j *ᵥ y) p.2) := by
  funext ⟨u,v⟩
  rw [physical_fibre]
  change (j *ᵥ (fun k => x u * y k)) v = x u * (j *ᵥ y) v
  exact congrFun (mulVec_smul j (x u) y) v

/-- A prescribed classical highest weight in the physical copy. -/
def Placement.Top (P : Placement k d b m) (v : Fin d → ℂ) : Prop :=
  v ≠ 0 ∧ Extremal (fun i j => Gfull k (b*m) j i) (P.j *ᵥ v) (fun i => (level b m i:ℂ))

theorem Placement.IsPath.realizes [Nonempty ι] [Nonempty (Fin d)]
    (h : P.IsPath) (hf : CasimirShift F F swapM)
    (hv : P.Carries F V) (hb : b ≤ k) (ha : a ≤ k)
    (hr : CasimirShift A F (flatten R.centered)) (hc : C.Matches S) (hp : Phases C)
    {v : Fin d → ℂ} (hw : P.Top v) {r : J} (h₀ : ∀ i, C.pos r i = 0)
    (ht : S.P r *ᵥ (fun p => R.ξ p.1 * v p.2) = (fun p => R.ξ p.1 * v p.2)) :
    P.realizes R (spectralGate S C) := by
  intro z hz
  obtain ⟨w,he⟩ := (Channel.spectral_exchange hc hp (Or.inl hz)).unique
    (h.exchange hf hv ha hr z) hz (hp.unit S (Or.inl hz))
  have heq : Restricts P.j (orderedSlots (slotGate R z)) (P.gate R z) := h.restricts R z
  have htop := top_line h₀ ht z
  have hv₀ : P.j *ᵥ v ≠ 0 := by
    intro hj
    apply hw.1
    have hl := congrArg (P.p *ᵥ ·) hj
    rwa [mulVec_mulVec,P.left,one_mulVec,mulVec_zero] at hl
  have hm := (h (P.j *ᵥ v)).mp (by
    rw [mulVec_mulVec,Matrix.mul_assoc,P.left,Matrix.mul_one])
  have hval : w = topPolynomial a s b m z := by
    apply top_polynomial R hb z hv₀ hw.2 hm
    have hh := congrArg (· *ᵥ (fun p : ι × Fin d => R.ξ p.1 * v p.2))
      (show orderedSlots (slotGate R z) * ((1:Mat ι) ⊗ₖ P.j) =
        ((1:Mat ι) ⊗ₖ P.j) * P.gate R z from heq)
    rw [← mulVec_mulVec,← mulVec_mulVec,he,smul_mulVec,htop,mulVec_smul,
      product_vector] at hh
    exact hh
  rw [he,hval] at heq
  exact heq

end Kpz.ThermalDefect.Slots
