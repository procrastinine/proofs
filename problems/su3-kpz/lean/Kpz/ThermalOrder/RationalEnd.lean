import Kpz.ThermalOrder.EndPositive

/-!
# End response for rational bonds

A pair of commuting Lie algebra elements supplies the conserved field
and the measured direction. For any third element in the same Cartan
subalgebra the ordered operator is conserved by its total charge, so
the end formula applies throughout the variation of the field.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalOrder

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ p q : One d}

namespace Boundary

variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d} {σ : ℝ}

theorem commute_of_bracket {a b : Fin N → ℝ} (h : lieBracket 𝔤 a b = 0) :
    Commute (V.act b) (V.act a) := by
  have e := act_bracket (V:=V) a b
  rw [h,V.act_zero,smul_zero] at e
  exact (sub_eq_zero.mp e).symm

theorem rational_end (he : η.h = toCfg k) (hi : Invariant V k)
    {y : Fin N → ℝ} (hy : y ≠ 0) (hr : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    {f a b : Fin N → ℝ} (hfa : lieBracket 𝔤 f a = 0)
    (hfb : lieBracket 𝔤 f b = 0) (hab : lieBracket 𝔤 a b = 0) (β : ℝ) :
    endMean η β (V.act f) (V.act b) =
      ∫ v in (0:ℝ)..1, bulkMean η (v*β) (V.act f) (V.act b) ∧
    HasDerivAt (fun t => (endMean η β (vary (V.act f) (V.act a) t) (V.act b)).re)
      (∫ v in (0:ℝ)..1, chi (act_admissible he hi f) (v*β) (V.act b) (V.act a)) 0 := by
  refine end_response (act_admissible he hi f) (act_admissible he hi a)
    (commute_of_bracket hfa) (V.act_herm b) (commute_of_bracket hfb)
    (commute_of_bracket hab) hσ (fun t n => ?_) β
  refine ⟨Kpz.Yangian.ordered V (V.act b) (n+1),
    fun j => (hr.all hi hy b).bond he hi j,?_⟩
  simp only [vary,Kpz.Lax.loc_add,Kpz.Lax.loc_smul,sum_add_distrib,← Finset.smul_sum]
  exact (ordered_commutes hfb _).add_right ((ordered_commutes hab _).smul_right _)

end Boundary

end Kpz.ThermalOrder
