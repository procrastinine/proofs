import Kpz.Ballistic.ReciprocalGate
import Kpz.Ballistic.Generators

/-!
# Ballistic test with a quadratic auxiliary representation

Unlike a single irreducible representation, the leading coefficient
alone may leave all the summands invariant. The full quadratic gate
connects them and has scalar auxiliary commutant.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalDefect Kpz.ThermalCurrent.Quadratic

namespace LadderGate
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {N d s : ℕ}
    [NeZero d] {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {h σ : ℝ} {k : Two d} {η : Bond d} {y : Fin N → ℝ}
    (P : Quadratic V α s h)

omit [Nonempty α] [NeZero d] in
theorem expansion (hσ : σ ≠ 0) :
    Nonempty (Expansion (family P σ) 1
      (((σ/2:ℝ):ℂ)⁻¹ • P.X + (((σ/2:ℝ):ℂ)⁻¹ * ((h:ℂ)/2)) • 1)) := by
  let a := (σ/2)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (div_ne_zero hσ two_ne_zero)
  have hm : ContDiffAt ℝ 2 (fun x => a*x) 0 := contDiffAt_const.mul contDiffAt_id
  have hd : HasDerivAt (fun x => a*x) a 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul a
  refine ⟨⟨fun t => reciprocal P (a*t),?_,by rw [mul_zero,base],by simp,?_,?_⟩⟩
  · have hf : ContDiffAt ℝ 2 (reciprocal P) (a*0) := by rw [mul_zero]; exact smooth_at_zero P
    exact hf.comp 0 hm
  · have hf : HasDerivAt (reciprocal P) (Complex.I • P.W) (a*0) := by rw [mul_zero]; exact first P
    have ht := hf.scomp 0 hd
    rw [← Complex.coe_smul,smul_comm] at ht
    rw [Matrix.one_mul]
    simpa only [a,Complex.ofReal_inv,W,Quadratic.shift,X,smul_add,smul_smul] using! ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [at_inv P _ (mul_ne_zero ha (inv_ne_zero hu.ne')),mul_inv,inv_inv]
    simp only [inv_inv,gateFn,family]

open Gaps Kpz.ThermalOrder
open Kpz.ThermalOrder.Boundary (commute_of_bracket)
variable {p q : Fin N → ℝ} {β : ℝ}

theorem ballistic (Q : RationalSquare V) (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hV : 0 < V.cT) (hc : lieBracket 𝔤 p q = 0) (hv : V.act q ≠ 0)
    (U : Generators 𝔤 α) (hu : U.T = P.T)
    (htest : deriv (independent η β (U.act p) (V.act p) (U.act q) (V.act q) U.T V.T) 0 ≠ 0) :
    0 < Drude.spin (act_admissible he hi p) β V q := by
  obtain ⟨a⟩ := expansion P hσ
  let G := (act_admissible he hi p).limit β
  apply (Drude.spin_positive_iff _ _ (act_admissible he hi q).conserved hv).mpr
  have hf (v : Fin N → ℝ) (u : ℝ) :
      Commute (family P σ u).R (localCharge (U.act v) (V.act v)) := by
    rw [Generators.act,hu]
    exact total P σ u v
  rw [hu] at htest
  exact expansion_test (A:=P.T) (B:=V.T) a (Eventually.of_forall (regular P Q he hi hy ht))
    (Eventually.of_forall (simple P hV σ))
    (inv_ne_zero (by exact_mod_cast div_ne_zero hσ two_ne_zero))
    (U.act_herm p) (U.act_herm q) (U.commute hc) (commute_of_bracket hc).symm
    (act_admissible he hi q) G (G.susceptibility_positive _ (V.trace_act q) hv)
    (Eventually.of_forall (hf p)) (Eventually.of_forall (hf q)) htest

end LadderGate

end Kpz.Ballistic
