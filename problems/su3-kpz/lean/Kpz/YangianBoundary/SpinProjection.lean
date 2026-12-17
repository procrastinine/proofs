import Kpz.YangianBoundary.InsertionLimit
import Kpz.ThermalHierarchy.Boundary
import Kpz.LaxChain.RowCoefficient

/-!
# Longitudinal projection of the polarization

The field vector need not have unit length. Multiplying the pressure
by its squared length lets us separate a longitudinal spin from a
remainder with zero derivative, without dividing by a component of
the vector or changing the Lie basis.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

def sizeSq (v : Fin N → ℝ) := ∑ b, v b ^ 2

def spin (V : Rep G (Fin d)) (v : Fin N → ℝ) : Option (Fin N) → ℝ → ℝ
  | none => polarization V v (V.act v)
  | some b => fun μ =>
    sizeSq v * polarization V v (V.T b) μ - v b * polarization V v (V.act v) μ

def projected : Option (Fin N) → Flows → ℝ → ℝ
  | none => fun x => edge Q v x (V.act v)
  | some b => fun x => edge Q v x (V.T b)

lemma projection (x : Flows) :
    ∑ j, spin V v j μ * projected Q v j x μ = sizeSq v * pairing Q v μ x := by
  simp only [Fintype.sum_option,spin,projected,edge_direction,pairing,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  ring

omit [NeZero d] in
lemma polarization_zero (A : One d) :
    polarization V v A 0 = (ntr A).re := by
  simp [polarization,gibbs,partition,weight,ntr,div_eq_inv_mul]

theorem polarization_deriv (A : One d) :
    HasDerivAt (polarization V v A) (ntr (V.act v * A)).re 0 := by
  have h : (-V.act v)ᴴ = -V.act v := by rw [conjTranspose_neg,V.act_herm]
  have hd := tilt_real_deriv 1 (H:=0) (by simp) h (Commute.zero_left _) A 0
  have e (μ : ℝ) : tilt 0 1 (-V.act v) μ = (-μ) • V.act v := by
    rw [tilt,one_smul,zero_add,smul_neg,neg_smul]
  have g (X : One d) : gibbs 0 1 X = ntr X := by
    simp [gibbs,partition,weight,ntr,div_eq_inv_mul]
  have en (X : One d) : ntr (-X) = -ntr X := by rw [ntr,ntr,trace_neg,mul_neg]
  simp only [e,connected,neg_zero,zero_smul,neg_mul,g,en,V.ntr_act,zero_mul,
    sub_zero,Complex.neg_re,neg_neg] at hd
  exact hd

omit [NeZero d] in
theorem spin_zero (V : Rep G (Fin d)) (v : Fin N → ℝ) (j : Option (Fin N)) :
    spin V v j 0 = 0 := by
  cases j <;> simp [spin,polarization_zero,V.ntr_act,V.ntr_T]

theorem spin_deriv (V : Rep G (Fin d)) (v : Fin N → ℝ) (j : Option (Fin N)) :
    HasDerivAt (spin V v j) (if j = none then ms (V.act v) else 0) 0 := by
  have hd := polarization_deriv (V:=V) v (V.act v)
  cases j with
  | none =>
    rw [spin,ite_eq_left rfl,ms,V.act_herm]
    exact hd
  | some b =>
    have hb := polarization_deriv (V:=V) v (V.T b)
    rw [ntr_mul_comm,V.ntr_T_mul_act,Complex.re_ofReal_mul,Complex.ofReal_re] at hb
    rw [Kpz.LaxChain.ntr_act_mul_act,Complex.ofReal_re] at hd
    rw [spin,ite_eq_right (by simp)]
    refine ((hb.const_mul (sizeSq v)).sub (hd.const_mul (v b))).congr_deriv ?_
    unfold sizeSq
    ring

theorem projected_zero (j : Option (Fin N)) (x : Flows) :
    projected Q v j x 0 = 0 := by
  cases j
  · exact edge_zero Q v x v
  · exact edge_basis_zero Q v x _

theorem projected_smooth (j : Option (Fin N)) (x : Flows) :
    DifferentiableAt ℝ (projected Q v j x) μ := by
  cases j <;> exact (edge_hasDerivAt Q v μ x _).differentiableAt

end Kpz.Yangian.BoundaryRow
