import Kpz.YangianBoundary.UniformSpreading
import Kpz.ThermalState.MidpointDecay

/-!
# Response of a current overlap in a field

Differentiating a connected overlap inserts a centered spin. We
use the sign convention of the Gibbs tilt, in which a physical field
of strength μ is evaluated at −μ.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H Q X J : Matrix ι ι ℂ} {β L : ℝ}

/-- The overlap per site between a conserved observable and a current. -/
def signal (H Q X J : Matrix ι ι ℂ) (β L s : ℝ) :=
  (connected (tilt H β Q s) 1 X J).re / L

/-- Three centered observables, in the indicated order. -/
def third (H : Matrix ι ι ℂ) (β : ℝ) (Q X J : Matrix ι ι ℂ) :=
  gibbs H β (centered H β Q * centered H β X * centered H β J)

lemma mean_center (hH : Hᴴ = H) (β : ℝ) (X : Matrix ι ι ℂ) :
    gibbs H β (centered H β X) = 0 := by
  rw [centered,gibbs_sub,gibbs_smul,gibbs_one _ _ hH,mul_one,sub_self]

lemma center_pair (hH : Hᴴ = H) (β : ℝ) (X J : Matrix ι ι ℂ) :
    gibbs H β (centered H β X * centered H β J) = connected H β X J := by
  unfold centered
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,gibbs_sub,gibbs_smul,gibbs_one _ _ hH,connected]
  ring

lemma shift_pair (hH : Hᴴ = H) (β : ℝ) (X J : Matrix ι ι ℂ) (x j : ℂ) :
    connected H β (X - x • (1 : Matrix ι ι ℂ)) (J - j • (1 : Matrix ι ι ℂ)) =
      connected H β X J := by
  simp only [connected,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,gibbs_sub,gibbs_smul,gibbs_one _ _ hH]
  ring

lemma third_eq (hH : Hᴴ = H) (β : ℝ) (Q X J : Matrix ι ι ℂ) :
    third H β Q X J = connected H β Q (X*J) -
      connected H β Q X * gibbs H β J - gibbs H β X * connected H β Q J := by
  rw [third,mul_assoc,gibbs_centered_mul]
  simp only [connected,centered,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,gibbs_sub,gibbs_smul,gibbs_one _ _ hH]
  ring

lemma signal_derivative (hH : Hᴴ = H) (hq : Qᴴ = Q) (hc : Commute H Q)
    (X J : Matrix ι ι ℂ) (β L s : ℝ) :
    HasDerivAt (signal H Q X J β L) (-(third (tilt H β Q s) 1 Q X J).re / L) s := by
  have hd (Y) := tilt_mean_deriv β hH hq hc Y s
  have h : HasDerivAt (fun u => connected (tilt H β Q u) 1 X J)
      (-third (tilt H β Q s) 1 Q X J) s := by
    rw [third_eq (tilt_herm hH hq β s)]
    convert (hd (X*J)).sub ((hd X).mul (hd J)) using 1 <;> first | rfl | ring
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h).div_const L

end Kpz.WeakField
