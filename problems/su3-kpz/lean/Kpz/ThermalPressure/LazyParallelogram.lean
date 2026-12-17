import Kpz.ThermalPressure.LazyTensorEnergy

/-!
# The full commutator estimate for complex multiplets
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Finset
open Kpz.Profile.Scatter.Recovery Kpz.Profile.Casimir Kpz.Profile.Cut Kpz.Rows.Gate

variable {S Z X : Tensor α d} {ρ L : ℝ}

lemma split_mass (X : Tensor α d) :
    Gap.mass (X+Xᴴ) + Gap.mass (Complex.I • (X-Xᴴ)) = 4 * Gap.mass X := by
  simp only [← flatten_energy, map_add,map_sub,map_smul,← flatten_adjoint,hn_smul,
    Complex.norm_I,one_mul]
  rw [← sub_neg_eq_add (flatten X),hn_sub_sq,hn_sub_sq,hn_neg,conjTranspose_neg,Matrix.neg_mul,
    trace_neg,Complex.neg_re,hn_adjoint]
  ring

lemma split_energy (R : Gate α d) (X : Tensor α d) :
    energy (gateTensor R) (X+Xᴴ) + energy (gateTensor R) (Complex.I • (X-Xᴴ)) =
      4 * energy (gateTensor R) X := by
  have hs : onTensor (defectMap R) (X+Xᴴ) =
      onTensor (defectMap R) X + (onTensor (defectMap R) X)ᴴ := by
    ext i j : 1
    simp only [onTensor,Matrix.of_apply,Matrix.add_apply,map_add,conjTranspose_apply,
      Matrix.star_eq_conjTranspose,defect_star]
  have hd : onTensor (defectMap R) (Complex.I • (X-Xᴴ)) =
      Complex.I • (onTensor (defectMap R) X - (onTensor (defectMap R) X)ᴴ) := by
    ext i j : 1
    simp only [onTensor,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,map_sub,
      map_smul,conjTranspose_apply,Matrix.star_eq_conjTranspose,defect_star]
  rw [defect_energy,defect_energy,defect_energy,hs,hd,split_mass]

lemma complex_gap (h : Gap.Quadratic (gateTensor R) S ρ L)
    (hs : Zᴴ = Z) (hx : Brackets Z X) (ht : trace X = 0) {z : ℂ}
    (he : S = Z + z • 1) :
    d*Gap.mass X ≤ 314*L^2*Gap.energy (gateTensor R) X := by
  have hx' := Ward.adjoint_brackets hx hs
  have hr : Gap.Covariant S (X+Xᴴ) := by
    refine ⟨by rw [he]; exact (hx.sum hx').left_scalar _,?_,?_⟩
    · change trace (X+Xᴴ) = 0
      rw [trace_add,trace_conjTranspose,ht,star_zero,add_zero]
    · rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have hi : Gap.Covariant S (Complex.I • (X-Xᴴ)) := by
    refine ⟨by rw [he]; exact ((hx.sub hx').smul _).left_scalar _,?_,?_⟩
    · change trace (Complex.I • (X-Xᴴ)) = 0
      rw [trace_smul,trace_sub,trace_conjTranspose,ht,star_zero,sub_zero,smul_zero]
    · rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
        Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have hp := add_le_add (h.whole_site hr h.operator) (h.whole_site hi h.operator)
  rw [← mul_add,← mul_add,split_mass,split_energy] at hp
  linarith only [hp]

end HalfLine

end Kpz.ThermalPressure

