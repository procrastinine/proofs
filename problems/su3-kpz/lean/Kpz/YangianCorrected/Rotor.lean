import Kpz.YangianCorrected.NodeInterpolation
import Kpz.YangianCorrected.DoubletBounds
import Kpz.YangianCorrected.CoefficientTrace
import Kpz.Profile.ScatterMiddleHS

/-!
# A rotation of a doublet with entries that almost commute

The product of the rational gates between a doublet and a list of registers
is a polynomial in the shift of the rapidity. Its value at zero is unitary,
and the size of all other coefficients and of the commutators of its entries
is measured by one small number. We collect the identities that such a
product satisfies exactly.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil
attribute [local instance 100] LieRing.ofAssociativeRing

structure Rotor (α : Type) [Fintype α] [DecidableEq α] (K δ : ℝ) where
  degree : ℕ
  coefficient : ℕ → Block (Mat α)
  scale : ℂ → ℂ
  decay : ∀ n, ‖flatten (coefficient n)‖ ≤ δ^n / n.factorial
  unit : (flatten (coefficient 0))ᴴ * flatten (coefficient 0) = 1
  exchange : ∀ (v w : ℂ) (i j k l : Fin 2),
    (v-w) • ⁅value coefficient degree v i j,value coefficient degree w k l⁆ =
      Complex.I • (value coefficient degree w k j * value coefficient degree v i l -
        value coefficient degree v k j * value coefficient degree w i l)
  crossing : ∀ w : ℂ, sharp (value coefficient degree (w-Complex.I)) *
    value coefficient degree w = scale w • 1
  scale_near : ∀ w : ℂ, ‖scale w - 1‖ ≤ Real.exp (K*δ*(1+‖w‖)) - 1
  commutator : ‖⁅thA (r:=2) 0 (flatten (coefficient 0)),
    thA (r:=2) 1 (flatten (coefficient 0))⁆‖ ≤ K*δ

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {K δ : ℝ} (G : Rotor α K δ)

/-- The matrix at a shift w. -/
def at' (w : ℂ) : Block (Mat α) := value G.coefficient G.degree w

theorem at_zero : G.at' 0 = G.coefficient 0 := by
  rw [at',value,Finset.sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero,one_smul]
  · intro n _ hn
    rw [zero_pow hn,zero_smul]

private theorem flatten_value (w : ℂ) : flatten (G.at' w) =
    ∑ n ∈ range (G.degree+1), w^n • flatten (G.coefficient n) := by
  simp only [at',value,map_sum,map_smul]

private theorem term_bound (w : ℂ) (n : ℕ) :
    ‖w^n • flatten (G.coefficient n)‖ ≤ (δ*‖w‖)^n / n.factorial := by
  rw [norm_smul,norm_pow]
  calc _ ≤ ‖w‖^n * (δ^n / n.factorial) := by gcongr; exact G.decay n
    _ = _ := by rw [mul_pow]; ring

theorem at_norm (hδ : 0 ≤ δ) (w : ℂ) : ‖flatten (G.at' w)‖ ≤ Real.exp (δ*‖w‖) := by
  rw [G.flatten_value]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => G.term_bound w n).trans
    (Real.sum_le_exp_of_nonneg (by positivity) _))

theorem at_near (hδ : 0 ≤ δ) (w : ℂ) :
    ‖flatten (G.at' w) - flatten (G.at' 0)‖ ≤ Real.exp (δ*‖w‖) - 1 := by
  rw [G.at_zero,G.flatten_value,Finset.sum_range_succ',pow_zero,one_smul,add_sub_cancel_right]
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ δ*‖w‖ by positivity) (G.degree+1)
  rw [Finset.sum_range_succ',pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => G.term_bound w (n+1)).trans ?_)
  linarith

/-- The commutator with an operator on the registers, for all entries at once. -/
def drift (F : Mat α) (X : Block (Mat α)) : ℝ := normalizedHS (flatten ⁅X,Fundamental.scalar F⁆)

theorem drift_nonneg (F : Mat α) (X : Block (Mat α)) : 0 ≤ drift F X := normalizedHS_nonneg _

theorem drift_add (F : Mat α) (X Y : Block (Mat α)) : drift F (X+Y) ≤ drift F X + drift F Y := by
  rw [drift,add_lie,map_add]
  exact normalizedHS_add_le _ _

theorem drift_smul (F : Mat α) (z : ℂ) (X : Block (Mat α)) : drift F (z•X) = ‖z‖*drift F X := by
  rw [drift,smul_lie,map_smul,hs_smul]
  rfl

def driftSeminorm (F : Mat α) : Seminorm ℂ (Block (Mat α)) :=
  Seminorm.of (drift F) (drift_add F) (drift_smul F)

theorem drift_mul (F : Mat α) (X Y : Block (Mat α)) :
    drift F (X*Y) ≤ ‖flatten X‖*drift F Y + drift F X*‖flatten Y‖ := by
  have h : ⁅X*Y,Fundamental.scalar F⁆ = X*⁅Y,Fundamental.scalar F⁆ + ⁅X,Fundamental.scalar F⁆*Y := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [drift,h,map_add,map_mul,map_mul]
  exact (normalizedHS_add_le _ _).trans (add_le_add (hs_mul_left _ _) (hs_mul_right _ _))

theorem drift_scalar (F : Mat α) (z : ℂ) : drift F (z•1) = 0 := by
  rw [drift,smul_lie,Ring.lie_def,one_mul,mul_one,sub_self,smul_zero,map_zero]
  simp [normalizedHS,hn]

/-- The commutator with an inverse. -/
theorem drift_inverse (F : Mat α) {X Y : Block (Mat α)} (h₁ : X*Y = 1) (h₂ : Y*X = 1) :
    drift F Y ≤ ‖flatten Y‖^2*drift F X := by
  have h : ⁅Y,Fundamental.scalar F⁆ = -(Y*⁅X,Fundamental.scalar F⁆*Y) := by
    simp only [Ring.lie_def,mul_sub,sub_mul]
    rw [← mul_assoc Y X,h₂,one_mul,mul_assoc Y (_*X),mul_assoc _ X,h₁,mul_one]
    abel
  rw [drift,h,map_neg,map_mul,map_mul,← neg_one_smul ℂ,hs_smul,norm_neg,norm_one,one_mul]
  calc _ ≤ ‖flatten Y‖*drift F X*‖flatten Y‖ := (hs_mul_right _ _).trans (by gcongr; exact hs_mul_left _ _)
    _ = _ := by ring

theorem hs_flatten (X : Block (Mat α)) :
    normalizedHS (flatten X)^2 = (2:ℝ)⁻¹ * ∑ i, ∑ j, normalizedHS (X i j)^2 := by
  have h : hn (flatten X)^2 = ∑ i, ∑ j, hn (X i j)^2 := hn_sq_blkM (flatten X)
  simp only [normalizedHS,div_pow,← Finset.sum_div]
  rw [h,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Fintype.card_prod,Fintype.card_fin]
  push_cast
  field_simp

theorem drift_sharp (F : Mat α) (X : Block (Mat α)) : drift F (sharp X) = drift F X := by
  have h : ⁅sharp X,Fundamental.scalar F⁆ = sharp ⁅X,Fundamental.scalar F⁆ := by
    rw [Ring.lie_def,Ring.lie_def,sharp_sub,sharp_left,sharp_right]
  have hn (A : Mat α) : normalizedHS (-A) = normalizedHS A := by
    rw [← neg_one_smul ℂ,hs_smul,norm_neg,norm_one,one_mul]
  rw [drift,h,drift,← sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _),hs_flatten,hs_flatten]
  simp only [Fin.sum_univ_two,sharp_apply]
  simp [hn]
  ring

theorem drift_entry (F : Mat α) (X : Block (Mat α)) (i j : Fin 2) :
    normalizedHS ⁅X i j,F⁆ ≤ 2*drift F X := by
  have he : ⁅X,Fundamental.scalar F⁆ i j = ⁅X i j,F⁆ := by
    rw [Ring.lie_def,Matrix.sub_apply,mul_scalar,scalar_mul,Ring.lie_def]
  have h : normalizedHS ⁅X i j,F⁆^2 ≤ 2*drift F X^2 := by
    rw [drift,hs_flatten,← mul_assoc,mul_inv_cancel₀ two_ne_zero,one_mul,← he]
    exact (Finset.single_le_sum (f:=fun j => normalizedHS (⁅X,Fundamental.scalar F⁆ i j)^2)
      (fun _ _ => by positivity) (mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, normalizedHS (⁅X,Fundamental.scalar F⁆ i j)^2)
      (fun _ _ => by positivity) (mem_univ i))
  refine le_of_sq_le_sq (h.trans ?_) (mul_nonneg two_pos.le (drift_nonneg F X))
  nlinarith [sq_nonneg (drift F X)]

private theorem inverse_right {X Y : Block (Mat α)} (h : X*Y = 1) : Y*X = 1 := by
  have he : flatten X*flatten Y = 1 := by rw [← map_mul,h,map_one]
  have hi : Function.Injective (flatten (α:=α)) := by
    intro A B hAB
    ext i j a b
    exact congrFun (congrFun hAB (a,i)) (b,j)
  apply hi
  rw [map_mul,map_one]
  exact mul_eq_one_comm.mp he

theorem unit_right : flatten (G.at' 0) * (flatten (G.at' 0))ᴴ = 1 := by
  rw [G.at_zero]
  exact mul_eq_one_comm.mp G.unit

/-- Multiplication by a matrix near a unitary one bounds the norm from below. -/
private theorem factor_bound {ι : Type} [Fintype ι] [DecidableEq ι] {A X U : Mat ι} {ε : ℝ}
    (hu : U*Uᴴ = 1) (hn : ‖Uᴴ‖ ≤ 1) (hx : ‖X-U‖ ≤ ε) : ‖A‖*(1-ε) ≤ ‖A*X‖ := by
  have he : A = (A*X - A*(X-U))*Uᴴ := by
    rw [mul_sub,sub_sub_cancel,mul_assoc,hu,mul_one]
  have h : ‖A‖ ≤ ‖A*X‖ + ‖A‖*ε := by
    calc ‖A‖ = ‖(A*X - A*(X-U))*Uᴴ‖ := congrArg norm he
      _ ≤ ‖A*X - A*(X-U)‖*1 := (norm_mul_le _ _).trans (by gcongr)
      _ ≤ ‖A*X‖ + ‖A‖*ε := by
          rw [mul_one]
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans ?_))
          gcongr
  linarith

theorem lower (hδ : 0 ≤ δ) (w : ℂ) (A : Block (Mat α)) :
    ‖flatten A‖*(2-Real.exp (δ*‖w‖)) ≤ ‖flatten (A*G.at' w)‖ := by
  have hu : ‖(flatten (G.at' 0))ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    simpa using G.at_norm hδ 0
  have h := factor_bound (A:=flatten A) G.unit_right hu (G.at_near hδ w)
  rw [map_mul]
  linarith

theorem scale_norm (w : ℂ) : ‖G.scale w‖ ≤ Real.exp (K*δ*(1+‖w‖)) := by
  have h := norm_add_le (G.scale w-1) 1
  rw [sub_add_cancel,norm_one] at h
  linarith [G.scale_near w]

private theorem exp_step {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1/4) :
    0 < 2-Real.exp x ∧ 1 ≤ (2-Real.exp x)*Real.exp x^2 := by
  have h₁ : 1 ≤ Real.exp x := Real.one_le_exp hx₀
  have h₂ : Real.exp x ≤ 4/3 := by
    refine (Real.exp_bound_div_one_sub_of_interval hx₀ (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨by linarith,by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]⟩

/-- One crossing changes the commutator by a factor close to one. -/
theorem drift_step (hδ : 0 ≤ δ) (F : Mat α) (w : ℂ) (hw : δ*‖w‖ ≤ 1/4) :
    drift F (G.at' (w-Complex.I)) ≤ Real.exp ((K+4)*(δ*(1+‖w‖)))*drift F (G.at' w) := by
  obtain ⟨hy₀,hy₁⟩ := exp_step (by positivity : 0 ≤ δ*‖w‖) hw
  have hs : sharp (G.at' (w-Complex.I)) * G.at' w = G.scale w • 1 := G.crossing w
  have hl := G.lower hδ w (sharp (G.at' (w-Complex.I)))
  have hd := drift_nonneg F (G.at' w)
  by_cases hc : G.scale w = 0
  · rw [hs,hc,zero_smul,map_zero,norm_zero] at hl
    have hz : flatten (sharp (G.at' (w-Complex.I))) = 0 :=
      norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hl hy₀)
    rw [← drift_sharp,drift,Ring.lie_def,map_sub,map_mul,map_mul,hz,zero_mul,mul_zero,sub_zero]
    simp only [normalizedHS,hn,map_zero,norm_zero,zero_div]
    positivity
  let Y := (G.scale w)⁻¹ • sharp (G.at' (w-Complex.I))
  have hy : Y*G.at' w = 1 := by
    rw [smul_mul_assoc,hs,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hY : sharp (G.at' (w-Complex.I)) = G.scale w • Y := by
    rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hb : ‖flatten Y‖ ≤ Real.exp (δ*‖w‖)^2 := by
    have h := G.lower hδ w Y
    rw [hy,map_one,norm_one] at h
    exact le_of_mul_le_mul_right (h.trans (hy₁.trans_eq (mul_comm _ _))) hy₀
  have hd' : drift F Y ≤ (Real.exp (δ*‖w‖)^2)^2*drift F (G.at' w) :=
    (drift_inverse F (inverse_right hy) hy).trans (by gcongr)
  have he : (Real.exp (δ*‖w‖)^2)^2 = Real.exp (4*(δ*‖w‖)) := by
    rw [← pow_mul,← Real.exp_nat_mul]
    norm_num
  rw [← drift_sharp,hY,drift_smul]
  calc _ ≤ Real.exp (K*δ*(1+‖w‖))*(Real.exp (4*(δ*‖w‖))*drift F (G.at' w)) := by
        rw [← he]
        exact mul_le_mul (G.scale_norm w) hd' (drift_nonneg _ _) (Real.exp_nonneg _)
    _ ≤ _ := by
        rw [← mul_assoc,← Real.exp_add]
        gcongr
        nlinarith

end Rotor
end Kpz.Yangian.Corrected
