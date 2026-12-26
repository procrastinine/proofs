import Kpz.Ballistic.Geometric
import Kpz.Ballistic.Charge
import Kpz.ThermalOrder.FieldVariation

/-!
# Two derivatives with respect to a conserved charge

In finite volume the first derivative is the ordinary connected
correlation with the total charge. Bounding each term after another
differentiation costs at most two powers of the charge norm.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic


namespace Tilt
open Kpz.ThermalHierarchy
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H Q : Matrix ι ι ℂ}

def mean (H Q A : Matrix ι ι ℂ) (t : ℝ) := gibbs (tilt H 1 Q (-t)) 1 A

def first (H Q A : Matrix ι ι ℂ) (t : ℝ) := connected (tilt H 1 Q (-t)) 1 Q A

def second (H Q A : Matrix ι ι ℂ) (t : ℝ) :=
  first H Q (Q*A) t - (first H Q Q t * mean H Q A t + mean H Q Q t * first H Q A t)

lemma derivative (hh : Hᴴ = H) (hq : Qᴴ = Q) (hc : Commute H Q) (A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (mean H Q A) (first H Q A t) t := by
  have h := (tilt_mean_deriv 1 hh hq hc A (-t)).scomp t (hasDerivAt_id' t).neg
  simp only [Function.comp_def,neg_smul,one_smul,neg_neg] at h
  exact h

lemma derivative_first (hh : Hᴴ = H) (hq : Qᴴ = Q) (hc : Commute H Q)
    (A : Matrix ι ι ℂ) (t : ℝ) : HasDerivAt (first H Q A) (second H Q A t) t :=
  (derivative hh hq hc (Q*A) t).sub
    ((derivative hh hq hc Q t).mul (derivative hh hq hc A t))

lemma mean_le (hh : Hᴴ = H) (hq : Qᴴ = Q) (A : Matrix ι ι ℂ) (t : ℝ) :
    ‖mean H Q A t‖ ≤ ‖A‖ := norm_gibbs_le _ _ _ (tilt_herm hh hq 1 (-t))

lemma first_le (hh : Hᴴ = H) (hq : Qᴴ = Q) (A : Matrix ι ι ℂ) (t : ℝ) :
    ‖first H Q A t‖ ≤ 2*‖Q‖*‖A‖ := by
  have he := tilt_herm hh hq 1 (-t)
  rw [first,← gibbs_centered_mul]
  exact (norm_gibbs_le _ _ _ he).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (centered_le 1 he _) (norm_nonneg _)))

lemma second_le (hh : Hᴴ = H) (hq : Qᴴ = Q) (A : Matrix ι ι ℂ) (t : ℝ) :
    ‖second H Q A t‖ ≤ 6*‖Q‖^2*‖A‖ := by
  have h₁ := first_le hh hq Q t
  have h₂ := first_le hh hq A t
  have h₃ := mean_le hh hq A t
  have h₄ := mean_le hh hq Q t
  rw [second]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (first_le hh hq _ t) (norm_add_le _ _)).trans ?_
  rw [norm_mul (first H Q Q t),norm_mul (mean H Q Q t)]
  refine le_trans (b:=2*‖Q‖*(‖Q‖*‖A‖) + (2*‖Q‖*‖Q‖*‖A‖ + ‖Q‖*(2*‖Q‖*‖A‖))) ?_ (by ring_nf; exact le_rfl)
  gcongr
  exact norm_mul_le _ _
end Tilt

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
omit [Nonempty α] in
lemma total_norm (Q : Matrix α α ℂ) (q : One d) (n : ℕ) :
    ‖fullCharge Q q (n+1)‖ ≤ (‖Q‖+‖q‖)*(n+1:ℕ) := by
  rw [fullCharge,chargeOn,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_siteHom _ _).trans (norm_loc_sum _ _)))
  exact (norm_register Q).trans (le_mul_of_one_le_right (norm_nonneg _) (by norm_cast; omega))

end Kpz.Ballistic
