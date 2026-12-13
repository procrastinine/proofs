import Kpz.Profile.ScatterMiddleTrace
import Kpz.Profile.ScatterGapForms

/-!
# Hilbert–Schmidt products on overlapping registers

The normalized norm of a product factors when one factor has a
scalar marginal on the shared register. The outer factor can be
centered in a commutator without changing the commutator itself.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma hs_adjoint (A : Mat ι) : normalizedHS Aᴴ = normalizedHS A := by
  rw [normalizedHS,normalizedHS,hn_adjoint]

lemma hs_sub (A B : Mat ι) : normalizedHS (A-B) ≤ normalizedHS A + normalizedHS B := by
  rw [normalizedHS,normalizedHS,normalizedHS,← add_div]
  exact div_le_div_of_nonneg_right (Gap.sub_hn A B) (Real.sqrt_nonneg _)

lemma hs_mul_left (A B : Mat ι) : normalizedHS (A*B) ≤ ‖A‖ * normalizedHS B := by
  rw [normalizedHS,normalizedHS,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Gap.left_hn A B) (Real.sqrt_nonneg _)

lemma hs_mul_right (A B : Mat ι) : normalizedHS (A*B) ≤ normalizedHS A * ‖B‖ := by
  rw [normalizedHS,normalizedHS,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Gap.right_hn A B) (Real.sqrt_nonneg _)

lemma hs_smul (c : ℂ) (A : Mat ι) : normalizedHS (c • A) = ‖c‖ * normalizedHS A := by
  rw [normalizedHS,normalizedHS,hn_smul,mul_div_assoc]

lemma hs_independent {M N : Mat ι} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : tauA (Mᴴ*M*(N*Nᴴ)) = ((a^2:ℝ):ℂ) * ((b^2:ℝ):ℂ)) :
    normalizedHS (M*N) = a*b := by
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (mul_nonneg ha hb)).mp
  rw [normalizedHS_sq,conjTranspose_mul,Matrix.mul_assoc,tau_cyclic,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ N Nᴴ,h,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_pow]

namespace RectangleModule.Simultaneous

variable {d a s : ℕ} [NeZero d] {R : RectangleModule ι d a s}
  {M : Mat (ι × ι)}

lemma adjoint (h : R.Simultaneous M) : R.Simultaneous Mᴴ := by
  intro q
  have he := congrArg Matrix.conjTranspose (h qᴴ).symm.eq
  simp only [conjTranspose_mul,pairCharge,conjTranspose_add,conjTranspose_auxHom,
    conjTranspose_siteHom,R.action_adjoint,conjTranspose_conjTranspose] at he
  exact he

lemma hs_front (h : R.Simultaneous M) (D : Mat (ι × ι)) :
    normalizedHS (middle ι D * front ι M) = normalizedHS D * normalizedHS M := by
  apply hs_independent (normalizedHS_nonneg _) (normalizedHS_nonneg _)
  rw [middle_adj,conjTranspose_auxHom,← map_mul,← map_mul,
    (h.mul h.adjoint).middle_front, tau_cyclic M Mᴴ,tau_square,tau_square]

lemma hs_back (h : R.Simultaneous M) (D : Mat (ι × ι)) :
    normalizedHS (middle ι D * back ι M) = normalizedHS D * normalizedHS M := by
  apply hs_independent (normalizedHS_nonneg _) (normalizedHS_nonneg _)
  rw [middle_adj,conjTranspose_siteHom,← map_mul,← map_mul,
    (h.mul h.adjoint).middle_back, tau_cyclic M Mᴴ,tau_square,tau_square]

lemma front_hs (h : R.Simultaneous M) (D : Mat (ι × ι)) :
    normalizedHS (front ι M * middle ι D) = normalizedHS D * normalizedHS M := by
  rw [← hs_adjoint,conjTranspose_mul,middle_adj,conjTranspose_auxHom,
    h.adjoint.hs_front,hs_adjoint,hs_adjoint]

lemma back_hs (h : R.Simultaneous M) (D : Mat (ι × ι)) :
    normalizedHS (back ι M * middle ι D) = normalizedHS D * normalizedHS M := by
  rw [← hs_adjoint,conjTranspose_mul,middle_adj,conjTranspose_siteHom,
    h.adjoint.hs_back,hs_adjoint,hs_adjoint]

end RectangleModule.Simultaneous

end Kpz.Profile.Scatter
