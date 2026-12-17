import Kpz.ThermalCurrent.SpinCasimir
import Kpz.ThermalState.Order
import Kpz.Yangian.OpenTest
import Kpz.Yangian.ThreeSites
import Kpz.Yangian.Support
import Kpz.ThermalVertex.Equation

/-!
# Normalized trace estimates for the two spin channels
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


open scoped MatrixOrder ComplexOrder

section
variable {U : Mat α}

theorem ms_left (hu : Uᴴ * U = 1) (X : Mat α) : ms (U * X) = ms X := by
  rw [ms,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  rfl

theorem ms_right (hu : Uᴴ * U = 1) (X : Mat α) : ms (X * U) = ms X := by
  rw [ms,conjTranspose_mul,← Matrix.mul_assoc,ntr_mul_comm _ U,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]
  rfl

theorem ms_star (X : Mat α) : ms Xᴴ = ms X := by
  rw [ms,conjTranspose_conjTranspose,ntr_mul_comm]
  rfl

theorem ms_mul_left {X : Mat α} {c : ℝ} (hc : ‖X‖ ≤ c) (Y : Mat α) :
    ms (X * Y) ≤ c^2 * ms Y := by
  have he := star_left_conjugate_le_conjugate (upper_sq hc) Y
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at he
  have h : (trace ((X*Y)ᴴ * (X*Y))).re ≤ (trace (c^2 • (Yᴴ * Y))).re :=
    (ThermalState.trace_mono he).1
  rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at h
  rw [ms,ms,re_ntr_eq,re_ntr_eq,mul_left_comm (c^2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem ms_mul_right {X : Mat α} {c : ℝ} (hc : ‖X‖ ≤ c) (Y : Mat α) :
    ms (Y * X) ≤ c^2 * ms Y := by
  rw [← ms_star,conjTranspose_mul,← ms_star Y]
  refine ms_mul_left ?_ _
  rwa [← star_eq_conjTranspose,norm_star]

theorem ms_ad {X : Mat α} {c : ℝ} (hc : ‖X‖ ≤ c) (Y : Mat α) :
    ms (adM Y X) ≤ 4 * c^2 * ms Y := by
  rw [ad_apply]
  refine (ms_sub_le ..).trans ?_
  linarith only [ms_mul_left hc Y,ms_mul_right hc Y]

theorem ms_bound [Nonempty α] (X : Mat α) : ms X ≤ ‖X‖^2 := by
  have h := ms_mul_left (le_refl ‖X‖) (1 : Mat α)
  simpa only [Matrix.mul_one,ms,conjTranspose_one,ntr_one,Complex.one_re,mul_one] using h

end

theorem ms_aux [NeZero d] (A : Rep G α) (V : Rep G (Fin d)) (b : Fin N) :
    ms (adM (siteR V b) (pairX A V)) = G.Cadj * A.cT * V.cT := by
  have he : adM (siteR V b) (pairX A V) = ∑ a, A.T a ⊗ₖ adM (V.T b) (V.T a) :=
    auxSum_ad A (V.T b) V.T
  rw [he,ms_sum]
  · have hh (a : Fin N) : ms (A.T a ⊗ₖ adM (V.T b) (V.T a)) =
        A.cT * ms (adM (V.T a) (V.T b)) := by
      rw [ms,conjTranspose_kronecker, ← mul_kronecker_mul,ntr_kronecker,A.herm,
        A.trace_orth,ite_eq_left rfl,Complex.re_ofReal_mul,
        ad_skew,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
      rfl
    simp_rw [hh]
    rw [← Finset.mul_sum,SpinCasimir.bracket]
    ring
  · intro i _ j _ h
    rw [conjTranspose_kronecker,← mul_kronecker_mul,ntr_kronecker,A.herm,A.trace_orth,
      ite_eq_right h,zero_mul]

end Kpz.ThermalVertex
