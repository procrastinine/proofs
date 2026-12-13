module

public import Kpz.Profile.WaveSchurPhase
public import Kpz.Profile.WaveSchurRight

/-!
# Uniform tails of the cumulative distribution on the scaled grid
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


variable {t : ℝ} {i : ℕ}

lemma move (t : ℝ) (i : ℕ) :
    A.cdf t (i+1) = A.cdf t i + law A.L t (i+1) :=
  P_succ Picard.flow A.length_pos.le _ _ _

lemma mass_next (t : ℝ) (i : ℕ) :
    law A.L t (i+1) = coeff A.L (i+1) * (A.X (i+1) t ^ 2 + ((exp t)⁻¹ * A.Y i t)^2) := by
  rw [law,mass,X,Y,Axis.Y,inv_mul_cancel_left₀ (exp_pos t).ne']

lemma cdf_nonneg (t : ℝ) (i : ℕ) : 0 ≤ A.cdf t i :=
  mul_nonneg (A.coords_nonneg i t).1 (A.coords_nonneg i t).2

lemma cdf_grows (t : ℝ) (i : ℕ) :
    (1+2*coeff A.L (i+1))*A.cdf t i ≤ A.cdf t (i+1) := by
  rw [move,mass_next,cdf_eq]
  set w := (exp t)⁻¹ * A.Y i t
  have hp : 0 ≤ w := mul_nonneg (by positivity) (A.coords_nonneg _ _).2
  have he := mul_le_mul_of_nonneg_right (A.grows t i) hp
  rw [show exp t * A.X i t * w = A.X i t * A.Y i t by
    unfold w; field_simp] at he
  have hh : 2*(A.X i t*A.Y i t) ≤ A.X (i+1) t^2 + w^2 := by
    linarith only [he,sq_nonneg (A.X (i+1) t - w)]
  linarith only [mul_le_mul_of_nonneg_left hh (A.bounds (i+1)).1]

lemma exp_h : exp A.h ≤ 1+2*A.h := by
  have h₁ : 0 ≤ 1+2*A.h := by linarith only [A.pos]
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-A.h)) h₁
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h₂
  have hu : 1 ≤ (1+2*A.h)*(-A.h+1) := by nlinarith only [A.small,A.pos]
  exact (le_mul_of_one_le_left (exp_pos _).le hu).trans h₂

theorem left_tail (t : ℝ) (i : ℕ) : A.cdf t i ≤ exp 9 * exp (A.s i) := by
  obtain ⟨m,hm,hk⟩ := ((A.goes_right.eventually (eventually_ge_atTop (-9))).and
    (eventually_ge_atTop i)).exists
  have hz (j : ℕ) (hj : -9 ≤ A.s j) : A.cdf t j ≤ exp 9 * exp (A.s j) := by
    rw [← exp_add]
    exact (A.cdf_le t j).trans (one_le_exp_iff.mpr (by linarith only [hj]))
  induction hk using Nat.decreasingInduction with
  | self => exact hz m hm
  | of_succ j _ ih =>
    by_cases hj : -9 ≤ A.s j
    · exact hz _ hj
    have hb := A.lower (i:=j+1) (by rw [step]; linarith only [hj,A.small])
    have hb' : A.h ≤ coeff A.L (j+1) := by
      simpa only [mul_one,coefficient] using mul_le_mul_of_nonneg_left hb A.pos.le
    have hp := A.cdf_grows t j
    have h₁ : exp A.h ≤ 1+2*coeff A.L (j+1) := by linarith only [A.exp_h,hb']
    rw [step,exp_add,← mul_assoc] at ih
    apply le_of_mul_le_mul_right _ (exp_pos A.h)
    rw [mul_comm (A.cdf t j)]
    exact (mul_le_mul_of_nonneg_right h₁ (A.cdf_nonneg _ _)).trans (hp.trans ih)

def tailCost (K : ℝ) := 2 * rightCost (K+1)

lemma cost_positive (K : ℝ) : 0 < tailCost K := by unfold tailCost rightCost; positivity

lemma mass_bound {K : ℝ} (ht : A.TiltBound t K) (hi : 0 ≤ A.s i) :
    law A.L t (i+1) ≤ A.h * (tailCost K * exp (-A.s i)) := by
  have hs : 0 ≤ A.s (i+1) := hi.trans (A.increases.monotone (Nat.le_succ i))
  have hu := A.coordinate_bound ht hs le_rfl
  have hv : (exp t)⁻¹ * A.Y i t ≤ exp (K*A.s (i+1)/2) := by
    have hv := mul_le_of_le_one_left (A.coords_nonneg i t).2 (inverse_le ht.nonneg)
    exact hv.trans ((A.order ht.nonneg i).trans (A.coordinate_bound ht hs
      (A.increases.monotone (Nat.le_succ i))))
  have hx := pow_le_pow_left₀ (A.coords_nonneg (i+1) t).1 hu 2
  have hy := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (exp_pos _).le)
    (A.coords_nonneg i t).2) hv 2
  have he : exp (K*A.s (i+1)/2)^2 = exp (K*A.s (i+1)) := by rw [sq,← exp_add,add_halves]
  rw [he] at hx hy
  rw [mass_next,← A.coefficient (i+1),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ A.pos.le
  apply le_of_mul_le_mul_right _ (exp_pos (A.s i))
  rw [mul_assoc (tailCost K),← exp_add,neg_add_cancel,exp_zero,mul_one]
  have hb := mul_le_mul_of_nonneg_left (add_le_add hx hy) (A.positive (i+1)).le
  have hm : exp (K*A.s (i+1)) * exp (A.s i) ≤ exp ((K+1)*A.s (i+1)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [A.increases (Nat.lt_succ_self i)]
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  have hk : 0 < K+1 := by linarith only [(A.tilt_nonneg ht.nonneg).trans ht.upper]
  have hq := (mul_le_mul_of_nonneg_left hm (A.positive (i+1)).le).trans (A.right_bound hk ht.fine hs)
  unfold tailCost
  linarith only [hq]

end Mesh

end Kpz.Profile.Schur
