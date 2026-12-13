module

public import Kpz.Profile.WaveSchurDifferential
public import Kpz.Profile.WavePainleveSolution
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Every limit gives a strictly positive solution of Painlevé II
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Zoom

variable {ι : Type*} {A : Zoom ι} {x y : ℝ}
  {n m : ι → ℕ} {f g : ι → ℕ → ℝ} {F G : ℝ → ℝ}


variable (A)

lemma slope_nonpos (x : ℝ) : A.D x ≤ 0 := by
  rw [← (A.first x).deriv]
  exact A.decreasing.deriv_nonpos

/-- Propagate positivity from the left by a scalar integrating factor.
This uses neither uniqueness for Painlevé II nor asymptotics at infinity. -/
lemma propagate {a b : ℝ} (hab : a ≤ b) (ha : 0 < A.Q a) : 0 < A.Q b := by
  let K := max 1 (b + 2*A.Q a^2)
  let w := fun u => exp (K*u) * (A.Q u - A.D u)
  let d := fun u => exp (K*u) * ((K-u-2*A.Q u^2)*A.Q u + (1-K)*A.D u)
  have hd (u : ℝ) : HasDerivAt w (d u) u := by
    refine ((((hasDerivAt_id' u).const_mul K).exp).mul
      ((A.first u).sub (A.second u))).congr_deriv ?_
    simp only [d,Pi.sub_apply]
    ring
  have hm : MonotoneOn w (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt) ?_
    intro u hu
    obtain ⟨hu',hu''⟩ := interior_subset hu
    have hk : 1 ≤ K := le_max_left _ _
    have hj : b+2*A.Q a^2 ≤ K := le_max_right _ _
    have hl := pow_le_pow_left₀ (A.nonneg u) (A.decreasing hu') 2
    exact mul_nonneg (exp_pos _).le (add_nonneg
      (mul_nonneg (by linarith only [hj,hu'',hl]) (A.nonneg u))
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hk) (A.slope_nonpos u)))
  have hp : 0 < w a := mul_pos (exp_pos _) (by linarith only [ha,A.slope_nonpos a])
  have h' := hp.trans_le (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  by_contra! h
  have hq := h.antisymm (A.nonneg b)
  have hmin : IsLocalMin A.Q b := .of_forall fun u => h.trans (A.nonneg u)
  have hv := hmin.hasDerivAt_eq_zero (A.first b)
  simp [w,hq,hv] at h'

theorem positive (x : ℝ) : 0 < A.Q x := by
  have hn : 1 ≤ A.Q (-9) := A.left (by norm_num)
  rcases le_total x (-9) with hx|hx
  · exact zero_lt_one.trans_le (hn.trans (A.decreasing hx))
  exact A.propagate hx (zero_lt_one.trans_le hn)

theorem solution : Painleve.HastingsMcLeod A.Q A.D :=
  ⟨A.positive,A.decreasing,A.first,A.second⟩

end Zoom

end Kpz.Profile.Schur

