module

public import Kpz.Profile.WaveSchurWeights

/-!
# The diagonal and first moment of the real kernel

The spectral derivative of the cumulative mass is a sum of terms
with a Schur coefficient. On each compact interval they tend uniformly
to zero. Thus the total mass is independent of the spectral parameter.
The antisymmetric derivative gives an equally explicit mean.
-/

@[expose] public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Kpz.Profile.Schur.Axis

def perimeter (L t : ℝ) := L * ((exp t)^2 + (exp t)⁻¹^2)

/-- Error in the product of one differentiated coordinate and one
undifferentiated coordinate, after subtracting the diagonal part. -/
def correction (a : ℕ → ℝ) (L : ℝ) (F G : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  a n * (2*L * (a (n+1)*F n t + w t^2 * G n t) * G n t) +
    a (n+1) * ((-2*L) * (G n t)^2)

def leftError (a : ℕ → ℝ) (L c : ℝ) :=
  correction a L (X a L c) (Y a L c) (fun t => (exp t)⁻¹)

def rightError (a : ℕ → ℝ) (L c : ℝ) :=
  correction a L (Y a L c) (X a L c) exp

variable {b : ℝ → ℕ → ℝ} {L R : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L) (c t : ℝ)
include h hL

lemma majorant_error {s : Set ℝ} {F G : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hf : Growth s F) (hg : Growth s G) (hw : Growth s (fun _ => w)) :
    Majorant s (correction (b L) L F G w) :=
  ((((Growth.const s (2*L)).mul (((growth_b h hL s).next.mul hf).add
      ((hw.pow 2).mul hg))).mul hg).weighted h hL).add
      (((Growth.const s (-2*L)).mul (hg.pow 2)).shifted h hL)

lemma errors (hr : 0 < R) :
    Majorant (Ioo (-R) R) (leftError (b L) L c) ∧
    Majorant (Ioo (-R) R) (rightError (b L) L c) := by
  have hx := (growth_coordinates h hL hr c).1
  have hy := growth_Y h hL hr c
  exact ⟨majorant_error h hL hx hy (growth_exp R).2,majorant_error h hL hy hx (growth_exp R).1⟩

theorem corrections (n : ℕ) :
    deriv (fun u => P (b L) L c u n) t =
        leftError (b L) L c n t - rightError (b L) L c n t ∧
    moment (b L) L c t 1 n =
      perimeter L t * P (b L) L c t n -
        (leftError (b L) L c n t + rightError (b L) L c n t)/2 := by
  have he : moment (b L) L c t 1 n = n * P (b L) L c t n - G (b L) L c t n := by
    linarith only [mean h hL c t n]
  rw [(deriv_P _ _ _ _ n).deriv,he,G,(spectral h hL c t n).1,(spectral h hL c t n).2]
  unfold perimeter leftError rightError correction row P
  constructor <;> ring

lemma derivative_majorant (hr : 0 < R) :
    Majorant (Ioo (-R) R) (fun n t => deriv (fun u => P (b L) L c u n) t) := by
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := errors h hL c hr
  refine ⟨_,hu.add hv,fun n t ht => ?_⟩
  dsimp only
  rw [(corrections h hL c t n).1]
  exact (norm_sub_le _ _).trans (add_le_add (hu' n t ht) (hv' n t ht))

theorem derivative_vanishes :
    Tendsto (fun n => deriv (fun u => P (b L) L c u n) t) atTop (𝓝 0) :=
  (derivative_majorant h hL c (show 0 < |t|+1 by positivity)).limit (inside t)

theorem constant_diagonal : K (b L) L c t t = K (b L) L c 0 0 := by
  let R := |t| + 1
  have hr : 0 < R := by unfold R; positivity
  have h₀ : (0:ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hr,hr⟩
  obtain ⟨u,hu,hu'⟩ := derivative_majorant h hL c hr
  have he (n : ℕ) : ‖P (b L) L c t n - P (b L) L c 0 n‖ ≤ u n * ‖t - (0:ℝ)‖ :=
    (convex_Ioo (-R) R).norm_image_sub_le_of_norm_deriv_le
      (f:=fun v => P (b L) L c v n)
      (fun x _ => (deriv_P _ _ _ x n).differentiableAt) (hu' n) h₀ (inside t)
  have hp := (cumulative_limit h hL c t).sub (cumulative_limit h hL c 0)
  have hb := le_of_tendsto_of_tendsto hp.norm (hu.tendsto_atTop_zero.mul_const ‖t - (0:ℝ)‖)
    (.of_forall he)
  rw [zero_mul] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

theorem mean_identity :
    (∑' n : ℕ, (n:ℝ) * mass (b L) L c t n) = perimeter L t * K (b L) L c t t := by
  have hp := (cumulative_limit h hL c t).const_mul (perimeter L t)
  obtain ⟨hl,hr⟩ := errors h hL c (show 0 < |t|+1 by positivity)
  have he := hp.sub (((hl.limit (inside t)).add (hr.limit (inside t))).div_const 2)
  have hm := moment_limit h hL c t 1
  have hd := tendsto_nhds_unique hm (he.congr (fun n => (corrections h hL c t n).2.symm))
  simpa using hd

end Kpz.Profile.Schur.Axis
