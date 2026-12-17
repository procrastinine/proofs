import Kpz.ModeExclusion.PulseScale

/-!
# Norm of a pulse residual at one cut

The comparison has three errors. The exchange derivative is quadratic in
the width ratio after removing the leading term. Its coefficient differs
from the zero-rapidity coefficient by a bounded factor that vanishes at
small rapidities. Finally, the delay costs a square root of its length.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

open Kpz.Profile.Optical
variable {E : Mat (ι × κ)}
  (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
  (ht : tauA D = 0)
  (hS : IsDefiningSU S) (ha : a < d) (ha₁ : 1 ≤ a) (hb : b < d) (hb₁ : 1 ≤ b)
  (hs : 1 ≤ s) (hu : 1 ≤ t) (hw : 2*halfWidth b t ≤ halfWidth a s)

def residual (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (D : Mat (ι × κ))
    (ha : a < d) (ha₁ : 1 ≤ a) (hb : b < d) (hb₁ : 1 ≤ b) (v : ℝ) (j : ℕ) : Hs d :=
  (2:ℂ)⁻¹ • (pairedRow hS R W ha.le ha₁ hb.le hb₁ v).bn D 0 -
    ((halfWidth a s ^ 2 : ℝ) : ℂ)⁻¹ • planes S R W
      (R.realGate S hS ha.le ha₁ 0) (W.realGate S hS hb.le hb₁ v) j

def smallRate (r b v : ℝ) (j : ℕ) :=
  10 * b/r + v^2/(r^2 + v^2) + Real.sqrt (2*j/r^2)

lemma smallRate_nonneg {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (v : ℝ) (j : ℕ) :
    0 ≤ smallRate r b v j := by unfold smallRate; positivity

private lemma decomposition {r b c : ℝ} (hr : 0 < r) (hb : 0 < b)
    (x y z : Hs d) (j : ℕ)
    (he : ‖x - ((r^2 + v^2:ℝ):ℂ)⁻¹ • y‖ ≤ c * (10*b^2/r^2))
    (hy : ‖y‖ ≤ c * (r*b)) (hz : ‖z-y‖ ≤ Real.sqrt (2*j/r^2) * (c*(r*b))) :
    ‖x - ((r^2:ℝ):ℂ)⁻¹ • z‖ ≤ c * (b/r) * smallRate r b v j := by
  let p : ℂ := ((r^2 + v^2:ℝ):ℂ)⁻¹
  let q : ℂ := ((r^2:ℝ):ℂ)⁻¹
  have hv : 0 < r^2 + v^2 := by positivity
  have hp : ‖p-q‖ = v^2 / (r^2 * (r^2 + v^2)) := by
    rw [norm_sub_rev]
    dsimp [p,q]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,
      show (r^2)⁻¹ - (r^2 + v^2)⁻¹ = v^2 / (r^2*(r^2+v^2)) by field_simp; ring,
      abs_of_nonneg (by positivity)]
  have hq : ‖q‖ = (r^2)⁻¹ := by
    unfold q
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ‖x-q • z‖ ≤ _
  rw [show x-q • z = (x-p • y)+(p-q) • y + q • (y-z) by rw [sub_smul,smul_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,hp,hq,norm_sub_rev y z]
  refine (add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hy (by positivity)))
    (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq ?_
  unfold smallRate
  field_simp

include h ht hS ha ha₁ hb hb₁ hu hw in
lemma Tangent.coincident :
    let G := R.realGate S hS ha.le ha₁ 0
    let H := W.realGate S hS hb.le hb₁ v
    ‖(2:ℂ)⁻¹ • (directed G H).bn D 0 - ((halfWidth a s ^ 2 + v^2:ℝ):ℂ)⁻¹ •
        planes S R W G H 0‖ ≤ pulseScale S * (10*halfWidth b t^2/halfWidth a s^2) := by
  intro G H
  let M := ((halfWidth a s ^ 2 + v^2:ℝ):ℂ)⁻¹ • mixed S R W
  have hz := unscale S (h.mixed_bound ht hS ha.le ha₁ hb.le hb₁ hw) (by positivity)
  have he : ‖(directed G H).bn D 0 - (directed G H).bn M 0‖ ≤ normalizedHS (D-M) := by
    rw [sub_eq_add_neg,← neg_one_smul ℂ ((directed G H).bn M 0),← bn_smul,← bn_add,
      neg_one_smul,← sub_eq_add_neg]
    exact norm_bn_le _ _
  rw [planes_zero S R W G H (regular_rectangle S W hS hb.le hb₁ hu v),
    smul_comm _ (2:ℂ)⁻¹,←smul_sub,← bn_smul,norm_smul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (he.trans hz) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq ?_
  ring

include h ht hS ha ha₁ hb hb₁ hs hu hw in
theorem Tangent.residual_size (j : ℕ) :
    ‖residual hS R W D ha ha₁ hb hb₁ v j‖ ≤ pulseScale S * (halfWidth b t/halfWidth a s) *
      smallRate (halfWidth a s) (halfWidth b t) v j := by
  have hl : 1 ≤ halfWidth a s ^ 2 := by simpa [rowDenom] using rowDenom_ge ha₁ hs 0
  let G := R.realGate S hS ha.le ha₁ 0
  let H := W.realGate S hS hb.le hb₁ v
  have hr := regular_rectangle S W hS hb.le hb₁ hu v
  unfold residual pairedRow
  refine decomposition (v := v) (c := pulseScale S)
    (front_radius (κ := κ) R ha.le ha₁).pos (back_radius (ι := ι) W hb.le hb₁).pos
    ((2:ℂ)⁻¹ • (directed G H).bn D 0) (planes S R W G H 0) (planes S R W G H j) j
    (h.coincident ht hS ha ha₁ hb hb₁ hu hw) ?_ ?_
  · exact (planes_bound S R W G H hr 0).trans (amplitude_le S R W ha hb)
  · have hc := rectangle_eigen S R hS ha ha₁ 0
    simp only [zero_pow (show 2 ≠ 0 by decide), add_zero] at hc
    exact (planes_change S R W G H hl hr hc j).trans
      (mul_le_mul_of_nonneg_left (amplitude_le S R W ha hb) (Real.sqrt_nonneg _))

end Kpz.ModeExclusion.Quantum
