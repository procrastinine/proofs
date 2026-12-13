module

public import Kpz.Profile.WaveSchurData
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform continuity of the three bands
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

def slopeU (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  -radius a i * a (i+1) * (a i - a (i+2))

lemma diag_cont {D : ℝ → Op Seq} {a a' : ℝ → ℕ → ℝ}
    (hD : ∀ y, 0 ≤ y → acts (D y) (a y))
    (hd : ∀ y, 0 ≤ y → ∀ i, HasDerivWithinAt (fun t => a t i) (a' y i) (Ici 0) y)
    (hb : ∀ y, 0 ≤ y → ∀ i, |a' y i| ≤ 2) :
    ContinuousOn D (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε/2,by positivity,?_⟩
  intro y hy hxy
  rw [dist_eq_norm] at hxy ⊢
  have hs : acts (D y-D x) (fun i => a y i-a x i) := by
    intro i
    rw [_root_.sub_apply,hD y hy i,hD x hx i,sub_smul]
  refine lt_of_le_of_lt (hs.bound (show 0 ≤ 2*‖y-x‖ by positivity) ?_) (by linarith)
  intro i
  rw [← Real.norm_eq_abs]
  exact (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun r => a' r i) (fun t ht => hd t ht i)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht i) hx hy

include h

lemma slope_bound (hx : 0 ≤ x) (i : ℕ) : |velocity (b x) i| ≤ 2 := by
  rw [velocity,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.factor hx _).2).trans (h.adjacent hx i)

lemma u_deriv (hx : 0 ≤ x) (i : ℕ) :
    HasDerivWithinAt (fun t => radius (b t) i) (slopeU (b x) i) (Ici 0) x := by
  have hp := h.radius_pos hx i
  have hq := (Real.exp_pos _).trans_le (h.gap hx i)
  refine ((((h.deriv x hx i).pow 2).const_sub 1).sqrt hq.ne').congr_deriv ?_
  simp only [velocity,Nat.cast_ofNat,Nat.reduceSub,pow_one,slopeU]
  change _ / (2 * radius (b x) i) = _
  rw [div_eq_iff (by positivity)]
  linear_combination 2*b x (i+1)*(b x i-b x (i+2)) * rad_sq h hx i

lemma r_cont : ContinuousOn (rOp b) (Ici 0) := by
  refine diag_cont (fun _ ht => r_diag h ht) (fun _ ht i => u_deriv h ht i) ?_
  intro t ht i
  rw [slopeU,abs_mul,abs_mul,abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (rad_le h ht i)).trans (h.bounded t ht _))).trans (h.adjacent ht i)

lemma b_cont : ContinuousOn (bOp b) (Ici 0) :=
  diag_cont (a:=fun t i => b t (i+1)) (a':=fun t => velocity (b t))
    (fun _ ht => b_diag h ht) h.deriv (fun _ ht => slope_bound h ht)

def cSpeed (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => velocity a n

lemma c_deriv (hx : 0 ≤ x) (i : ℕ) :
    HasDerivWithinAt (fun t => b t i) (cSpeed (b x) i) (Ici 0) x := by
  cases i with
  | zero => exact (hasDerivWithinAt_const x (Ici 0) (1:ℝ)).congr h.boundary (h.boundary x hx)
  | succ i => exact h.deriv _ hx i

lemma c_cont : ContinuousOn (cOp b) (Ici 0) := by
  refine diag_cont (fun _ ht => c_diag h ht) (a':=fun t => cSpeed (b t))
    (fun _ ht i => c_deriv h ht i) ?_
  rintro y hy (_|i)
  · norm_num [cSpeed]
  · exact slope_bound h hy i

lemma u_cont : ContinuousOn (uOp b) (Ici 0) :=
  continuousOn_const.mul (r_cont h)

end Kpz.Profile.Schur.HalfLine
