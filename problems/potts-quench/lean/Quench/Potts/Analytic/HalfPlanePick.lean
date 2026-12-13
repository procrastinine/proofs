module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Tactic.LinearCombination

/-!
# The two-point bound for a half-plane contraction

Working in the half-plane makes the two boundary points corresponding
to the ends of a Potts row symmetric about the real line.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pick

open Complex Set Metric
open scoped ComplexConjugate

def right : Set ℂ := {z | 0 < z.re}

variable {a b z : ℂ}

/-- Coordinate in the disk vanishing at a. -/
def disk (a b : ℂ) := (b-a)/(b+conj a)

def half (a z : ℂ) := (a + z*conj a)/(1-z)

def move (x y : ℂ) := (y-x)/(1-conj x*y)

theorem add_ne_zero (ha : a ∈ right) (hb : b ∈ right) : b+conj a ≠ 0 := by
  intro h
  apply_fun Complex.re at h
  simp at h
  exact (add_pos (show 0 < b.re from hb) (show 0 < a.re from ha)).ne h.symm

theorem disk_difference (a b : ℂ) :
    ‖b+conj a‖^2 - ‖b-a‖^2 = 4*a.re*b.re := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem disk_lt (ha : a ∈ right) (hb : b ∈ right) : ‖disk a b‖ < 1 := by
  rw [disk, norm_div, div_lt_one (norm_pos_iff.mpr (add_ne_zero ha hb))]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sub_pos, disk_difference]
  exact mul_pos (mul_pos (by norm_num) ha) hb

theorem one_sub_ne (hz : ‖z‖ < 1) : 1-z ≠ 0 :=
  sub_ne_zero.mpr fun h => hz.ne (h.symm ▸ norm_one)

theorem half_mem (ha : a ∈ right) (hz : ‖z‖ < 1) : half a z ∈ right := by
  change 0 < (half a z).re
  rw [half, Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (one_sub_ne hz))
  have h : 0 < (1-‖z‖^2) * a.re :=
    mul_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))) ha
  convert h using 1
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem half_diff (a : ℂ) : DifferentiableOn ℂ (half a) (ball 0 1) := by
  refine DifferentiableOn.div ?_ ?_ (fun _ hz => one_sub_ne (mem_ball_zero_iff.mp hz))
  all_goals fun_prop

theorem half_disk (ha : a ∈ right) (hb : b ∈ right) : half a (disk a b) = b := by
  refine (div_eq_iff (one_sub_ne (disk_lt ha hb))).mpr ?_
  have hd := add_ne_zero ha hb
  unfold disk
  field_simp
  ring

theorem move_difference (a b : ℂ) :
    ‖1-conj a*b‖^2 - ‖b-a‖^2 = (1-‖a‖^2)*(1-‖b‖^2) := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem move_ne (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : 1-conj a*b ≠ 0 :=
  one_sub_ne (by rw [norm_mul, norm_conj]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ha)

theorem move_norm (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖move a b‖ ≤ 1 := by
  rw [move, norm_div, div_le_one (norm_pos_iff.mpr (move_ne ha hb))]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sub_nonneg, move_difference]
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha.le))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hb))

theorem move_diff (ha : ‖a‖ < 1) : DifferentiableOn ℂ (move a) (closedBall 0 1) := by
  refine DifferentiableOn.div ?_ ?_ (fun _ hb => move_ne ha (mem_closedBall_zero_iff.mp hb))
  all_goals fun_prop

variable {f : ℂ → ℂ}

theorem contraction (hd : DifferentiableOn ℂ f right) (hf : ∀ z ∈ right, ‖f z‖ ≤ 1)
    (ha : a ∈ right) (hb : b ∈ right) (hfa : ‖f a‖ < 1) :
    ‖move (f a) (f b)‖ ≤ ‖disk a b‖ := by
  have hh : MapsTo (half a) (ball 0 1) right :=
    fun _ hz => half_mem ha (mem_ball_zero_iff.mp hz)
  have hm : MapsTo f right (closedBall 0 1) :=
    fun _ hz => mem_closedBall_zero_iff.mpr (hf _ hz)
  have hg := (move_diff hfa).comp (hd.comp (half_diff a) hh) (hm.comp hh)
  have h0 : (move (f a) ∘ (f ∘ half a)) 0 = 0 := by simp [move, half]
  have hmap : MapsTo (move (f a) ∘ (f ∘ half a)) (ball 0 1) (closedBall 0 1) :=
    fun z hz => mem_closedBall_zero_iff.mpr (move_norm hfa (hf _ (hh hz)))
  simpa only [Function.comp_apply, half_disk ha hb] using
    Complex.norm_le_norm_of_mapsTo_ball hg hmap h0 (disk_lt ha hb)


theorem pick_aux (hd : DifferentiableOn ℂ f right) (hf : ∀ z ∈ right, ‖f z‖ ≤ 1)
    (ha : a ∈ right) (hb : b ∈ right) (hfa : ‖f a‖ < 1) :
    4*a.re*b.re * ‖1-conj (f a)*f b‖^2 ≤
      ‖b+conj a‖^2 * ((1-‖f a‖^2)*(1-‖f b‖^2)) := by
  have e := contraction hd hf ha hb hfa
  rw [move, disk, norm_div, norm_div,
    div_le_div_iff₀ (norm_pos_iff.mpr (move_ne hfa (hf b hb)))
       (norm_pos_iff.mpr (add_ne_zero ha hb))] at e
  have h := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow, mul_pow] at h
  rw [← disk_difference, ← move_difference]
  linear_combination h

/-- The determinant inequality, including constant unit-modulus functions. -/
theorem pick (hd : DifferentiableOn ℂ f right) (hf : ∀ z ∈ right, ‖f z‖ ≤ 1)
    (ha : a ∈ right) (hb : b ∈ right) :
    4*a.re*b.re * ‖1-conj (f a)*f b‖^2 ≤
      ‖b+conj a‖^2 * ((1-‖f a‖^2)*(1-‖f b‖^2)) := by
  let L (t : ℝ) := 4*a.re*b.re * ‖1-conj ((t:ℂ)*f a)*((t:ℂ)*f b)‖^2
  let R (t : ℝ) := ‖b+conj a‖^2 * ((1-‖(t:ℂ)*f a‖^2)*(1-‖(t:ℂ)*f b‖^2))
  have hl : Tendsto L (𝓝[<] 1) (𝓝 (L 1)) := by
    have : Continuous L := by unfold L; fun_prop
    exact this.continuousWithinAt
  have hr : Tendsto R (𝓝[<] 1) (𝓝 (R 1)) := by
    have : Continuous R := by unfold R; fun_prop
    exact this.continuousWithinAt
  have hv : L 1 ≤ R 1 := by
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
      (zero_lt_one : (0:ℝ)<1))] with t (ht : t < 1) (ht' : 0 < t)
    have e (z : ℂ) (hz : z ∈ right) : ‖(t:ℂ)*f z‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ht'.le]
      exact (mul_le_of_le_one_right ht'.le (hf z hz)).trans_lt ht
    exact pick_aux (f := fun z => (t:ℂ)*f z) (hd.const_mul _)
      (fun z hz => (e z hz).le) ha hb (e a ha)
  simpa [L, R] using hv

/-- On conjugate inputs the determinant bound has a simple square root. -/
theorem symmetric (hd : DifferentiableOn ℂ f right) (hf : ∀ z ∈ right, ‖f z‖ ≤ 1)
    (ha : a ∈ right) (hs : ‖f (conj a)‖ = ‖f a‖) :
    a.re * ‖1-conj (f a)*f (conj a)‖ ≤ ‖a‖ * (1-‖f a‖^2) := by
  have hb : conj a ∈ right := ha
  have h := pick hd hf ha hb
  rw [Complex.conj_re, hs, ← two_mul, norm_mul, norm_conj, show ‖(2:ℂ)‖=2 by simp] at h
  have hk := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hf a ha) (n := 2))
  apply (sq_le_sq₀ (mul_nonneg (show 0 ≤ a.re from le_of_lt ha) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) hk)).mp
  linear_combination h / 4
end Quench.Potts.Pick
end
