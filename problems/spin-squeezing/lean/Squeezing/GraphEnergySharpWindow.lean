module

public import Squeezing.GraphEnergySharpKraus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Smooth lattice windows for a spin measurement

Two neighboring translates of a truncated cosine have squares adding to
one. Their overlap changes only to second order in the spectral shift.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

def grid (x : ℝ) : Finset ℤ := {⌊x⌋,⌊x⌋+1}

def window (n : ℤ) (x : ℝ) := Real.cos (Real.pi/2 * min |x-n| 1)

theorem window_zero {n : ℤ} {x : ℝ} (h : 1 ≤ |x-n|) : window n x = 0 := by
  rw [window,min_eq_right h,mul_one,Real.cos_pi_div_two]

theorem window_outside {n : ℤ} {x : ℝ} (h : n ∉ grid x) : window n x = 0 := by
  apply window_zero
  simp only [grid,Finset.mem_insert,Finset.mem_singleton] at h
  by_cases he : n < ⌊x⌋
  · have ht : (n:ℝ)+1 ≤ (⌊x⌋:ℝ) := by exact_mod_cast (show n+1 ≤ ⌊x⌋ by omega)
    linarith only [ht,Int.floor_le x,le_abs_self (x-(n:ℝ))]
  have ht : (⌊x⌋:ℝ)+2 ≤ (n:ℝ) := by exact_mod_cast (show ⌊x⌋+2 ≤ n by omega)
  linarith only [ht,Int.lt_floor_add_one x,neg_le_abs (x-(n:ℝ))]

theorem window_lipschitz (n : ℤ) (x y : ℝ) :
    |window n x-window n y| ≤ 2*|x-y| := by
  have hh (a b : ℝ) : |min a 1 - min b 1| ≤ |a-b| := by
    rcases le_total a 1 with ha|ha <;> rcases le_total b 1 with hb|hb <;>
      rw [show min a 1 = _ from (by first | exact min_eq_left ha | exact min_eq_right ha),
        show min b 1 = _ from (by first | exact min_eq_left hb | exact min_eq_right hb)] <;>
      exact abs_le.mpr ⟨by linarith only [ha,hb,le_abs_self (a-b),neg_le_abs (a-b)],
        by linarith only [ha,hb,le_abs_self (a-b),neg_le_abs (a-b)]⟩
  unfold window
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ Real.pi/2 by positivity)]
  refine mul_le_mul (by linarith only [Real.pi_lt_four]) ?_ (abs_nonneg _) (by norm_num)
  apply (hh _ _).trans
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (x-(n:ℝ)) (y-(n:ℝ))

variable {s : Finset ℤ} {x y : ℝ}

theorem grid_partition (x : ℝ) : ∑ n ∈ grid x, window n x ^ 2 = 1 := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  rw [grid,Finset.sum_pair (by omega : ⌊x⌋ ≠ ⌊x⌋+1),window,window,Int.cast_add,Int.cast_one,
    abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonpos (sub_nonpos.mpr hu.le),
    min_eq_left (by linarith only [hu] : x-(⌊x⌋:ℝ) ≤ 1),
    min_eq_left (by linarith only [hl] : -(x-((⌊x⌋:ℝ)+1)) ≤ 1),
    show Real.pi/2 * -(x-((⌊x⌋:ℝ)+1)) = Real.pi/2 - Real.pi/2*(x-(⌊x⌋:ℝ)) by ring,
    Real.cos_pi_div_two_sub,Real.cos_sq_add_sin_sq]

theorem window_partition (h : grid x ⊆ s) : ∑ n ∈ s, window n x ^ 2 = 1 := by
  refine (Finset.sum_subset h ?_).symm.trans (grid_partition x)
  intro n _ hn
  rw [window_outside hn]
  norm_num

theorem window_distance (hx : grid x ⊆ s) (hy : grid y ⊆ s) :
    ∑ n ∈ s, (window n x - window n y)^2 ≤ 16*(x-y)^2 := by
  let u := grid x ∪ grid y
  have hu : u ⊆ s := Finset.union_subset hx hy
  have hc : u.card ≤ 4 := by
    have hg (z : ℝ) : (grid z).card = 2 := Finset.card_pair (by omega)
    exact (Finset.card_union_le _ _).trans (by rw [hg,hg])
  have hh (n : ℤ) (_ : n ∈ s) (hn : n ∉ u) : (window n x - window n y)^2 = 0 := by
    simp only [u,Finset.mem_union,not_or] at hn
    rw [window_outside hn.1,window_outside hn.2]
    norm_num
  rw [←Finset.sum_subset hu hh]
  have hl (n : ℤ) : (window n x - window n y)^2 ≤ 4*(x-y)^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (window_lipschitz n x y) 2
    rw [sq_abs,mul_pow,sq_abs] at ht
    linarith only [ht]
  refine (Finset.sum_le_sum fun n _ => hl n).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hh' : (u.card:ℝ) ≤ 4 := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg (x-y))]

theorem window_overlap (hx : grid x ⊆ s) (hy : grid y ⊆ s) :
    |(∑ n ∈ s, window n x * window n y) - 1| ≤ 8*(x-y)^2 := by
  have he : ∑ n ∈ s, (window n x - window n y)^2 =
      1 - 2*(∑ n ∈ s, window n x * window n y) + 1 := by
    simp only [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum,window_partition hx,window_partition hy]
  have hl := Finset.sum_nonneg (s:=s) (fun n _ => sq_nonneg (window n x-window n y))
  rw [he] at hl
  exact abs_le.mpr ⟨by linarith only [he,window_distance hx hy],
    by linarith only [hl,sq_nonneg (x-y)]⟩

theorem window_error (hx : grid x ⊆ s) :
    ∑ n ∈ s, window n x ^ 2 * (x-n)^2 ≤ 1 := by
  apply le_trans _ (window_partition hx).le
  refine Finset.sum_le_sum fun n _ => ?_
  rcases le_total |x-(n:ℝ)| 1 with h|h
  · refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h
  rw [window_zero h]
  norm_num

theorem window_moment (hx : grid x ⊆ s) (a : ℝ) :
    ∑ n ∈ s, window n x ^ 2 * ((n:ℝ)-a)^2 ≤ 2+2*(x-a)^2 := by
  have hh (n : ℤ) : ((n:ℝ)-a)^2 ≤ (x-n)^2*2+2*(x-a)^2 := by
    linarith only [sq_nonneg (2*x-a-n)]
  have h := Finset.sum_le_sum (s:=s) fun n _ =>
    mul_le_mul_of_nonneg_left (hh n) (sq_nonneg (window n x))
  simp only [mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul,
    window_partition hx] at h
  linarith only [h,window_error hx]

end Squeezing.GraphEnergy.Sharp
