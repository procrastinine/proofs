import Kpz.ThermalOrder.ContractBound

/-!
# Piecewise linear cutoffs

The cutoffs are one near the origin, decrease linearly over a distance `R` and vanish afterwards. The kernels that multiply three separated operators are bounded by `1/R` and are supported at distances
between `R` and `4R`.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset

variable {R t : ℕ}

/-- One up to the distance `t` and zero from the distance `t+R` on. -/
def level (R t : ℕ) (x : ℤ) : ℝ := max 0 (min 1 (((t:ℝ)+R-|(x:ℝ)|)/R))

/-- The cutoff as a complex coefficient. -/
def cutoff (R t : ℕ) (x : ℤ) : ℂ := (level R t x : ℂ)

theorem level_nonneg (R t : ℕ) (x : ℤ) : 0 ≤ level R t x := le_max_left _ _

theorem level_le (R t : ℕ) (x : ℤ) : level R t x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_norm (R t : ℕ) (x : ℤ) : ‖cutoff R t x‖ ≤ 1 := by
  rw [cutoff,Complex.norm_real,Real.norm_of_nonneg (level_nonneg R t x)]
  exact level_le R t x

theorem cutoff_one (hR : 0 < R) {x : ℤ} (h : |x| ≤ t) : cutoff R t x = 1 := by
  have h' : |(x:ℝ)| ≤ t := by exact_mod_cast h
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [cutoff,level,min_eq_left ((one_le_div hR').mpr (by linarith)),max_eq_right zero_le_one,Complex.ofReal_one]

theorem cutoff_zero {x : ℤ} (h : (t:ℤ)+R ≤ |x|) : cutoff R t x = 0 := by
  have h' : (t:ℝ)+R ≤ |(x:ℝ)| := by exact_mod_cast h
  rw [cutoff,level,max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg R))),Complex.ofReal_zero]

theorem cutoff_step (R t : ℕ) (x : ℤ) : ‖cutoff R t x-cutoff R t (x+1)‖ ≤ (R:ℝ)⁻¹ := by
  rw [cutoff,cutoff,← Complex.ofReal_sub,Complex.norm_real,level,level,Real.norm_eq_abs]
  have h₁ := abs_max_sub_max_le_max (0:ℝ) (min 1 (((t:ℝ)+R-|(x:ℝ)|)/R)) 0 (min 1 (((t:ℝ)+R-|((x+1:ℤ):ℝ)|)/R))
  have h₂ := abs_min_sub_min_le_max (1:ℝ) (((t:ℝ)+R-|(x:ℝ)|)/R) 1 (((t:ℝ)+R-|((x+1:ℤ):ℝ)|)/R)
  have e (a u : ℝ) : max |a-a| |u| = |u| := by rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  rw [e] at h₁ h₂
  refine h₁.trans (h₂.trans ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ R from Nat.cast_nonneg R),div_eq_mul_inv]
  refine mul_le_of_le_one_left (by positivity) ?_
  have h₃ := abs_abs_sub_abs_le ((x+1:ℤ):ℝ) x
  have h₄ : ((x+1:ℤ):ℝ)-x = 1 := by push_cast; ring
  rw [h₄,abs_one] at h₃
  convert h₃ using 2
  ring

/-- The change of a function between neighbouring integers. -/
def change (g : ℤ → ℂ) (s : ℤ) : ℂ := g s-g (s+1)

theorem change_norm (R t : ℕ) (s : ℤ) : ‖change (cutoff R t) s‖ ≤ (R:ℝ)⁻¹ := cutoff_step R t s

theorem change_support (hR : 0 < R) {s : ℤ} (h : change (cutoff R t) s ≠ 0) : t ≤ |s| ∧ |s| ≤ t+R := by
  constructor
  · by_contra hc
    refine h ?_
    rw [change,cutoff_one hR (by omega),cutoff_one hR ?_,sub_self]
    have := abs_add_le s 1
    rw [abs_one] at this
    omega
  · by_contra hc
    refine h ?_
    rw [change,cutoff_zero (by omega),cutoff_zero ?_,sub_self]
    have := abs_sub_abs_le_abs_sub s (s+1)
    rw [show s-(s+1) = -1 by ring,abs_neg,abs_one] at this
    omega

theorem drop_eq {f : ℤ → ℂ} {r : ℤ} (h : 0 ≤ r) : drop f r = change f r := ite_eq_left h

theorem drop_norm (R t : ℕ) (r : ℤ) : ‖drop (cutoff R t) r‖ ≤ (R:ℝ)⁻¹ := by
  unfold drop
  split
  · exact cutoff_step R t r
  · rw [norm_zero]
    positivity

theorem drop_support (hR : 0 < R) {r : ℤ} (h : drop (cutoff R t) r ≠ 0) : t ≤ r ∧ r ≤ t+R := by
  have h₀ : 0 ≤ r := by
    by_contra hc
    exact h (ite_eq_right hc)
  rw [drop_eq h₀] at h
  have := change_support hR h
  rwa [abs_of_nonneg h₀] at this

theorem positive_norm (R t : ℕ) (r : ℤ) : ‖positive (cutoff R t) r‖ ≤ 1 := by
  unfold positive
  split
  · exact cutoff_norm R t r
  · rw [norm_zero]
    exact zero_le_one

theorem positive_support {r : ℤ} (h : positive (cutoff R t) r ≠ 0) : 1 ≤ r ∧ r ≤ t+R := by
  have h₀ : 1 ≤ r := by
    by_contra hc
    exact h (ite_eq_right hc)
  refine ⟨h₀,?_⟩
  rw [positive,ite_eq_left h₀] at h
  by_contra hc
  exact h (cutoff_zero (by rw [abs_of_nonneg (by omega)]; omega))

/-- A cutoff that is one up to the distance `R` and vanishes from the distance `2R` on. -/
structure Taper (R : ℕ) (f : ℤ → ℂ) : Prop where
  norm : ∀ r, ‖f r‖ ≤ 1
  rest : ∀ r, ‖1-f r‖ ≤ 1
  one : ∀ r : ℤ, |r| ≤ R → f r = 1
  zero : ∀ r : ℤ, 2*(R:ℤ) ≤ |r| → f r = 0

theorem taper_cutoff (hR : 0 < R) : Taper R (cutoff R R) := by
  refine ⟨cutoff_norm R R,fun r => ?_,fun r h => cutoff_one hR h,fun r h => cutoff_zero (by omega)⟩
  rw [cutoff,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [level_le R R r,level_nonneg R R r]

namespace Taper
variable {f : ℤ → ℂ} (hf : Taper R f)
include hf

theorem positive_norm (r : ℤ) : ‖positive f r‖ ≤ 1 := by
  unfold positive
  split
  · exact hf.norm r
  · rw [norm_zero]
    exact zero_le_one

theorem positive_support {r : ℤ} (h : positive f r ≠ 0) : 1 ≤ r ∧ r < 2*R := by
  have h₀ : 1 ≤ r := by
    by_contra hc
    exact h (ite_eq_right hc)
  rw [positive,ite_eq_left h₀] at h
  exact ⟨h₀,by_contra fun hc => h (hf.zero r (by rw [abs_of_nonneg (by omega)]; omega))⟩

theorem drop_support {r : ℤ} (h : drop f r ≠ 0) : R ≤ r ∧ r < 2*R := by
  have h₀ : 0 ≤ r := by
    by_contra hc
    exact h (ite_eq_right hc)
  rw [drop_eq h₀] at h
  constructor
  · by_contra hc
    exact h (by rw [change,hf.one r (by rw [abs_of_nonneg h₀]; omega),hf.one (r+1) (by rw [abs_of_nonneg (by omega)]; omega),sub_self])
  · by_contra hc
    exact h (by rw [change,hf.zero r (by rw [abs_of_nonneg h₀]; omega),hf.zero (r+1) (by rw [abs_of_nonneg (by omega)]; omega),sub_self])

end Taper

/-- The total decrease is one. -/
theorem drop_sum (hR : 0 < R) {n : ℕ} {x : ℤ} (hx : -1 ≤ x) (hx' : x+t+R ≤ n+1) : ∑ y ∈ box n, drop (cutoff R t) (y-x) = 1 := by
  have h₁ : ∑ k ∈ range (t+R+1), (cutoff R t (k:ℕ)-cutoff R t ((k+1:ℕ):ℕ)) = 1 := by
    rw [sum_range_sub' (fun k : ℕ => cutoff R t (k:ℤ)),cutoff_one hR (by simp),cutoff_zero (by push_cast; rw [abs_of_nonneg (by omega)]; omega),sub_zero]
  rw [← h₁]
  symm
  refine sum_bij_ne_zero (fun k _ _ => x+k) (fun k _ hk => ?_) (fun a _ _ b _ _ h => by omega) (fun y _ hy => ?_) (fun k _ _ => ?_)
  · have : change (cutoff R t) k ≠ 0 := by simpa [change] using hk
    have := (change_support hR this).2
    rw [abs_of_nonneg (by omega)] at this
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · have hs := drop_support hR hy
    refine ⟨(y-x).toNat,mem_range.mpr (by omega),?_,by omega⟩
    rw [drop_eq (by omega)] at hy
    have e : (((y-x).toNat:ℕ):ℤ) = y-x := by omega
    push_cast
    rw [e]
    exact hy
  · rw [drop_eq (by omega),change,add_sub_cancel_left]
    push_cast
    rfl

/-- A sum of squares over a window. -/
theorem square_sum {n : ℕ} (a : ℤ → ℂ) {c : ℝ} {M : ℕ} (h : ∀ r, ‖a r‖ ≤ c) (hs : ∀ r, a r ≠ 0 → |r| ≤ M) (x : ℤ) : ∑ y ∈ box n, ‖a (y-x)‖^2 ≤ (2*M+1)*c^2 := by
  have h₁ : ∑ y ∈ box n, ‖a (y-x)‖^2 ≤ ∑ y ∈ (box n).filter (fun y => |y-x| ≤ M), c^2 := by
    rw [sum_filter]
    refine sum_le_sum fun y _ => ?_
    split
    · exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2
    · rename_i hy
      rw [by_contra fun hn => hy (hs _ hn),norm_zero]
      norm_num
  refine h₁.trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
  have h₂ : ((box n).filter fun y => |y-x| ≤ M).card ≤ 2*M+1 := by
    refine (card_le_card (t:=Icc (x-M) (x+M)) fun y hy => ?_).trans ?_
    · have := abs_le.mp (mem_filter.mp hy).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rw [Int.card_Icc]
      omega
  exact_mod_cast h₂

end Kpz.ThermalOrder
