import Kpz.ThermalOrder.Cutoffs

/-!
# A cutoff with two bounded differences

An average of the piecewise linear cutoffs over their starting points is again a cutoff of the same kind. Its decrease varies slowly, and so does the variation of the decrease.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset

/-- The average of a function over the `w` integers up to a given one. -/
def mean (w : ℕ) (u : ℤ → ℝ) (r : ℤ) : ℝ := (w:ℝ)⁻¹*∑ i ∈ range w, u (r-i)

/-- The decrease of a function from one integer to the next. -/
def fall (u : ℤ → ℝ) (r : ℤ) : ℝ := u r-u (r+1)

variable {w : ℕ} {u : ℤ → ℝ} {c : ℝ}

theorem mean_bound (hw : 0 < w) (h : ∀ r, |u r| ≤ c) (r : ℤ) : |mean w u r| ≤ c := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [mean,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ hw']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h _).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

theorem mean_const (hw : 0 < w) {r : ℤ} (h : ∀ i : ℕ, i < w → u (r-i) = c) : mean w u r = c := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [mean,sum_congr rfl fun i hi => h i (mem_range.mp hi),sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hw'.ne']

theorem fall_mean (w : ℕ) (u : ℤ → ℝ) : fall (mean w u) = mean w (fall u) := by
  funext r
  rw [fall,mean,mean,mean,← mul_sub,← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [fall,show r+1-(i:ℤ) = r-i+1 by ring]

/-- The decrease of an average is a boundary term. -/
theorem fall_mean_bound (hw : 0 < w) (h : ∀ r, |u r| ≤ c) (r : ℤ) : |fall (mean w u) r| ≤ 2*c/w := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have e : ∑ i ∈ range w, fall u (r-i) = u (r+1-w)-u (r+1) := by
    have h₁ := sum_range_sub (fun i : ℕ => u (r+1-i)) w
    simp only [Nat.cast_zero,sub_zero] at h₁
    rw [← h₁]
    refine sum_congr rfl fun i _ => ?_
    rw [fall]
    push_cast
    rw [show r+1-((i:ℤ)+1) = r-i by ring,show r-(i:ℤ)+1 = r+1-i by ring]
  rw [fall_mean,mean,e,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ hw']
  refine (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq ?_)
  field_simp
  ring

/-- One up to `3w`, zero from `4w` on and linear in between. -/
def slope (w : ℕ) (s : ℤ) : ℝ := max 0 (min 1 ((4*(w:ℝ)-s)/w))

theorem slope_mem (w : ℕ) (s : ℤ) : 0 ≤ slope w s ∧ slope w s ≤ 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem slope_one (hw : 0 < w) {s : ℤ} (h : s ≤ 3*w) : slope w s = 1 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have h' : (s:ℝ) ≤ 3*w := by exact_mod_cast h
  rw [slope,min_eq_left ((one_le_div hw').mpr (by linarith)),max_eq_right zero_le_one]

theorem slope_zero {s : ℤ} (h : 4*(w:ℤ) ≤ s) : slope w s = 0 := by
  have h' : 4*(w:ℝ) ≤ s := by exact_mod_cast h
  rw [slope,max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg w)))]

theorem slope_fall (w : ℕ) (s : ℤ) : |fall (slope w) s| ≤ (w:ℝ)⁻¹ := by
  have h₁ := abs_max_sub_max_le_max (0:ℝ) (min 1 ((4*(w:ℝ)-s)/w)) 0 (min 1 ((4*(w:ℝ)-(s+1:ℤ))/w))
  have h₂ := abs_min_sub_min_le_max (1:ℝ) ((4*(w:ℝ)-s)/w) 1 ((4*(w:ℝ)-(s+1:ℤ))/w)
  have e (a u : ℝ) : max |a-a| |u| = |u| := by rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  rw [e] at h₁ h₂
  refine h₁.trans (h₂.trans (le_of_eq ?_))
  rw [← sub_div,show 4*(w:ℝ)-s-(4*w-(s+1:ℤ)) = 1 by push_cast; ring,abs_div,abs_one,abs_of_nonneg (Nat.cast_nonneg w),one_div]

/-- The averaged profile at positive and negative distances. -/
def profile (w : ℕ) : ℤ → ℝ := mean w (mean w (slope w))

/-- The averaged cutoff. -/
def softCutoff (w : ℕ) (r : ℤ) : ℂ := (profile w |r| : ℂ)

theorem profile_one (hw : 0 < w) {r : ℤ} (h : r ≤ 3*w) : profile w r = 1 :=
  mean_const hw fun i _ => mean_const hw fun j _ => slope_one hw (by omega)

theorem profile_zero (hw : 0 < w) {r : ℤ} (h : 6*(w:ℤ) ≤ r) : profile w r = 0 :=
  mean_const hw fun i hi => mean_const hw fun j hj => slope_zero (by omega)

theorem profile_mem (hw : 0 < w) (r : ℤ) : 0 ≤ profile w r ∧ profile w r ≤ 1 := by
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (by positivity) (sum_nonneg fun j _ => (slope_mem w _).1)),?_⟩
  exact (le_abs_self _).trans (mean_bound hw (fun _ => mean_bound hw (fun s => by rw [abs_of_nonneg (slope_mem w s).1]; exact (slope_mem w s).2) _) r)

theorem softCutoff_taper (hw : 0 < w) : Taper (3*w) (softCutoff w) := by
  refine ⟨fun r => ?_,fun r => ?_,fun r h => ?_,fun r h => ?_⟩
  · rw [softCutoff,Complex.norm_real,Real.norm_of_nonneg (profile_mem hw _).1]
    exact (profile_mem hw _).2
  · rw [softCutoff,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (by linarith [(profile_mem hw |r|).2])]
    linarith [(profile_mem hw |r|).1]
  · rw [softCutoff,profile_one hw (by exact_mod_cast h),Complex.ofReal_one]
  · rw [softCutoff,profile_zero hw (by push_cast at h; linarith),Complex.ofReal_zero]

/-- The decrease of the averaged cutoff. -/
theorem softCutoff_drop (hw : 0 < w) (r : ℤ) : drop (softCutoff w) r = (fall (profile w) r:ℂ) := by
  rw [drop]
  split
  · rename_i h
    rw [softCutoff,softCutoff,abs_of_nonneg h,abs_of_nonneg (by omega),fall,Complex.ofReal_sub]
  · rw [fall,profile_one hw (by omega),profile_one hw (by omega),sub_self,Complex.ofReal_zero]

theorem fall_support (hw : 0 < w) {r : ℤ} (h : fall (profile w) r ≠ 0) : 3*(w:ℤ) ≤ r ∧ r < 6*w := by
  constructor
  · by_contra hc
    exact h (by rw [fall,profile_one hw (by omega),profile_one hw (by omega),sub_self])
  · by_contra hc
    exact h (by rw [fall,profile_zero hw (by omega),profile_zero hw (by omega),sub_self])

/-- The bounds for the decrease and its first two differences. -/
theorem fall_bounds (hw : 0 < w) (r : ℤ) : |fall (profile w) r| ≤ (w:ℝ)⁻¹ ∧ |fall (fall (profile w)) r| ≤ 2/(w:ℝ)^2 ∧ |fall (fall (fall (profile w))) r| ≤ 4/(w:ℝ)^3 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have h₁ : fall (profile w) = mean w (mean w (fall (slope w))) := by rw [profile,fall_mean,fall_mean]
  have h₂ (r : ℤ) : |fall (mean w (fall (slope w))) r| ≤ 2*(w:ℝ)⁻¹/w := fall_mean_bound hw (slope_fall w) r
  refine ⟨?_,?_,?_⟩
  · rw [h₁]
    exact mean_bound hw (mean_bound hw (slope_fall w)) r
  · rw [h₁]
    refine (fall_mean_bound hw (mean_bound hw (slope_fall w)) r).trans_eq ?_
    field_simp
  · rw [h₁,fall_mean w (mean w _)]
    refine (fall_mean_bound hw h₂ r).trans_eq ?_
    field_simp
    norm_num

end Kpz.ThermalOrder
