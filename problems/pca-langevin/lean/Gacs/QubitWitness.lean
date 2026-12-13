import Gacs.QubitFrame

/-!
# The sign of the reflected second-order interaction

At the depolarization threshold, reflection of the two insertion
times gives a signed four-term matrix element. We prove strict
noncancellation for every interaction size. A determinant test then
persists at a small positive shift of the scaled time.
-/

noncomputable section
namespace Gacs.Critical.Witness
open Real Set Filter Topology

def threshold : ℝ := log 3

theorem time_pos : 0 < threshold := log_pos (by norm_num)

def f (s : ℝ) : ℝ :=
  (exp (-s) - exp (-(threshold-s)) + 2/3) / 4

theorem endpoint : f threshold = 0 := by
  unfold f threshold
  rw [exp_neg,exp_log (by norm_num),sub_self,neg_zero,exp_zero]
  norm_num

theorem decreasing : StrictAnti f := by
  intro s t h
  have h₁ := exp_lt_exp.mpr (neg_lt_neg h)
  have h₂ := exp_lt_exp.mpr (show -(threshold-s) < -(threshold-t) by linarith)
  unfold f
  linarith

theorem positive {s : ℝ} (h : s < threshold) : 0 < f s :=
  endpoint ▸ decreasing h

theorem reflected {s t : ℝ} (hs : s ∈ Icc 0 threshold) (ht : t ∈ Icc 0 threshold) :
    |s+t-threshold| ≤ threshold - |s-t| := by
  obtain ⟨hs,hs'⟩ := hs
  obtain ⟨ht,ht'⟩ := ht
  rw [abs_le,abs_eq_max_neg]
  constructor <;> rcases le_total (s-t) (-(s-t)) with h | h <;>
    first | rw [max_eq_right h]; linarith | rw [max_eq_left h]; linarith

theorem reflected_lt {s t : ℝ} (hs : s ∈ Ioo 0 threshold) (ht : t ∈ Ioo 0 threshold) :
    |s+t-threshold| < threshold - |s-t| := by
  obtain ⟨hs,hs'⟩ := hs
  obtain ⟨ht,ht'⟩ := ht
  rw [abs_lt,abs_eq_max_neg]
  constructor <;> rcases le_total (s-t) (-(s-t)) with h | h <;>
    first | rw [max_eq_right h]; linarith | rw [max_eq_left h]; linarith

def kernel (l : ℕ) (s t : ℝ) : ℝ :=
  f s ^ l * f t ^ l * (f (threshold - |s-t|) + (-1)^l * f |s+t-threshold|)

theorem orient (l : ℕ) {s t : ℝ} (hs : s ≤ threshold) (ht : t ≤ threshold) :
    f s ^ l * f t ^ l * (f |s+t-threshold| - f (threshold - |s-t|)) ≤
    (-1) ^ l * kernel l s t := by
  have ht₁ := decreasing.antitone hs
  have ht₂ := decreasing.antitone ht
  have ht₃ := decreasing.antitone (sub_le_self threshold (abs_nonneg (s-t)))
  rw [endpoint] at ht₁ ht₂ ht₃
  have sign : -(1:ℝ) ≤ (-1:ℝ)^l := by
    have h := neg_le_abs ((-1:ℝ)^l)
    rw [abs_pow,abs_neg,abs_one,one_pow] at h
    linarith
  have square : ((-1:ℝ)^l)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  unfold kernel
  calc
    _ ≤ f s ^ l * f t ^ l * (f |s+t-threshold| + (-1)^l * f (threshold - |s-t|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [mul_le_mul_of_nonneg_right sign ht₃]
    _ = _ := by
      linear_combination - f s ^ l * f t ^ l * f |s+t-threshold| * square

theorem nonneg (l : ℕ) {s t : ℝ} (hs : s ∈ Icc 0 threshold) (ht : t ∈ Icc 0 threshold) :
    0 ≤ (-1)^l * kernel l s t := by
  have h₁ := decreasing.antitone hs.2
  have h₂ := decreasing.antitone ht.2
  rw [endpoint] at h₁ h₂
  have h₃ := sub_nonneg.mpr (decreasing.antitone (reflected hs ht))
  exact le_trans (by positivity) (orient l hs.2 ht.2)

theorem interior (l : ℕ) {s t : ℝ} (hs : s ∈ Ioo 0 threshold) (ht : t ∈ Ioo 0 threshold) :
    0 < (-1)^l * kernel l s t := by
  have h₁ := positive hs.2
  have h₂ := positive ht.2
  have h₃ := sub_pos.mpr (decreasing (reflected_lt hs ht))
  exact lt_of_lt_of_le (by positivity) (orient l hs.2.le ht.2.le)

def coefficient (l : ℕ) :=
  2 * ∫ s in (0:ℝ)..threshold, ∫ t in (0:ℝ)..threshold, kernel l s t

theorem square_pos {g : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry g))
    (nn : ∀ {s t}, s ∈ Icc 0 threshold → t ∈ Icc 0 threshold → 0 ≤ g s t)
    (pos : ∀ {s t}, s ∈ Ioo 0 threshold → t ∈ Ioo 0 threshold → 0 < g s t) :
    0 < ∫ s in (0:ℝ)..threshold, ∫ t in (0:ℝ)..threshold, g s t := by
  have hmid : threshold / 2 ∈ Ioo 0 threshold :=
    ⟨half_pos time_pos,half_lt_self time_pos⟩
  have hcont : Continuous (g (threshold / 2)) := by
    have H := hc.comp (show Continuous (fun t : ℝ => (threshold/2,t)) by fun_prop)
    exact H
  apply intervalIntegral.integral_pos time_pos
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := g) (μ := MeasureTheory.volume) hc 0 threshold).continuousOn
  · intro s hs
    exact intervalIntegral.integral_nonneg time_pos.le fun _ ht => nn ⟨hs.1.le,hs.2⟩ ht
  · refine ⟨_,Ioo_subset_Icc_self hmid,?_⟩
    apply intervalIntegral.integral_pos time_pos hcont.continuousOn
    · exact fun _ ht => nn (Ioo_subset_Icc_self hmid) ⟨ht.1.le,ht.2⟩
    · exact ⟨_,Ioo_subset_Icc_self hmid,pos hmid hmid⟩

/-- The bracket has alternating sign and the integral is strictly nonzero. -/
theorem sign (l : ℕ) : 0 < (-1)^l * coefficient l := by
  let g := fun s t => (-1:ℝ)^l * kernel l s t
  have hc : Continuous (Function.uncurry g) := by
    change Continuous (fun x : ℝ × ℝ => g x.1 x.2)
    dsimp [g,kernel,f]
    fun_prop
  have hi := square_pos hc (nonneg l) (interior l)
  dsimp only [g] at hi
  simp_rw [intervalIntegral.integral_const_mul] at hi
  unfold coefficient
  rw [mul_left_comm]
  exact mul_pos (by norm_num) hi

/-- A strict determinant test persists to the right of the threshold. -/
theorem determinant (l : ℕ) {a b c : ℝ → ℝ} (ha : ContinuousAt a 0)
    (hb : ContinuousAt b 0) (hc : ContinuousAt c 0)
    (off : b 0 = coefficient l) (zero : c 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), a t * c t - (b t)^2 < 0 := by
  have hn : coefficient l ≠ 0 := by
    intro h
    have e := sign l
    rw [h,mul_zero] at e
    exact lt_irrefl _ e
  have hz : (a * c - b^2) 0 < 0 := by
    change a 0 * c 0 - (b 0)^2 < 0
    rw [off,zero,mul_zero,zero_sub]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hn)
  exact ((ha.mul hc).sub (hb.pow 2)).eventually (gt_mem_nhds hz)

end Gacs.Critical.Witness
