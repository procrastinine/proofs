import Kpz.Profile.WaveFrequency

/-!
# Finite differences in a moving frame

To detect a signal with alternating signs on a short grid we use a
normalised difference of its samples. Each differentiation introduces
a remainder. Bounding it at once avoids taking any of its derivatives.
-/

noncomputable section
open Real Set

namespace Kpz.Profile.Gauge

/-- The normalisation preserves pointwise bounds at every order. -/
def delta (a : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | m+1, f, x => (delta a m f x - delta a m f (x+a))/2

variable {a x K C R : ℝ} {f g h : ℝ → ℝ} {m : ℕ}

lemma delta_bound (ha : 0 ≤ a) (hf : ∀ y ∈ Icc x (x+m*a), |f y| ≤ K) :
    |delta a m f x| ≤ K := by
  induction m generalizing x with
  | zero => exact hf x (by simp)
  | succ m ih =>
    rw [Nat.cast_succ] at hf
    have h₁ := ih (x := x) (fun y hy => hf y ⟨hy.1,by linarith [hy.2]⟩)
    have h₂ := ih (x := x+a) (fun y hy => hf y ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    rw [delta,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₁,h₂,abs_sub (delta a m f x) (delta a m f (x+a))]

lemma delta_derivative (ha : 0 ≤ a)
    (hd : ∀ y ∈ Icc x (x+m*a), HasDerivAt f (R*g y+h y) y) :
    HasDerivAt (delta a m f) (R*delta a m g x + delta a m h x) x := by
  induction m generalizing x with
  | zero => exact hd x (by simp)
  | succ m ih =>
    rw [Nat.cast_succ] at hd
    have h₁ := ih (x := x) (fun y hy => hd y ⟨hy.1,by linarith [hy.2]⟩)
    have h₂ := ih (x := x+a) (fun y hy => hd y ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    have h' := (h₁.sub (h₂.comp_add_const x a)).div_const (2:ℝ)
    change HasDerivAt (fun z => (delta a m f z - delta a m f (z+a))/2)
      (R*((delta a m g x - delta a m g (x+a))/2) + (delta a m h x-delta a m h (x+a))/2) x
    convert h' using 1
    ring

/-- The `j`-th function represents a derivative divided by `R^j`.
Only undifferentiated error terms are needed. -/
def Controlled (R C : ℝ) (I : Set ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x ∈ I, |f x| ≤ C
  | m+1, f => ∃ g h : ℝ → ℝ, Controlled R C I m g ∧
      (∀ x ∈ I, |h x| ≤ C/R) ∧ (∀ x ∈ I, HasDerivAt f (R*g x+h x) x)

theorem Controlled.delta_bound {I : Set ℝ} (hf : Controlled R C I m f)
    (hc : 0 ≤ C) (hr : 0 < R) (ha : 0 < a) (har : a*R ≤ 1)
    (hx : Icc x (x+m*a) ⊆ I) :
    |delta a m f x| ≤ C * ((a*R)^m + a/R) := by
  induction m generalizing f x with
  | zero =>
    have h₁ : |f x| ≤ C := hf x (hx (by simp))
    rw [delta,pow_zero]
    exact h₁.trans (le_mul_of_one_le_right hc (le_add_of_nonneg_right (by positivity)))
  | succ m ih =>
    rw [Nat.cast_succ] at hx
    obtain ⟨g,h,hg,hh,hd⟩ := hf
    have hi (y : ℝ) (hy : y ∈ Icc x (x+a)) : Icc y (y+m*a) ⊆ I :=
      fun z hz => hx ⟨hy.1.trans hz.1,by linarith [hz.2,hy.2]⟩
    have hy (y : ℝ) (hy : y ∈ Icc x (x+a)) :
        HasDerivAt (delta a m f) (R*delta a m g y + delta a m h y) y :=
      delta_derivative ha.le (fun z hz => hd _ (hi y hy hz))
    obtain ⟨y,hy',hy''⟩ := exists_hasDerivAt_eq_slope (delta a m f)
      (fun y => R*delta a m g y + delta a m h y) (show x < x+a by linarith)
      (fun y hy' => (hy y hy').continuousAt.continuousWithinAt)
      (fun y hy' => hy y (Ioo_subset_Icc_self hy'))
    have hsub := hi y (Ioo_subset_Icc_self hy')
    have h₁ := ih hg hsub
    have h₂ := Gauge.delta_bound (m := m) (x := y) ha.le (fun z hz => hh _ (hsub hz))
    have hb : |R*delta a m g y + delta a m h y| ≤
        R*(C*((a*R)^m+a/R)) + C/R := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos hr]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hr.le) h₂
    rw [hy'',show x+a-x=a by ring,abs_div,abs_of_pos ha,div_le_iff₀ ha] at hb
    rw [delta,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm]
    have h' := mul_le_mul_of_nonneg_right har (show 0 ≤ C*a/R by positivity)
    rw [pow_succ]
    simp only [div_eq_mul_inv] at hb h' ⊢
    linarith only [hb,h',show 0 ≤ C*(a*R)^m * (a*R) by positivity]

end Kpz.Profile.Gauge
