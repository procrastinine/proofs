module

public import Squeezing.PairFrequencyOneScale

@[expose] public section

/-!
# Exact control of the nonoscillating grid term

For a decreasing positive function with a continuous primitive F
at zero, the error of a right-endpoint sum is at most F(h) − F(0).
This also applies to the integrable singularity in the centering
term for γ > 1.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One
open Set

variable {h γ : ℝ}

theorem monotone_sum (F f : ℝ → ℝ) (h₀ : F 0 = 0) (hc : ContinuousOn F (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt F (f x) x)
    (hn : ∀ x, 0 < x → 0 ≤ f x) (hm : AntitoneOn f (Ioi 0)) (d : ℕ) (hh : 0 < h) :
    0 ≤ F (d*h) - sum d h f ∧ F (d*h) - sum d h f ≤ F h := by
  let B (j : ℕ) := F (j*h)
  have hs (j : ℕ) : ∃ t : ℝ, j*h < t ∧ t < ((j:ℝ)+1)*h ∧
      h*f t = B (j+1)-B j := by
    have hj : 0 ≤ j*h := by positivity
    have hp : j*h < ((j:ℝ)+1)*h := by linarith
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F f hp (hc.mono (fun _ hx => hj.trans hx.1))
      (fun x hx => hd x (hj.trans_lt hx.1))
    refine ⟨t,ht.1,ht.2,?_⟩
    simpa only [B,Nat.cast_add,Nat.cast_one,
      show ((j:ℝ)+1)*h-j*h = h by ring,mul_comm h] using (eq_div_iff (sub_pos.mpr hp).ne').mp he
  have hleft (j : ℕ) : h*f (right h j) ≤ B (j+1)-B j := by
    obtain ⟨t,ht,hu,he⟩ := hs j
    have hp := (show 0 ≤ j*h by positivity).trans_lt ht
    rw [← he]
    exact mul_le_mul_of_nonneg_left (hm hp (hp.trans hu) hu.le) hh.le
  have hright (j : ℕ) : B ((j+1)+1)-B (j+1) ≤ h*f (right h j) := by
    obtain ⟨t,ht,_,he⟩ := hs (j+1)
    have hp : 0 < right h j := by unfold right; positivity
    rw [←he]
    rw [Nat.cast_add,Nat.cast_one] at ht
    exact mul_le_mul_of_nonneg_left (hm hp (hp.trans ht) ht.le) hh.le
  have hl := Finset.sum_le_sum (s := Finset.range d) (fun j _ => hleft j)
  have hr := Finset.sum_le_sum (s := Finset.range d) (fun j _ => hright j)
  rw [Finset.sum_range_sub B,show B 0 = 0 by simp [B,h₀],sub_zero] at hl
  rw [Finset.sum_range_sub (fun j => B (j+1)),show B (0+1) = F h by simp [B]] at hr
  have he : sum d h f = ∑ j ∈ Finset.range d, h*f (right h j) := by
    rw [sum,Fin.sum_univ_eq_sum_range (fun j => f (right h j)),Finset.mul_sum]
  rw [he]
  have hlast := (mul_nonneg hh.le (hn (right h d) (by unfold right; positivity))).trans (hleft d)
  change 0 ≤ B d - _ ∧ B d - _ ≤ F h
  exact ⟨sub_nonneg.mpr hl,by linarith⟩

theorem primitive_power (hγ : 1 < γ) : 0 < 1-1/γ := by
  rw [sub_pos,div_lt_one (zero_lt_one.trans hγ)]
  exact hγ

theorem primitive_continuous (hγ : 1 < γ) : Continuous (primitive γ) :=
  (Real.continuous_rpow_const (primitive_power hγ).le).div_const _

theorem primitive_zero (hγ : 1 < γ) : primitive γ 0 = 0 := by
  rw [primitive,Real.zero_rpow (primitive_power hγ).ne',zero_div]

theorem primitive_deriv (hγ : 1 < γ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (primitive γ) (inverse γ x) x := by
  have ht := (Real.hasDerivAt_rpow_const (p := 1-1/γ) (.inl hx.ne')).div_const (1-1/γ)
  rw [mul_div_cancel_left₀ _ (primitive_power hγ).ne',show (1:ℝ)-1/γ-1 = -(1/γ) by ring,
    Real.rpow_neg hx.le,←one_div] at ht
  exact ht

theorem inverse_sum (hγ : 1 < γ) (d : ℕ) (hh : 0 < h) :
    0 ≤ primitive γ (d*h)-sum d h (inverse γ) ∧
      primitive γ (d*h)-sum d h (inverse γ) ≤ primitive γ h := by
  apply monotone_sum _ _ (primitive_zero hγ) (primitive_continuous hγ).continuousOn
    (primitive_deriv hγ) _ _ d hh
  · intro x hx
    unfold inverse
    positivity
  intro x hx y _ hy
  have hγ' := zero_lt_one.trans hγ
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx _)
    (Real.rpow_le_rpow hx.le hy (by positivity))

theorem harmonic_sum (d : ℕ) (hh : 0 < h) :
    0 ≤ Real.log (1+d*h)-sum d h harmonic ∧
      Real.log (1+d*h)-sum d h harmonic ≤ Real.log (1+h) := by
  apply monotone_sum (fun x => Real.log (1+x)) harmonic (by simp) _ _ _ _ d hh
  · intro x hx
    exact ((Real.continuousAt_log (by linarith [show 0 ≤ x from hx] : 1+x ≠ 0)).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  · intro x hx
    simpa only [harmonic,one_div,mul_one,Function.comp_def] using!
      (Real.hasDerivAt_log (by positivity : 1+x ≠ 0)).comp x ((hasDerivAt_id' x).const_add 1)
  · intro x hx
    unfold harmonic
    positivity
  intro x hx y _ hy
  exact one_div_le_one_div_of_le (add_pos zero_lt_one hx) (by linarith)

end Squeezing.PairNoise.Frequency.One
