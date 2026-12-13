module

public import Quench.Potts.Rectangles.TorusBand

/-!
# Recovering integer multiplicities from a trace with a uniform tail bound
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

variable (S : RowSpectrum C n) {x₀ x₁ b₀ : ℝ}

namespace Isolated

variable (I : Isolated C P x₀ x₁ b) {ε w : ℝ}
include D I

theorem weighted (he : 0 < ε) (ht : 1 ≤ t) (hw : |w| * exp (-(t-1)*b) ≤ ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum C n,
      w * exp (-t*x₀) + S.lowCount P b * (w*exp (-t*x₁)) ≤
        w * torusValue C l n t + ε * torusValue C l n 1 := by
  let f (x : ℝ) := w * exp (-t*x) + ε * exp (-(1:ℝ)*x)
  have hf : Continuous f := by unfold f;fun_prop
  have hl (x : ℝ) : w * exp (-t*x) < f x := lt_add_of_pos_right _ (by positivity)
  have hg (x : ℝ) (hx : b ≤ x) : 0 ≤ f x := by
    have h₁ : -w * exp (-(t-1)*x) ≤ ε :=
      (mul_le_mul (neg_le_abs _) (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hx (by linarith))) (exp_pos _).le (abs_nonneg _)).trans hw
    have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (-(1:ℝ)*x)).le
    rw [mul_assoc,← exp_add,show -(t-1)*x + -(1:ℝ)*x = -t*x by ring] at h₂
    unfold f
    linarith
  filter_upwards [I.compare D hf (hl x₀) (hl x₁) hg] with n hn
  intro hn' S
  rw [D.torus_sum S,D.torus_sum S,mul_sum,mul_sum,← sum_add_distrib]
  exact hn hn' S

theorem estimate (he : 0 < ε) (ht : 1 ≤ t)
    (ht' : exp (b - t*(b-x₁)) ≤ ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum C n,
      |exp (t*x₁) * (torusValue C l n t - exp (-t*x₀)) - S.lowCount P b| ≤
        ε * torusValue C l n 1 := by
  have hw : |exp (t*x₁)| * exp (-(t-1)*b) ≤ ε := by
    rw [abs_of_pos (exp_pos _),← exp_add,show t*x₁ + -(t-1)*b = b-t*(b-x₁) by ring]
    exact ht'
  have hv : |(-exp (t*x₁))| * exp (-(t-1)*b) ≤ ε := by rwa [abs_neg]
  have hi : exp (t*x₁) * exp (-t*x₁) = 1 := by rw [← exp_add];ring_nf;exact exp_zero
  filter_upwards [I.weighted D he ht hw,I.weighted D he ht hv] with n hn hn'
  intro h S
  specialize hn h S
  specialize hn' h S
  rw [hi,mul_one] at hn
  rw [neg_mul (exp (t*x₁)) (exp (-t*x₁)),hi] at hn'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem large_time (hh : BoundedHeat C l) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum C n,
      |exp (t*x₁) * (torusValue C l n t - exp (-t*x₀)) - S.lowCount P b| ≤ ε := by
  obtain ⟨U,hU,h⟩ := D.torus_upper hh one_pos
  have hp := zero_lt_one.trans_le hU
  have hε := div_pos he hp
  have hd := sub_pos.mpr I.separated
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((b-log (ε/U))/(b-x₁))] with t ht ht'
  have hw : exp (b - t*(b-x₁)) ≤ ε/U := by
    rw [← le_log_iff_exp_le hε]
    linarith [(div_le_iff₀ hd).mp ht']
  filter_upwards [I.estimate D hε ht hw,eventually_gt_atTop 0] with n hn hn'
  intro h' S
  exact (hn h' S).trans ((mul_le_mul_of_nonneg_left (h n hn') hε.le).trans_eq
    (div_mul_cancel₀ _ hp.ne'))

end Isolated

end Quench.Potts
end
