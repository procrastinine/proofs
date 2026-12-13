module

public import Quench.Potts.Contact.Powers
public import Quench.Three.FirstWindow

/-!
# A spin inequality on finite three-state tori at four aspect ratios
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

open SpinTorus Three Three.Spectral

variable {ι : Type*} {l : Filter ι} {n f g p q : ι → ℕ}

theorem bands {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, ∀ i,
      |S.scaled normalization i - (-(2*π/15))| ≤ δ ∨
      |S.scaled normalization i - 2*π/15| ≤ δ ∨ 4.6 ≤ S.scaled normalization i := by
  filter_upwards [first_window δ hd, Metric.tendsto_nhds.mp vacuum_limit.neg δ hd] with n hl hg
  intro S i
  by_cases hi : 0 < (S.line i).gap (ringVacuum Colour n) ell
  · exact .inr (hl _ hi)
  left
  rw [S.scaled_ground _ ell_pos.le ell_upper hi]
  simpa only [Pi.neg_apply,Real.dist_eq,neg_mul,neg_neg] using hg.le

/-- The shortest exterior length can be factored out even when its
eigenvalue is zero. The three differences in length stay macroscopic,
so the power approximation applies uniformly on the full spectrum. -/
theorem rectangles (hb : Range b) (hn : Tendsto n l atTop)
    (hf : Ratio l f n (4/3)) (hg : Ratio l g n (3/4))
    (hp : Ratio l p n (16/9)) (hq : Ratio l q n (9/16)) :
    ∀ᶠ i in l, ∀ F : Colour → ℝ, ∀ j ≤ q i,
      0 ≤ test b (moment normalization F (n i) (f i) j) (moment normalization F (n i) (g i) j)
        (moment normalization F (n i) (p i) j) (moment normalization F (n i) (q i) j) := by
  obtain ⟨δ,hd,h⟩ := robust hb
  have h₁ := hf.subtract hq (by norm_num)
  have h₂ := hg.subtract hq (by norm_num)
  have h₃ := hp.subtract hq (by norm_num)
  rw [show (4/3:ℝ)-9/16 = 37/48 by norm_num] at h₁
  rw [show (3/4:ℝ)-9/16 = 3/16 by norm_num] at h₂
  rw [show (16/9:ℝ)-9/16 = 175/144 by norm_num] at h₃
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hn.eventually (bands hd),
    powers calibrated hn h₁ (by norm_num) hd,powers calibrated hn h₂ (by norm_num) hd,
    powers calibrated hn h₃ (by norm_num) hd,hq.compare hf (by norm_num),
    hq.compare hg (by norm_num),hq.compare hp (by norm_num)] with i hi ha h₁ h₂ h₃ h₄ h₅ h₆
  intro F j hj
  let : NeZero (n i) := ⟨hi.ne'⟩
  obtain ⟨S,hs,_⟩ := RowSpectrum.exists_orthonormal Colour (n i) (Equiv.refl _)
  obtain ⟨W,hw,he⟩ := hs.moment_expansion calibrated F j
  rw [he _ (hj.trans h₄.le),he _ (hj.trans h₅.le),he _ (hj.trans h₆.le),he _ hj]
  refine test_sum hw fun v => test_shift h₄.le h₅.le h₆.le hj (S.base_nonneg _ _) ?_
  exact h _ _ _ _ (ha S v) (h₁ S v) (h₂ S v) (h₃ S v)


/-- The full excited exterior can be shortened with a rate strictly
below the first positive bulk-subtracted energy. -/
theorem base_bound {d : ℝ} (hd : d < 2*π/15) :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, ∀ i,
      0 < (S.line i).gap (ringVacuum Colour n) ell →
      S.base normalization i ≤ exp (-d/n) := by
  let δ := (2*π/15-d)/2
  have hp : 0 < δ := half_pos (sub_pos.mpr hd)
  have h₀ := calibrated.oblique_window (w := 0) (by norm_num) (by norm_num : (0:ℝ) < 1) hp
  simp only [obliquePoint,Complex.ofReal_zero,zero_mul,add_zero,RowLine.tiltedRate,
    mul_zero,sinh_zero,cosh_zero,one_mul] at h₀
  filter_upwards [h₀,first_window δ hp,eventually_gt_atTop 0] with n h hn hn'
  intro S i hi
  by_contra! ht
  have h₁ : exp (-1/n) ≤ S.base normalization i :=
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [pi_lt_four])
      (Nat.cast_nonneg n))).trans ht.le
  obtain ⟨_,hy,_⟩ := h (S.line i) (.inl h₁)
  have h₂ := log_lt_log (exp_pos _) ht
  rw [log_exp,div_lt_iff₀ (by positivity),RowSpectrum.base] at h₂
  rcases hn (S.line i) hi with hh|hh
  · linarith only [(abs_le.mp hh).1,(abs_le.mp hy).2,h₂,show δ = (2*π/15-d)/2 by rfl]
  have hc : δ + d < 4.6 := by unfold δ;linarith [pi_lt_four]
  linarith [(abs_le.mp hy).2]
end Quench.Potts.Contact
end
