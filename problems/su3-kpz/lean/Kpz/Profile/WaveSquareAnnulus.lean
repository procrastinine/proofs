module

public import Kpz.Profile.WaveSquarePower

/-!
# Uniform estimates on the thin annulus

The two variance parameters have nearly equal exponential factors.
Their difference stays bounded even for large squares. The same
one-variable moment estimate used for spectral continuation therefore
applies to the four matrices in the first variation.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {L l : ℝ} {z w : ℂ} {m : ℕ}

lemma annulus (hL : 10^27 ≤ L) (hl : 0 ≤ l) (hl' : l ≤ L) (hz : |z.im| ≤ 1/(10*L)) :
    drift l (spectral 1 z) ≤ 0.41 ∧ (ranks l (spectral 1 z):ℝ) ≤ 34*L := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have h₀ : L * |2*1*z.im| ≤ 0.2 := by
    rw [mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [(le_div_iff₀ (by positivity)).mp hz]
  have h₁ : |2*1*z.im| ≤ 0.001 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hL,h₀]
  have h₂ : l * sin (1*z.re)^2 ≤ L := by
    apply le_trans _ hl'
    apply mul_le_of_le_one_right hl
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  obtain ⟨ha,hb⟩ := exp_difference h₁
  constructor
  · rw [drift,past_eq,future_eq,← mul_sub,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ l * sin (1*z.re)^2)]
    apply le_trans (mul_le_mul h₂ ha (abs_nonneg _) hp.le)
    linarith only [h₀]
  · have he : past l (spectral 1 z) + future l (spectral 1 z) ≤ 2.01 * L := by
      rw [past_eq,future_eq,← mul_add,mul_comm 2.01 L]
      exact mul_le_mul h₂ hb (by positivity) hp.le
    have hn : 0 ≤ 16*(1 + (past l (spectral 1 z) + future l (spectral 1 z))) := by
      unfold past future
      positivity
    exact (Nat.ceil_lt_add_one hn).le.trans (by linarith only [he,hL])

lemma spectral_ne (r : ℝ) (z : ℂ) : spectral r z ≠ 0 :=
  neg_ne_zero.mpr (Complex.exp_ne_zero _)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {W : ℂ → Ω → Operator m}

lemma Law.annulus_pair (h : Law ν W l) (hL : 10^27 ≤ L) (hm : L^9 ≤ m)
    (hl : 0 ≤ l) (hl' : l ≤ L) (hz : |z.im| ≤ 1/(10*L)) (hw : |w.im| ≤ 1/(10*L)) :
    ‖kernelMean ν W (spectral 1 z, spectral 1 w)‖ ≤ (cap L)^2 := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hpm : 0 < m := by exact_mod_cast (pow_pos hp _).trans_le hm
  have hs := (length_large hL hm).1
  have ha (u : ℂ) (hu : |u.im| ≤ 1/(10*L)) :
      Integrable (fun ω => ‖extreme (W (spectral 1 u) ω)‖^2) ν ∧
      (∫ ω, ‖extreme (W (spectral 1 u) ω)‖^2 ∂ν) ≤ (cap L)^2 := by
    obtain ⟨hd,hr⟩ := annulus hL hl hl' hu
    have hx : 10^18 * (ranks l (spectral 1 u):ℝ)^2 ≤ m := le_trans (by gcongr) hs
    obtain ⟨hi,he⟩ := h.second hl (spectral_ne _ _) hx
    exact ⟨hi,he.trans (pow_le_pow_left₀ (by unfold momentBound; positivity)
      (short_moment hp hd hr) 2)⟩
  obtain ⟨hi,he⟩ := ha z hz
  obtain ⟨hj,hf⟩ := ha w hw
  unfold kernelMean
  apply (norm_integral_le_of_norm_le ((hi.add hj).div_const 2)
    (Filter.Eventually.of_forall (fun _ => product_le _ _ hpm))).trans
  simp only [Pi.add_apply,integral_div,integral_add hi hj]
  linarith only [he,hf]

/-- A contour factor in a first variation has the law of a relative
loop on a shorter rectangle. After balancing the two lengths, the new
spectral angle is in the same narrow annulus. -/
def Inserted (ν : Measure Ω) (L : ℝ) (V : Ω → Operator m) : Prop :=
  ∃ (W : ℂ → Ω → Operator m) (l : ℝ) (z : ℂ),
    0 ≤ l ∧ l ≤ L ∧ |z.im| ≤ 1/(10*L) ∧ Law ν W l ∧ V = W (spectral 1 z)

theorem Inserted.high {V : Ω → Operator m} (h : Inserted ν L V) (hL : 10^27 ≤ L)
    (hm : L^9 ≤ m) : High ν L (extreme ∘ V) := by
  obtain ⟨W,l,z,hl,hb,hz,hw,rfl⟩ := h
  obtain ⟨hd,hr⟩ := annulus hL hl hb hz
  exact hw.high hL hm hl (spectral_ne _ _) hd hr

end Kpz.Profile.UniformColour.Certificate.Square
