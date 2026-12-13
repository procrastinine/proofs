module

public import Kpz.Profile.WaveSquareDisks

/-!
# Uniform angular bounds on compact sets as the colour count grows

On a fixed disk of complex angles both the spectral point and its
reciprocal stay bounded. Thus one common cutoff on the colour count
suffices to apply the flag estimate throughout the disk.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {l : ℝ} {g : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}

theorem entire_angles (hf : DifferentiableOn ℂ f nonzero) :
    Differentiable ℂ (coordinates 1 f) := by
  have hop : IsOpen nonzero :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  intro z
  exact (hf.differentiableAt (hop.mem_nhds
    (show (spectral 1 z.1,spectral 1 z.2) ∈ nonzero from
      ⟨spectral_ne _ _,spectral_ne _ _⟩))).comp z
    (show DifferentiableAt ℂ (fun p : ℂ × ℂ => (spectral 1 p.1,spectral 1 p.2)) z
      by unfold spectral; fun_prop)

lemma onto_angles (a : ℂ) (ha : a ≠ 0) : ∃ z, spectral 1 z = a := by
  refine ⟨Complex.log (-a)/Complex.I,?_⟩
  unfold spectral
  rw [Complex.ofReal_one,mul_one,mul_div_cancel₀ _ Complex.I_ne_zero,
    Complex.exp_log (neg_ne_zero.mpr ha),neg_neg]

private lemma prices_on (hl : 0 ≤ l) (R : ℝ) :
    ∃ (B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ x : ℂ, ‖x‖ ≤ R →
      drift l (spectral 1 x) ≤ B ∧ ranks l (spectral 1 x) ≤ k := by
  let q := fun z => past l (spectral 1 z) + future l (spectral 1 z)
  have hq : Continuous q := by
    have hp : Continuous (spectral 1) := by unfold spectral; fun_prop
    exact (continuous_const.mul ((Complex.continuous_im.comp hp).pow 2)).add
      (continuous_const.mul ((Complex.continuous_im.comp (hp.inv₀ (spectral_ne 1))).pow 2))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hq.continuousOn
  let S := max B 0
  refine ⟨S,⌈16*(1+S)⌉₊,le_max_right _ _,?_⟩
  intro x hx
  have hs : q x ≤ S := (le_abs_self (q x)).trans
    ((hB x (by rwa [mem_closedBall,dist_zero_right])).trans (le_max_left _ _))
  constructor
  · apply le_trans _ hs
    unfold q drift past future
    apply abs_le.mpr
    constructor <;> linarith only [mul_nonneg hl (sq_nonneg (spectral 1 x).im),
      mul_nonneg hl (sq_nonneg (spectral 1 x)⁻¹.im)]
  · unfold ranks
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (add_le_add_right hs 1) (by norm_num))

theorem Realized.angular_bound (hl : 0 ≤ l) (hg : ∀ᶠ n in atTop, Realized n l (g n))
    (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ z v : ℂ, ‖z‖ ≤ R → ‖v‖ ≤ R →
      ‖coordinates 1 (g n) (z,v)‖ ≤ M := by
  obtain ⟨B,k,hB,hp⟩ := prices_on hl R
  let A := 2*10^6*exp B*(k:ℝ)^(3/2:ℝ)
  refine ⟨A^2,sq_nonneg _,?_⟩
  filter_upwards [hg,eventually_ge_atTop (1:ℕ),
    eventually_ge_atTop ⌈10^18*(k:ℝ)^2⌉₊] with n hn h₀ h₁
  obtain ⟨Ω,mΩ,ν,hν,W,hW,he⟩ := hn
  have moment (z : ℂ) (hz : ‖z‖ ≤ R) :
      Integrable (fun y => ‖extreme (W (spectral 1 z) y)‖^2) ν ∧
      (∫ y, ‖extreme (W (spectral 1 z) y)‖^2 ∂ν) ≤ A^2 := by
    obtain ⟨hd,hr⟩ := hp z hz
    have hc : 10^18*(ranks l (spectral 1 z):ℝ)^2 ≤ n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hr) _) (by positivity)).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr h₁))
    obtain ⟨hi,hf⟩ := hW.second hl (spectral_ne _ _) hc
    refine ⟨hi,hf.trans (pow_le_pow_left₀ (by unfold momentBound; positivity) ?_ 2)⟩
    unfold A momentBound
    gcongr
  intro z v hz hv
  obtain ⟨hi,hz'⟩ := moment z hz
  obtain ⟨hj,hv'⟩ := moment v hv
  rw [coordinates,he _ _ (spectral_ne 1 z) (spectral_ne 1 v)]
  unfold kernelMean
  apply (norm_integral_le_of_norm_le ((hi.add hj).div_const 2)
    (Eventually.of_forall (fun _ => product_le _ _ h₀))).trans
  simp only [Pi.add_apply,integral_div,integral_add hi hj]
  linarith only [hz',hv']

end Kpz.Profile.UniformColour.Certificate.Square
