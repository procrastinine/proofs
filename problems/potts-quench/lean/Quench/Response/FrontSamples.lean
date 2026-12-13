module

public import Quench.Response.Spacetime

/-!
# A propagation front measured on the lattice

Two compact tests of the null coordinates make a legitimate spacelike test
in laboratory space and time. Its spacetime transform factorizes, so that
the Fourier estimate needed for sampling remains uniform in the energy.
The resulting error tends to zero for every spectrum of subquadratic mass.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ComplexConjugate ContDiff

namespace Quench

def nullProbe (γ : ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) :=
  f (z.1-(1+γ)*z.2) * g (z.1+(1-γ)*z.2)

variable {f g : ℝ → ℝ} {γ n : ℝ} {ν : Measure Lab}

theorem nullProbe_smooth (γ : ℝ) (hf : NullTest f) (hg : NullTest g) :
    ContDiff ℝ ∞ (nullProbe γ f g) := by
  have hf' := hf.smooth
  have hg' := hg.smooth
  unfold nullProbe
  fun_prop

theorem nullProbe_support (γ : ℝ) (hf : NullTest f) (hg : NullTest g) :
    HasCompactSupport (nullProbe γ f g) ∧
      tsupport (nullProbe γ f g) ⊆ {z | |z.2| < |z.1-γ*z.2|} := by
  let u := fun z : ℝ × ℝ => z.1-(1+γ)*z.2
  let v := fun z : ℝ × ℝ => z.1+(1-γ)*z.2
  let β := fun r : ℝ × ℝ => ((r.1+r.2+γ*(r.2-r.1))/2,(r.2-r.1)/2)
  have he (z) : β (u z,v z) = z := by
    unfold β u v
    ext <;> dsimp only <;> ring
  have hh : tsupport (nullProbe γ f g) ⊆ u ⁻¹' tsupport f ∩ v ⁻¹' tsupport g := by
    refine closure_minimal (fun z hz => ?_) (((isClosed_tsupport f).preimage
      (by unfold u; fun_prop)).inter ((isClosed_tsupport g).preimage (by unfold v; fun_prop)))
    have h : f (u z) * g (v z) ≠ 0 := hz
    exact ⟨subset_closure (left_ne_zero_of_mul h),subset_closure (right_ne_zero_of_mul h)⟩
  constructor
  · have hk := (hf.compact.isCompact.prod hg.compact.isCompact).image
      (show Continuous β by unfold β; fun_prop)
    exact hk.of_isClosed_subset (isClosed_tsupport _) fun z hz => ⟨(u z,v z),hh hz,he z⟩
  intro z hz
  have hu : 0 < u z := hf.positive (hh hz).1
  have hv : 0 < v z := hg.positive (hh hz).2
  unfold u at hu
  unfold v at hv
  exact lt_of_lt_of_le (abs_lt.mpr ⟨by linarith, by linarith⟩ :
    |z.2| < z.1-γ*z.2) (le_abs_self _)

theorem packet_factor_integrable (hf : NullTest f) (a : ℝ) :
    Integrable (fun X => wave a X * (f X : ℂ)) volume :=
  (hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact).ofReal.bdd_mul
    (wave_continuous _).aestronglyMeasurable (ae_of_all _ fun _ => (norm_wave _ _).le)

theorem spacetimePacket_null (γ : ℝ) (hf : NullTest f) (hg : NullTest g) (q : Lab) :
    spacetimePacket (nullProbe γ f g) q = (2:ℂ)⁻¹ * labPacket γ f g q := by
  let F := fun z : ℝ × ℝ => labWave q z.1 z.2 * ↑(nullProbe γ f g z)
  have hc := (nullProbe_smooth γ hf hg).continuous
  have hk := (nullProbe_support γ hf hg).1
  have hi : Integrable F volume :=
    ((show Continuous (fun z : ℝ × ℝ => labWave q z.1 z.2) by unfold labWave wave; fun_prop).mul
      (continuous_ofReal.comp hc)).integrable_of_hasCompactSupport
      (hk.comp_left (g := Complex.ofReal) ofReal_zero).mul_left
  have he : spacetimePacket (nullProbe γ f g) q = ∫ z, F z := by
    rw [Measure.volume_eq_prod, integral_prod F hi]
    simp only [spacetimePacket, packetC, timeSlice, F, labWave, mul_assoc, integral_const_mul]
  let G := fun z : ℝ × ℝ => F (z.1+γ*z.2,z.2)
  have hnull := null_integral (F := G) (c := 1)
    (packet_factor_integrable hg (-leftEnergy γ q)) (packet_factor_integrable hf (rightEnergy γ q))
    (by
      intro X T
      have e : wave q.1 (X + γ*T) * wave (-q.2) T =
          wave (-leftEnergy γ q) (X+T) * wave (rightEnergy γ q) (X-T) := by
        simp only [wave, ← Complex.exp_add, ← add_mul, ← ofReal_add]
        rw [show q.1 * (X + γ*T) + -q.2*T =
          -leftEnergy γ q * (X+T) + rightEnergy γ q * (X-T) by
            unfold leftEnergy rightEnergy; ring]
      simp only [G,F,labWave,nullProbe,e,
        show X+γ*T-(1+γ)*T = X-T by ring,show X+γ*T+(1-γ)*T = X+T by ring,ofReal_mul]
      ring)
  have hj : (∫ z, F z) = ∫ z, G z := by
    rw [Measure.volume_eq_prod, integral_prod_symm F hi, integral_prod_symm G hnull.1]
    apply integral_congr_ae
    exact ae_of_all _ fun T => (integral_add_right_eq_self (fun X => F (X,T)) (γ*T)).symm
  rw [he,hj,hnull.2,labPacket,packet,packet]
  ring

theorem nullProbe_error [IsFiniteMeasure ν] (hn : 0 < n)
    (hz : ∀ᵐ q ∂ν, |q.1| ≤ Real.pi*n) (hf : NullTest f) (hg : NullTest g)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ q, ‖labPacket γ f g q‖ ≤ C * spaceWeight q)
    (hγ : |γ| ≤ 1) :
    ‖sampledCorrelation ν n (nullProbe γ f g) - (2:ℂ)⁻¹ * ∫ q, labPacket γ f g q ∂ν‖ ≤
      C * aliasMass * ((n^2)⁻¹ * ν.real univ) := by
  have hi := (labPacket_controlled spaceWeight_labWeight hγ hf hg).integrable
    (spaceWeight_labWeight.integrable_finite ν)
  rw [← integral_const_mul]
  simp_rw [← spacetimePacket_null γ hf hg]
  refine sampledCorrelation_bound hn hz (nullProbe_smooth γ hf hg).continuous
    (nullProbe_support γ hf hg).1 hC (fun q => ?_) ?_
  · rw [spacetimePacket_null γ hf hg, norm_mul, norm_inv, norm_ofNat]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hb q)
  · exact (hi.const_mul (2:ℂ)⁻¹).congr
      (ae_of_all _ fun q => (spacetimePacket_null γ hf hg q).symm)

variable {ι : Type*} {l : Filter ι} {νs : ι → Measure Lab} {N : ι → ℝ}

def FrontSamples (νs : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι) (γ : ℝ) : Prop :=
  ∀ F : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    tsupport F ⊆ {z | |z.2| < |z.1-γ*z.2|} →
      Tendsto (fun i => sampledResponse (νs i) (N i) F) l (𝓝 0)

theorem FrontSamples.limitingFront [∀ i, IsFiniteMeasure (νs i)]
    (h : FrontSamples νs N l γ) (hn : SamplingScale νs N l) (hγ : |γ| ≤ 1) :
    LimitingFront νs l γ := by
  intro f g hf hg
  obtain ⟨C,hb⟩ := (labPacket_controlled spaceWeight_labWeight hγ hf hg).bound
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (hb (0,0))
    simpa [spaceWeight,softWeight] using h0
  let F := nullProbe γ f g
  let x := fun i => sampledCorrelation (νs i) (N i) F
  let y := fun i => ∫ q, labPacket γ f g q ∂(νs i)
  have hs := nullProbe_smooth γ hf hg
  obtain ⟨hk,hq⟩ := nullProbe_support γ hf hg
  have ht := h F hs hk hq
  have he : Tendsto (fun i => x i - (2:ℂ)⁻¹ * y i) l (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun i =>
      nullProbe_error (hn.pos i) (hn.zone i) hf hg hC hb hγ) ?_
    simpa only [mul_zero] using hn.growth.const_mul (C*aliasMass)
  have h' := (((ht.const_mul I).add he).sub ((continuous_conj.tendsto _).comp he)).const_mul (2:ℂ)
  simp only [mul_zero,add_zero,sub_zero,map_zero] at h'
  refine h'.congr' (.of_forall fun i => ?_)
  change 2 * (I * sampledResponse (νs i) (N i) F + (x i - (2:ℂ)⁻¹*y i) -
    conj (x i - (2:ℂ)⁻¹*y i)) = conj (y i) - y i
  rw [sampledResponse_eq (hn.pos i) hs.continuous hk, ← mul_assoc I, I_mul_I]
  simp only [map_sub,map_mul,map_inv₀,map_ofNat,F,x]
  ring

end Quench
end
