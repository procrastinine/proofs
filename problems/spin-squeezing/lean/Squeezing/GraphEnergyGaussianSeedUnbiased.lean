module

public import Squeezing.GraphEnergyGaussianSeedNoDrift
public import Squeezing.GraphEnergyGaussianSeedObstruction
public import Squeezing.GraphEnergyGaussianSeedDecision

@[expose] public section

/-!
# The spectral criterion without exact transverse centering

A vanishing scaled mean charge is sufficient for necessity. The scaled
mean y spin already vanishes by thermal balance. Projecting tilted
witnesses to the laboratory plane therefore costs a vanishing error.
No reflection symmetry is needed.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}

theorem upper_response {A B C E f : ℕ → ℝ} {v : ℝ}
    (hv : 0 < v) (ha : Tendsto A atTop (𝓝 v)) (hb : Tendsto B atTop (𝓝 v))
    (hc : Tendsto (fun i => C i-v*f i) atTop (𝓝 0)) (he : Tendsto E atTop (𝓝 0))
    (hw : ∀ᶠ i in atTop, A i*C i-B i^2 ≤ (A i+C i)*E i) :
    Upper f 1 := by
  have hd := ha.sub he
  have hp : 0 < v - 0 := by simpa using hv
  have ht := ((hb.pow 2).add (ha.mul he)).div hd hp.ne'
  have hz : Tendsto (fun i => ((B i^2+A i*E i)/(A i-E i)-(C i-v*f i))/v)
      atTop (𝓝 1) := by
    convert (ht.sub hc).div_const v using 2
    field_simp
    ring
  intro ε hε
  filter_upwards [hw,hd.eventually_const_lt hp,hz.eventually_lt_const
    (lt_add_of_pos_right _ hε)] with i hi hi' hh
  apply le_trans _ hh.le
  rw [le_div_iff₀ hv,le_sub_iff_add_le,le_div_iff₀ hi']
  linarith only [hi]

theorem Reference.bias_limit (w : Reference s σ) (h : s.Order) (hz : Unbiased s)
    (hu : Window s.spacing u) :
    Tendsto (fun n => biasCost (Seed.measured s σ (duration s u) n) (slope s u n) (m/2))
      atTop (𝓝 0) := by
  have ht := (((w.mean_y h hu).pow 2).add
    (((w.measured (duration s u)).mean_z hz).pow 2)).div_const ((m/2)^2)
  norm_num at ht
  exact ht

theorem Reference.response_iff (w : Reference s σ) (h : s.Order) (hz : Unbiased s)
    (hu : Window s.spacing u) :
    Seed.Squeezes s σ (duration s u) ↔
      Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1) := by
  refine ⟨fun hg => ?_,w.witness h hu⟩
  obtain ⟨q,hq,hw⟩ := hg
  let ρ := Seed.measured s σ (duration s u)
  let E := fun n => obstruction (q n) (biasCost (ρ n) (slope s u n) (m/2))
  have he : Tendsto E atTop (𝓝 0) := by
    have hb := w.bias_limit h hz hu
    have ht := ((hq.abs.const_mul 8).mul (hb.const_add 1)).add (hb.const_mul 2)
    simp only [abs_zero,mul_zero,zero_mul,zero_add] at ht
    exact ht
  have v := w.measured (duration s u)
  have hr : Upper (fun n => s.experiments.response n (u n)) 1 := by
    apply upper_response (div_pos (mul_pos (by norm_num) s.suscept) s.temp)
      (v.second_limit h) (w.shear h hu) (w.response h hu) he
    filter_upwards [hw,(w.contrast h (duration_early hu)).eventually_const_lt
      (half_lt_self s.signal),(slope_small hu).eventually_lt_const zero_lt_one] with n hn hx hs
    exact obstruction_bound (s.sites n) (v.pos n) (v.trace n) (half_pos s.signal) hx.le
      (div_pos s.suscept (mul_pos s.signal (duration_pos hu n))) hs.le hn
  let b := fun n => (s.experiments.m n).frame
  rw [s.experiments.response_eq b hu] at hr ⊢
  exact ((s.experiments.ordered (s.static h) b).control.power_limit hu).mpr hr



theorem Reference.two_iff (w : Reference s σ) (h : s.Order) (hz : Unbiased s) :
    SomeTime s σ ↔ s.Two := by
  constructor
  · rintro ⟨v,⟨ht,he⟩,hs⟩
    obtain ⟨u,hu,hd⟩ := GraphEnergy.Gaussian.physical_window s ht he
    exact (s.two_iff h).mpr ⟨u,hu,(w.response_iff h hz hu).mp
      (hs.congr (hd.mono fun _ ha => ha.symm))⟩
  intro he
  obtain ⟨_,v,_,ht,he,_,hs⟩ := w.scalable h he
  exact ⟨v,⟨ht,he⟩,hs⟩

theorem Reference.all_iff (w : Reference s σ) (h : s.Order) (hz : Unbiased s)
    (b : ∀ n, (s.experiments.m n).Frame) :
    EveryTime s σ ↔ Low s.spacing (fun n => (s.experiments.spectrum b n).law) 1 := by
  rw [←s.experiments.full_motion_iff (s.static h) b]
  constructor
  · intro he u hu
    exact (w.response_iff h hz hu).mp (he _ ⟨duration_long hu,duration_early hu⟩)
  exact fun he _ ht => (w.physical h he ht.1 ht.2).1

theorem criterion (h : s.Order) (hz : Unbiased s) :
    Unsqueezed s (oriented s) ∧
      (SomeTime s (oriented s) ↔ s.Two) ∧
      ∀ b : ∀ n, (s.experiments.m n).Frame,
        (SomeTime s (oriented s) ↔ Line (fun n => (s.experiments.spectrum b n).law)) ∧
        (SomeTime s (oriented s) ↔ Tendsto
          (fun n => (s.experiments.spectrum b n).law.joint) atTop (𝓝 (jointNormal (β/χ)))) ∧
        (EveryTime s (oriented s) ↔ Low s.spacing (fun n =>
          (s.experiments.spectrum b n).law) 1) := by
  have w := reference h
  have hw := w.two_iff h hz
  exact ⟨w.unsqueezed h,hw,fun b =>
    ⟨hw.trans (s.line_two h b).symm,hw.trans (s.two_joint h b),w.all_iff h hz b⟩⟩

end Squeezing.Velocity.Pointer.Seed
