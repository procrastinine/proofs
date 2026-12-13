module

public import Squeezing.GraphEnergyGaussianRotorOrder

@[expose] public section

/-!
# The response in physical time

A unit charge step carried by the observable produces a thermal
displacement with slope a/β after squaring and multiplying by volume.
The velocity criterion is strong enough for any positive times small
compared with the square root of volume, including fixed times.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {n : ℕ → ℕ} {W : ∀ i, Magnet (n i)} {b t : ℕ → ℝ}
  {β a r C K : ℝ} {k : ℕ}

theorem positive_parameters (hn : Tendsto n atTop atTop) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) :
    ∃ (f : ℕ → ℝ) (d : Scale), (∀ i, 0 < f i) ∧ (∀ᶠ i in atTop, b i = f i) ∧
      ∀ᶠ i in atTop, step (n i) = d.step i := by
  let f := fun i => if 0 < b i then b i else β
  let δ := fun i => if 0 < n i then step (n i) else 1
  have hf : ∀ i, 0 < f i := fun i => by unfold f; split <;> assumption
  have hd : ∀ i, 0 < δ i := fun i => by
    unfold δ
    split
    · exact step_pos (by assumption)
    exact zero_lt_one
  have h₁ : ∀ᶠ i in atTop, b i = f i :=
    (hb.eventually_const_lt hβ).mono fun _ hi => (ite_eq_left hi).symm
  have h₂ : ∀ᶠ i in atTop, step (n i) = δ i :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ hi => (ite_eq_left hi).symm
  let d : Scale := ⟨δ,hd,(step_tendsto hn).congr' h₂⟩
  exact ⟨f,d,hf,h₁,h₂⟩

theorem physical_response (hn : Tendsto n atTop atTop) (hβ : 0 < β) (ha : 0 < a)
    (hb : Tendsto b atTop (𝓝 β))
    (hl : ∀ᶠ i in atTop, Average (W i).A k C (n i) ∧
      Average (star (W i).A) k C (n i) ∧ Expansion (W i).H k K (K*n i))
    (hx : Tendsto (fun i => (W i).radial (b i)) atTop (𝓝 0))
    (hq : Tendsto (fun i => gibbs (W i).H ((W i).Q^2) (b i)/n i) atTop (𝓝 (1/(β*a))))
    (he : Tendsto (fun i => prepared (base (W i).H (b i)) (driftError (W i) a) /
      step (n i)) atTop (𝓝 0)) (ht : ∀ᶠ i in atTop, 0 < t i)
    (hu : Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => (n i:ℝ)*(W i).travel (b i) (t i)/t i^2) atTop (𝓝 (a/β)) := by
  obtain ⟨f,d,hf,h₁,h₂⟩ := positive_parameters hn hβ hb
  have hd₂ : ∀ᶠ i in atTop, d.step i^2 = (n i:ℝ)⁻¹ :=
    h₂.mono fun i hi => (congrArg (·^2) hi.symm).trans (step_sq _)
  have hr := mul_pos hβ ha
  let u := fun i => t i*d.step i*(β*a)/f i
  have hp : ∀ᶠ i in atTop, 0 < u i :=
    ht.mono fun i hi => div_pos (mul_pos (mul_pos hi (d.pos i)) hr) (hf i)
  have hf' := hb.congr' h₁
  have hu' : Tendsto u atTop (𝓝 0) := by
    have hh := (hu.mul_const (β*a)).div hf' hβ.ne'
    rw [zero_mul,zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [h₂] with i hi
    simp only [u,Pi.div_apply,←hi,step,div_eq_mul_inv]
  have h := early_response (fun i => (W i).frame) hβ hr hf hf' hd₂ rfl hl
    (hx.congr' (h₁.mono fun _ hi => by rw [hi]))
    (hq.congr' (h₁.mono fun _ hi => by rw [hi]))
    (he.congr' ((h₁.and h₂).mono fun _ hi => by rw [hi.1,hi.2])) hu' hp
  have hv := (h.const_mul (β*a)).div (hf'.pow 2) (by positivity)
  rw [show β*a*1/β^2 = a/β by field_simp] at hv
  refine hv.congr' ?_
  filter_upwards [h₁,hd₂,ht] with i hi hh hti
  have he' := d.pos i
  have hb' := hf i
  change β*a*(β*a*(W i).travel (f i) (u i*(f i/(β*a*d.step i)))/u i^2) / f i^2 = _
  rw [hi,show u i*(f i/(β*a*d.step i)) = t i by unfold u;field_simp]
  unfold u
  rw [div_pow (t i*d.step i*(β*a)),mul_pow (t i*d.step i),mul_pow (t i),hh]
  field_simp

end Squeezing.GraphEnergy.Gaussian
