module

public import Squeezing.GraphEnergyGaussianRotorSpectrum

@[expose] public section

/-!
# A microscopic criterion for every early observation time

Locality gives a bound on the two orientations of the thermal velocity
and on the row asymmetry. Combined with the static susceptibility and
the concentration of the raising amplitude, these estimates apply to
temperature sequences converging to any positive inverse temperature.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {n : ℕ → ℕ} {W : ∀ i, Magnet (n i)} {d : Scale} {b : ℕ → ℝ}
  {β a r C K : ℝ} {k : ℕ}

theorem thermal_order (F : ∀ i, (W i).Frame) (hβ : 0 < β) (hr : 0 < r)
    (hp : ∀ i, 0 < b i) (hb : Tendsto b atTop (𝓝 β))
    (hd : ∀ᶠ i in atTop, d.step i^2 = (n i:ℝ)⁻¹)
    (hl : ∀ᶠ i in atTop, Average (W i).A k C (n i) ∧
      Average (star (W i).A) k C (n i) ∧ Expansion (W i).H k K (K*n i))
    (hx : Tendsto (fun i => (W i).radial (b i)) atTop (𝓝 0))
    (hq : Tendsto (fun i => gibbs (W i).H ((W i).Q^2) (b i)/n i) atTop (𝓝 (1/r))) :
    Ordered d (fun i => (F i).data (hp i) hr (d.pos i)) := by
  let g := fun i => (F i).data (hp i) hr (d.pos i)
  constructor
  · have ht := hx.sqrt
    rw [Real.sqrt_zero] at ht
    exact squeeze_zero (fun i => Finset.sum_nonneg fun j _ => mul_nonneg ((g i).prob j)
        (abs_nonneg _)) (fun i => Real.le_sqrt_of_sq_le ((F i).defect (hp i) hr (d.pos i))) ht
  · have ht := d.small.const_mul (2*k*C*C)
    rw [mul_zero] at ht
    apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (Finset.sum_nonneg
      fun j _ => mul_nonneg ((g i).prob j) (abs_nonneg _)) (d.pos i).le) _ ht
    filter_upwards [hd,hl] with i hi hh
    rw [div_le_iff₀ (d.pos i),mul_assoc,←sq,hi,←div_eq_mul_inv]
    exact ((F i).asymmetry (hp i) hr (d.pos i)).trans (hh.2.1.small hh.1)
  · have ht := hq.const_mul r
    rw [mul_one_div,div_self hr.ne'] at ht
    refine ht.congr' ?_
    filter_upwards [hd] with i hi
    rw [(F i).moment,hi,inv_mul_eq_div]
  let limit := fun x => (x/r)^2 * Magnet.speedLimit k K C x
  have hcont : ContinuousAt limit β := by
    unfold limit Magnet.speedLimit
    fun_prop (disch := positivity)
  have hn := (hcont.tendsto.comp hb).eventually_lt_const
    (show limit β < |limit β| + 1 from (le_abs_self _).trans_lt (lt_add_one _))
  refine ⟨|limit β|+1,by positivity,?_⟩
  filter_upwards [hl,hd,hn] with i hi hh hk
  rw [(F i).gaps]
  apply (mul_le_mul_of_nonneg_left
    ((W i).local_speed hi.1 hi.2.1 hi.2.2 (hp i)) (sq_nonneg _)).trans
  apply le_trans _ hk.le
  have he := d.pos i
  change _ ≤ limit (b i)
  rw [div_eq_mul_inv (Magnet.speedLimit _ _ _ _),←hh]
  unfold limit
  exact le_of_eq (by field_simp)

theorem early_response (F : ∀ i, (W i).Frame) (hβ : 0 < β) (hr : 0 < r)
    (hp : ∀ i, 0 < b i) (hb : Tendsto b atTop (𝓝 β))
    (hd : ∀ᶠ i in atTop, d.step i^2 = (n i:ℝ)⁻¹) (ha : r = β*a)
    (hl : ∀ᶠ i in atTop, Average (W i).A k C (n i) ∧
      Average (star (W i).A) k C (n i) ∧ Expansion (W i).H k K (K*n i))
    (hx : Tendsto (fun i => (W i).radial (b i)) atTop (𝓝 0))
    (hq : Tendsto (fun i => gibbs (W i).H ((W i).Q^2) (b i)/n i) atTop (𝓝 (1/r)))
    (he : Tendsto (fun i => prepared (base (W i).H (b i)) (driftError (W i) a) /
      d.step i) atTop (𝓝 0)) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hu' : ∀ᶠ i in atTop, 0 < u i) :
    Tendsto (fun i => r*(W i).travel (b i) (u i*(b i/(r*d.step i))) / u i^2)
      atTop (𝓝 1) := by
  have h := thermal_order F hβ hr hp hb hd hl hx hq
  have ht := power_limit F hr hp hb hd ha (hl.mono fun _ hi => Expansion.norm hi.1) h he hu
    (hu'.mono fun _ hi => hi.le)
  exact ht.congr' (hu'.mono fun i hi => (F i).power (hp i) hr (d.pos i) hi)

end Squeezing.GraphEnergy.Gaussian
