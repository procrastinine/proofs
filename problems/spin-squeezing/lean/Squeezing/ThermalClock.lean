module

public import Squeezing.AxialBand

@[expose] public section

/-!
# A thermal test of the time needed for scalable squeezing

For a family with nonzero total spin density and charge increments
between quadratic and quadratic-plus-quartic, the charge variance per
site tells whether there is a polarized readout in a growing window up
to order √N. Larger windows are treated by the dynamical criterion.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture Axial QuarticThermal Filter HybridGibbs
open scoped Topology

structure BandFamily (f : Family) where
  K : (k : ℕ) → Op (f.sites k)
  F : ℕ → ℝ → ℝ
  b : ℕ → ℝ
  M : ℝ
  invariant : ∀ k, Rotational (K k)
  increments : ∀ᶠ k in atTop, AxialBand (f.sites k) (F k) (b k) M
  hamiltonian : ∀ k, f.H k = K k + profile (f.sites k) (F k)

namespace BandFamily
variable {f : Family} {T β : ℕ → ℝ} {L c C p : ℝ}

def smooth (d : BandFamily f) : ProfileFamily f where
  K := d.K
  F := d.F
  b := d.b
  D := fun _ => 15*d.M
  invariant := d.invariant
  regular := d.increments.mono fun _ h => h.regular
  hamiltonian := d.hamiltonian

theorem nonneg (d : BandFamily f) : 0 ≤ d.M :=
  zero_le_one.trans d.increments.exists.choose_spec.bound

theorem clocks (d : BandFamily f) (hL : 0 ≤ L)
    (hT : ∀ᶠ k in atTop, T k ≤ L * f.sites k) :
    (gainWithin f T ↔ Tendsto (fun k => d.b k * T k) atTop atTop) ∧
    (polarizedGainWithin f T ↔ Tendsto (fun k => d.b k * T k) atTop atTop) := by
  have hm := d.nonneg
  have hr : 0 ≤ 15*d.M*L := by positivity
  have h : ∀ᶠ k in atTop, d.smooth.D k * T k ≤ 15*d.M*L * f.sites k := by
    filter_upwards [hT] with k hk
    rw [mul_assoc (15*d.M)]
    exact mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 15*d.M)
  exact ⟨d.smooth.gain_iff hr h,d.smooth.polarized_iff hr h⟩

/-- The charge fluctuations need no assumed order when the shear diverges. -/
theorem fast (d : BandFamily f) (hc : 0 < c)
    (hβ : ∀ᶠ k in atTop, c ≤ β k) (ht : Tendsto T atTop atTop)
    (h : Tendsto (fun k => d.b k * T k) atTop atTop) :
    Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) (β k) / ((f.sites k:ℝ)*T k))
      atTop (𝓝 0) :=
  window_vanish f d.K d.b β T d.F (d.increments.mono fun _ hk => hk.confining)
    d.invariant d.hamiltonian hc hβ ht h

theorem linear_bound (hL : 0 ≤ L)
    (hT : ∀ᶠ k in atTop, T k ≤ L*Real.sqrt (f.sites k)) :
    ∀ᶠ k in atTop, T k ≤ L*f.sites k := by
  filter_upwards [hT,f.growing.eventually (eventually_gt_atTop 0)] with k hk hn
  have h1 : 1 ≤ (f.sites k:ℝ) := by exact_mod_cast hn
  exact hk.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) hL)

/-- Planar order at a possibly size-dependent inverse temperature.
One may require polarization at every earlier time. -/
theorem planar_test (d : BandFamily f) (hc : 0 < c)
    (hβ : ∀ᶠ k in atTop, β k ∈ Set.Icc c C)
    (hp : 0 < p)
    (horder : ∀ᶠ k in atTop, p * (f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar (f.sites k)) (β k))
    (ht : Tendsto T atTop atTop) (hL : 0 ≤ L)
    (hT : ∀ᶠ k in atTop, T k ≤ L*Real.sqrt (f.sites k)) :
    let small := Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) (β k) /
      ((f.sites k:ℝ)*T k)) atTop (𝓝 0)
    (gainWithin f T ↔ small) ∧ (polarizedGainWithin f T ↔ small) := by
  have hs := linear_bound hL hT
  have hw := window_iff_of_growth f d.K d.b β T d.F d.nonneg
    ((d.increments.and (f.growing.eventually (eventually_gt_atTop 0))).mono
      fun _ h => h.1.growth h.2)
    (d.increments.mono fun _ h => h.confining)
    d.invariant d.hamiltonian (d.increments.mono fun _ h => h.nonneg)
    hp hc hβ horder ht hT
  have hx := d.clocks hL hs
  exact ⟨hx.1.trans hw.symm,hx.2.trans hw.symm⟩

/-- A fixed temperature version only assumes macroscopic *total* spin.
The smallness of charge fluctuations supplies the easy plane. -/
theorem correspondence (d : BandFamily f) {a : ℝ} (ha : 0 < a) (hm : macroscopic f a)
    (ht : Tendsto T atTop atTop) (hL : 0 ≤ L)
    (hT : ∀ᶠ k in atTop, T k ≤ L*Real.sqrt (f.sites k)) :
    let small := Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) a /
      ((f.sites k:ℝ)*T k)) atTop (𝓝 0)
    (gainWithin f T ↔ small) ∧ (polarizedGainWithin f T ↔ small) ∧
      (small → ordered f a) := by
  intro small
  have hlin := linear_bound hL hT
  have hn := f.growing.eventually (eventually_gt_atTop 0)
  have hpos := ht.eventually (eventually_gt_atTop 0)
  have horder (h : small) : ordered f a := by
    apply Quadratic.order_of_limit hm
    have hc := h.const_mul L
    rw [mul_zero] at hc
    refine squeeze_zero' ?_ ?_ hc
    · filter_upwards with k
      exact div_nonneg (ChargeTorque.axial_nonneg _ (f.hermitian k) _) (sq_nonneg _)
    · filter_upwards [hn,hpos,hlin] with k hnk htk hbk
      have hp : 0 < (f.sites k:ℝ) := by exact_mod_cast hnk
      rw [←mul_div_assoc]
      have hq := mul_le_mul_of_nonneg_left hbk (ChargeTorque.axial_nonneg _ (f.hermitian k) a)
      field_simp
      linarith only [hq]
  have hw (h : small) : polarizedGainWithin f T := by
    obtain ⟨p,hp,ho⟩ := (horder h).1
    exact (d.planar_test (β:=fun _ => a) ha (C:=a)
      (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩) hp ho ht hL hT).2.mpr h
  have hfast (h : gainWithin f T) : small :=
    d.fast (β:=fun _ => a) ha (Eventually.of_forall fun _ => le_rfl) ht
      ((d.clocks hL hlin).1.mp h)
  exact ⟨⟨hfast,fun h => (hw h).gain⟩,⟨fun h => hfast h.gain,hw⟩,horder⟩

end BandFamily
end Squeezing
