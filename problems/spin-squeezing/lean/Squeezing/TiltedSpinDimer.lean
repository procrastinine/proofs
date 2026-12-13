module

public import Squeezing.TiltedSpinDimerGap

@[expose] public section

/-!
# Squeezing from a polarized dimer Gibbs state

The singlet energy κ may have either sign. When its Boltzmann weight
is below three, a positive stationary radius exists exactly above the
susceptibility threshold. At that radius the selected state squeezes
under a twist with any rotationally invariant exchange, including
the exchange that defines the equilibrium pressure.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

namespace Dimer
variable {u d h x y κ : ℝ}

open Filter
open scoped Topology

theorem critical (hd : 0 < d) (hc : d < 4) (hu : 0 < u)
    (hm : 0 < m) (hs : response d (u*m) = m) : d+2 < u := by
  have hcap : m ≤ 1 := by linarith [response_lt hd (u*m)]
  have hh : Tendsto (slope d u) (𝓝[>] 0) (𝓝 (1/(d+2))) := by
    have ht := (response_limit hd).add
      (((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x => x) (𝓝[>] (0:ℝ))
        (𝓝 0)).pow 2).const_mul (gain d u))
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at ht
    exact ht.congr (fun _ => rfl)
  have hb : slope d u (u*m) ≤ 1/(d+2) := by
    apply ge_of_tendsto hh
    have ht := mul_pos hu hm
    have hgt : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    have he := mul_le_of_le_one_right hu.le hcap
    filter_upwards [hgt,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hy
    exact (slope_drop hd hc hu ⟨hx,hy.le.trans he⟩ ⟨ht,he⟩ hy).le
  have h₁ : 1/u < 1/(d+2) := by
    apply lt_of_lt_of_le _ hb
    rw [slope,hs,show m/(u*m) = 1/u by field_simp]
    exact lt_add_of_pos_right _ (mul_pos (gain_pos hd hc u) (by positivity))
  exact (one_div_lt_one_div hu (by positivity)).mp h₁

theorem unique (hd : 0 < d) (hc : d < 4) (hu : 0 < u)
    (hm : 0 < m) (hs : response d (u*m) = m)
    (hx : 0 < x) (he : response d (u*x) = x) : x = m := by
  have hsmall {t : ℝ} (ht : 0 < t) (ha : response d (u*t) = t) :
      u*t ∈ Set.Ioc 0 u ∧ slope d u (u*t) = 1/u + gain d u*(u*t)^2 := by
    refine ⟨⟨mul_pos hu ht,mul_le_of_le_one_right hu.le (by linarith [response_lt hd (u*t)])⟩,?_⟩
    rw [slope,ha,show t/(u*t) = 1/u by field_simp]
  obtain ⟨h₁,h₂⟩ := hsmall hm hs
  obtain ⟨h₃,h₄⟩ := hsmall hx he
  have h₅ := slope_drop hd hc hu
  have hg := gain_pos hd hc u
  rcases lt_trichotomy x m with h|h|h
  · have ht := h₅ h₃ h₁ (mul_lt_mul_of_pos_left h hu)
    rw [h₂,h₄] at ht
    exact False.elim (ht.not_ge (by gcongr))
  · exact h
  have ht := h₅ h₁ h₃ (mul_lt_mul_of_pos_left h hu)
  rw [h₂,h₄] at ht
  exact False.elim (ht.not_ge (by gcongr))

theorem stationary_iff (hd : 0 < d) (hc : d < 4) (hu : 0 < u) :
    (∃! m, 0 < m ∧ response d (u*m) = m) ↔ d+2 < u := by
  constructor
  · rintro ⟨m,⟨hm,hs⟩,_⟩
    exact critical hd hc hu hm hs
  intro ht
  obtain ⟨m,hm,hs⟩ := stationary hd ht
  exact ⟨m,⟨hm,hs⟩,fun _ hh => unique hd hc hu hm hs hh.1 hh.2⟩

variable {n : ℕ → ℕ} {L : ∀ i, Op (2*n i)} {t : ℕ → ℝ}

theorem growing (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => 2*n i) atTop atTop :=
  tendsto_atTop_mono (fun i => show n i ≤ 2*n i by omega) hn

theorem family (hn : Tendsto n atTop atTop) (hc : shift β κ < 4) (hu : 0 < β*J)
    (hm : 0 < m) (hs : response (shift β κ) (β*J*m) = m)
    (hl : ∀ᶠ i in atTop, Rotational (L i)) (ha : a ≠ 0) :
    Family (fun i => initial (bonds (n i) κ) β J m) (fun i => L i+ideal (2*n i) a)
      m (Real.tanh (β*J/2*m)) a (wordBound (β*J/2) m 0) (fun _ => 0) :=
  peak_family (K:=fun i => bonds (n i) κ) (growing hn)
    (Eventually.of_forall fun _ => ⟨rotational _ _,(gap _ hc hu hm hs).peak⟩) hl ha

theorem ordered (hn : Tendsto n atTop atTop) (hc : Real.exp (-β*κ) < 3)
    (hu : 3 + Real.exp (-β*κ) < β*J) (hl : ∀ᶠ i in atTop, Rotational (L i)) (ha : a ≠ 0) :
    ∃ m, 0 < m ∧ response (shift β κ) (β*J*m) = m ∧
      Family (fun i => initial (bonds (n i) κ) β J m) (fun i => L i+ideal (2*n i) a)
        m (Real.tanh (β*J/2*m)) a (wordBound (β*J/2) m 0) (fun _ => 0) := by
  obtain ⟨m,hm,hs⟩ := stationary (shift_pos β κ)
    (show shift β κ+2 < β*J by unfold shift; linarith)
  exact ⟨m,hm,hs,family hn (by unfold shift; linarith)
    (by linarith [Real.exp_pos (-β*κ)]) hm hs hl ha⟩

theorem equilibrium (hn : Tendsto n atTop atTop) (hc : shift β κ < 4) (hu : 0 < β*J)
    (hm : 0 < m) (hs : response (shift β κ) (β*J*m) = m) (ha : a ≠ 0) :
    Family (fun i => initial (bonds (n i) κ) β J m)
      (fun i => magnet (bonds (n i) κ) J a)
      m (Real.tanh (β*J/2*m)) a (wordBound (β*J/2) m 0) (fun _ => 0) := by
  simp only [magnet,reference,←add_assoc]
  exact family hn hc hu hm hs (Eventually.of_forall fun _ =>
    (rotational _ _).add (ProductEnergy.rotational _ _)) ha

theorem readout (hn : Tendsto n atTop atTop) (hc : Real.exp (-β*κ) < 3)
    (hu : 3 + Real.exp (-β*κ) < β*J) (ha : a ≠ 0) :
    ∃ m, 0 < m ∧ response (shift β κ) (β*J*m) = m ∧
      ∀ q > optimum m (Real.tanh (β*J/2*m)), ∀ᶠ i in atTop,
        Witness (output (initial (bonds (n i) κ) β J m) (magnet (bonds (n i) κ) J a)
          (clock a m (Real.tanh (β*J/2*m))*step (2*n i))) (q / ((2*n i:ℕ):ℝ)^(2/3:ℝ)) := by
  obtain ⟨m,hm,hs⟩ := stationary (shift_pos β κ)
    (show shift β κ+2 < β*J by unfold shift; linarith)
  have hh := equilibrium hn (by unfold shift; linarith : shift β κ < 4)
    (by linarith [Real.exp_pos (-β*κ)] : 0 < β*J) hm hs ha
  exact ⟨m,hm,hs,fun _ hq => hh.readout hq⟩

end Dimer

end Squeezing.TiltedSpin
