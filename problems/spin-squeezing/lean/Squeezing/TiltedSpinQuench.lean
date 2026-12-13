module

public import Squeezing.TiltedSpinLaw
public import Squeezing.ProductEnergyCollectiveQuench
public import Squeezing.MixedNoiseFiber

@[expose] public section

/-!
# Polarized quenches from tilted Gibbs states

The rotational part of the generator may differ arbitrarily from that
of the preparation. With a perturbation, uniform equilibrium moment
bounds and a pressure gap suffice for the same leading readout cost.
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

open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ H : ∀ i, Op (n i)} {B : ℕ → ℝ}
  {t r c w E : ℕ → ℝ} {v : ℝ}

open Parity

theorem Symmetric.add (h : Symmetric K) (g : Symmetric T) :
    Symmetric (K+T) := by
  refine ⟨h.hamiltonian.add g.hamiltonian,h.charge.add_left g.charge,?_⟩
  intro v
  rw [add_apply,add_apply,map_add,h.reflect,g.reflect]

theorem symmetric_rotational (h : Rotational K) : Symmetric K :=
  ⟨h.symmetric,h.z,rotational_reflection h⟩

theorem symmetric_ideal (N : ℕ) (a : ℝ) : Symmetric (ideal N a) :=
  ⟨ideal_symmetric N a,ideal_charge N a,ideal_reflection N a⟩

theorem symmetric_magnet (h : Rotational K) (J a : ℝ) : Symmetric (magnet K J a) := by
  rw [magnet,reference,←add_assoc]
  exact (symmetric_rotational (h.add (rotational N J))).add (symmetric_ideal N a)

theorem exact_translation (h : Rotational K) (hc : Commute K U) (a t : ℝ) :
    translate (K+ideal N a) U t = translate (ideal N a) U t := by
  have hi : Commute K (ideal N a) := (HybridQuench.commute_scalar (h.z.symm.pow_left 2) _).symm
  have he := translate_unchanged (t:=t) h.symmetric hc
  unfold translate at he ⊢
  rw [propagator_add hi,star_mul,←mul_assoc _ (propagator K t),
    mul_assoc _ (star (propagator K t)),mul_assoc _ (star (propagator K t)*U),he]

theorem exact_comparison (h : Rotational K) (σ : Op N) (a t : ℝ) :
    Comparison σ (K+ideal N a) a t 0 := by
  refine ⟨(symmetric_rotational h).add (symmetric_ideal _ _),?_,?_⟩
  · rw [exact_translation h h.x]
    simp [rms,Ward.prepared,mean,basisTrace]
  rw [exact_translation h h.y]
  simp [rms,Ward.prepared,mean,basisTrace]

theorem early_iff :
    Tendsto (fun i => ε (n i)*t i) atTop (𝓝 0) ↔
    Tendsto (fun i => t i / Real.sqrt (n i)) atTop (𝓝 0) := by
  simp only [ε,div_eq_mul_inv,mul_comm]

theorem Source.exact (d : Source ρ m p B) {L : ∀ i,Op (n i)}
    (h : ∀ᶠ i in atTop, Rotational (L i))
    (ha : a ≠ 0) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (n i)) atTop (𝓝 0)) :
    Regime ρ (fun i => L i+ideal (n i) a) m p a B t (fun _ => 0) := by
  refine ⟨d,ha,ht,early_iff.mpr he,?_,?_⟩
  · exact h.mono fun i hi => exact_comparison hi (ρ i) a (t i)
  simpa only [mul_zero,zero_div] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))

theorem peak {K L : ∀ i,Op (n i)} (hn : Tendsto n atTop atTop)
    (h : ∀ᶠ i in atTop, Rotational (K i) ∧ Peak (K i) β J m A)
    (hl : ∀ᶠ i in atTop, Rotational (L i))
    (ha : a ≠ 0) (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (n i)) atTop (𝓝 0)) :
    Regime (fun i => initial (K i) β J m) (fun i => L i+ideal (n i) a)
      m (Real.tanh (β*J/2*m)) a (wordBound (β*J/2) m A) t (fun _ => 0) :=
  (source_peak hn h).exact hl ha ht he

variable {δ l₀ M r₀ W : ℝ}

structure Perturbed (K T : Op N) (β J a m A δ l₀ M r₀ W : ℝ) : Prop where
  rotational : Rotational K
  gap : Gap K β J m A δ
  symmetry : Symmetric T
  moments : Moments K T β J a l₀ M r₀ W

theorem Perturbed.comparison (d : Perturbed K T β J a m A δ l₀ M r₀ W)
    (hN : 0 < N) (hv : 0 < β*a/2) (hβ : 0 ≤ β) (t : ℝ) :
    Comparison (initial K β J m) (magnet K J a+T) a t
      (Collective.cost β J a m A δ l₀ M r₀ W * |t|) := by
  have hh := Collective.quench hN d.rotational d.gap hv hβ
    d.symmetry.hamiltonian d.symmetry.charge d.moments t
  exact ⟨(symmetric_magnet d.rotational J a).add d.symmetry,hh.1,hh.2⟩

theorem quench {K T : ∀ i,Op (n i)} (hn : Tendsto n atTop atTop)
    (hv : 0 < β*a/2) (hβ : 0 ≤ β)
    (h : ∀ᶠ i in atTop, Perturbed (K i) (T i) β J a m A δ l₀ M r₀ W)
    (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (n i)) atTop (𝓝 0)) :
    Regime (fun i => initial (K i) β J m) (fun i => magnet (K i) J a+T i)
      m (Real.tanh (β*J/2*m)) a (wordBound (β*J/2) m A) t
        (fun i => Collective.cost β J a m A δ l₀ M r₀ W * |t i|) := by
  have d := source_peak (L:=K) hn (h.mono fun _ hi => ⟨hi.rotational,hi.gap.peak⟩)
  have ha : a ≠ 0 := by intro hz; rw [hz,mul_zero,zero_div] at hv; exact hv.false
  refine ⟨d,ha,ht,early_iff.mpr he,?_,constant_error d a ht (early_iff.mpr he)⟩
  filter_upwards [h,d.volume] with i hi hN
  exact hi.comparison hN hv hβ _

end Squeezing.TiltedSpin
