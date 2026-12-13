module

public import Squeezing.TiltedSpinCubic

@[expose] public section

/-!
# Stability under growing perturbations

A single bound on the action of the perturbation holds at every time.
If its coefficient grows more slowly than the sixth root of the
volume, it leaves the leading detector law unchanged.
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

theorem curvature_eq (N : ℕ) (a m t : ℝ) :
    curvature N a m t = m*a^3/6 * (t / step N)^3 := by
  rw [curvature,phase,eps_sq,div_pow,step_cube,div_eq_mul_inv (t^3),mul_comm _ (t^3)]

theorem width_time (hv : 0 < v) {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    |(|x|/width v (u*x^3))| ≤ (Real.sqrt v)⁻¹ + (Real.sqrt (6*v^3))⁻¹ / |u| := by
  have hw := width_pos hv (u*x^3)
  rw [abs_div,abs_abs,abs_of_pos hw]
  rcases le_total |x| 1 with hx | hx
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hi := inv_width hv (u*x^3)
    rw [abs_of_pos (inv_pos.mpr hw)] at hi
    exact (div_le_div_of_nonneg_right hx hw.le).trans (by rwa [one_div])
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [le_div_iff₀ (abs_pos.mpr hu)]
  have hr := ratio_width hv (u*x^3)
  rw [abs_div,abs_mul,abs_pow,abs_of_pos hw] at hr
  refine le_trans ?_ hr
  rw [div_mul_eq_mul_div,mul_comm |x|]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by simpa using
      (pow_le_pow_right₀ hx (by decide : (1:ℕ) ≤ 3))) (abs_nonneg _)) hw.le

structure Family {n : ℕ → ℕ} (ρ H : ∀ i,Op (n i)) (m p a : ℝ) (B R : ℕ → ℝ) : Prop
    extends Source ρ m p B where
  twist : a ≠ 0
  action : ∀ᶠ i in atTop, ∀ t : ℝ, Comparison (ρ i) (H i) a t (R i*|t|)
  strength : Tendsto (fun i => R i/Real.sqrt (step (n i))) atTop (𝓝 0)

variable {R : ℕ → ℝ}

namespace Family

variable (g : Family ρ H m p a B R)
include g

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Family (n:=n ∘ φ) (fun i => ρ (φ i)) (fun i => H (φ i)) m p a B (R ∘ φ) :=
  ⟨⟨g.size.comp hφ,hφ.eventually g.state⟩,g.twist,hφ.eventually g.action,g.strength.comp hφ⟩

theorem relative (t : ℕ → ℝ) :
    Tendsto (fun i => ε (n i)*(R i*|t i|)/scale (n i) a m p (t i)) atTop (𝓝 0) := by
  have hm := g.m_pos
  have ha := g.twist
  have hu : m*a^3/6 ≠ 0 := by positivity
  have hh := bounded_product_zero g.strength (y:=fun i =>
      |t i / step (n i)|/width (variance m p) (m*a^3/6 * (t i / step (n i))^3))
    (fun i => width_time g.v_pos hu _)
  refine hh.congr' ?_
  filter_upwards [g.volume] with i hi
  rw [scale,curvature_eq,ε,←step_root,abs_div,abs_of_pos (step_pos hi)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem regime (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 0)) :
    Regime ρ H m p a B t (fun i => R i*|t i|) :=
  ⟨g.toSource,g.twist,ht,early_iff.mpr he,g.action.mono fun i h => h (t i),g.relative t⟩

theorem at_clock :
    Regime ρ H m p a B (fun i => clock a m p * step (n i))
      (fun i => R i * |clock a m p * step (n i)|) := by
  have ht := cubic_fixed g.size (clock a m p)
  exact g.regime (cubic_late g.size (clock_pos g.m_pos g.p_pos g.twist) ht)
    (cubic_early g.size ht)

end Family

theorem Source.exact_family (d : Source ρ m p B) {L : ∀ i,Op (n i)}
    (h : ∀ᶠ i in atTop, Rotational (L i)) (ha : a ≠ 0) :
    Family ρ (fun i => L i+ideal (n i) a) m p a B (fun _ => 0) := by
  refine ⟨d,ha,?_,?_⟩
  · filter_upwards [h] with i hi t
    rw [zero_mul]
    exact exact_comparison hi (ρ i) a t
  simp only [zero_div]
  exact tendsto_const_nhds

theorem peak_family {K L : ∀ i,Op (n i)} (hn : Tendsto n atTop atTop)
    (h : ∀ᶠ i in atTop, Rotational (K i) ∧ Peak (K i) β J m A)
    (hl : ∀ᶠ i in atTop, Rotational (L i)) (ha : a ≠ 0) :
    Family (fun i => initial (K i) β J m) (fun i => L i+ideal (n i) a)
      m (Real.tanh (β*J/2*m)) a (wordBound (β*J/2) m A) (fun _ => 0) :=
  (source_peak hn h).exact_family hl ha

theorem perturbed_family {K T : ∀ i,Op (n i)} {δ l₀ M r₀ W : ℝ}
    (hn : Tendsto n atTop atTop) (hv : 0 < β*a/2) (hβ : 0 ≤ β)
    (h : ∀ᶠ i in atTop, Perturbed (K i) (T i) β J a m A δ l₀ M r₀ W) :
    Family (fun i => initial (K i) β J m) (fun i => magnet (K i) J a+T i)
      m (Real.tanh (β*J/2*m)) a (wordBound (β*J/2) m A)
        (fun _ => Collective.cost β J a m A δ l₀ M r₀ W) := by
  have d := source_peak (L:=K) hn (h.mono fun _ hi => ⟨hi.rotational,hi.gap.peak⟩)
  have ha : a ≠ 0 := by intro hz; rw [hz,mul_zero,zero_div] at hv; exact hv.false
  refine ⟨d,ha,?_,tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (step_top hn))⟩
  filter_upwards [h,d.volume] with i hi hN
  exact hi.comparison hN hv hβ

end Squeezing.TiltedSpin
