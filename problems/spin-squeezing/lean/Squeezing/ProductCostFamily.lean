module

public import Squeezing.ProductCostStability

@[expose] public section

/-!
# Optimal readouts in physical time

For a reference Hamiltonian containing aQ²/(2N), the shear at time t
is at/2. The best time depends on the initial polarization and on a.
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Mixed MixedNoise OAT CubicTime
open GraphCost (Sharp times best uniform compactness window_bound shear_early shear_top cubic_time)
open Filter
open scoped Topology

structure Family {n : ℕ → ℕ} (ρ : ∀ k, ℝ → Op (n k+2)) (p a : ℝ) (R : ℕ → ℝ) : Prop where
  size : Tendsto n atTop atTop
  positive : 0 < p
  coupling : a ≠ 0
  finite : ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t → Transfer (ρ k t) p (a*t/2) (R k)
  strength : Sharp n R

def clock (p a : ℝ) := 2*Optimal.angle p/|a|

variable {n : ℕ → ℕ} {ρ : ∀ k, ℝ → Op (n k+2)} {p a C : ℝ} {R t T : ℕ → ℝ}

theorem clock_pos (hp : 0 < p) (ha : a ≠ 0) : 0 < clock p a := by
  have := Optimal.angle_pos hp
  unfold clock
  positivity

theorem physical (n : ℕ) (hp : 0 < p) (ha : a ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    benchmark n p (a*t/2) = 4/(p^4*(a*t)^2) + (a*t)^4/(96*p^2*particles n^2) := by
  have hn := size_pos n
  rw [split _ hp (by positivity),div_pow (a*t/2),show Real.sqrt (particles n)^4 =
    particles n^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hn.le]]
  field_simp
  ring

namespace Family

variable (h : Family ρ p a R)
include h

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Family (n:=n ∘ φ) (fun k => ρ (φ k)) p a (R ∘ φ) :=
  ⟨h.size.comp hφ,h.positive,h.coupling,hφ.eventually h.finite,h.strength.comp hφ⟩

theorem sequence (ht : ∀ᶠ k in atTop, 0 ≤ t k) :
    Sequence (n:=n) (fun k => ρ k (t k)) p (fun k => a*t k/2) R :=
  ⟨h.size,h.positive,(h.finite.and ht).mono fun _ hk => hk.1 _ hk.2,h.strength⟩

theorem sample (ht : ∀ᶠ k in atTop, t k ∈ times (n k) C) :
    Sequence (n:=n) (fun k => ρ k (t k)) p (fun k => a*t k/2) R :=
  h.sequence (ht.mono fun _ hk => hk.1)

theorem signal (C : ℝ) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, magnetization (ρ k t) ≠ 0 := by
  apply uniform
  intro φ hφ t ht
  have hx : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  exact ((h.comp hφ).sample hx).signal_bounded (window_bound a hx)

theorem contrast (hT : Tendsto (fun k => T k/Real.sqrt (particles (n k))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 (T k), |magnetization (ρ k t)-p| < ε := by
  apply uniform
  intro φ hφ t ht
  have hx : Tendsto (fun k => t k/Real.sqrt (particles ((n ∘ φ) k))) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => div_nonneg (ht k).1 (Real.sqrt_nonneg _))
      (fun k => div_le_div_of_nonneg_right (ht k).2 (Real.sqrt_nonneg _)) (hT.comp hφ)
  have hp := ((h.comp hφ).sequence (t:=t) (Eventually.of_forall fun k => (ht k).1)).polarized
    (shear_early a hx)
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hp ε hε

/-- The Gaussian collapse envelope also holds uniformly on compact
intervals of t/√N. -/
theorem envelope (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C,
      |magnetization (ρ k t) - p*Real.exp (-(a*t/2/Real.sqrt (particles (n k)))^2/2)| < ε := by
  apply uniform
  intro φ hφ t ht
  have hx : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  apply compactness (window_bound a hx)
  intro ψ hψ K hK
  have hh := (((h.comp hφ).sample hx).comp hψ).contrast hK
  have hu := hh.sub (((((hK.pow 2).neg.div_const 2).rexp)).const_mul p)
  rw [sub_self] at hu
  simpa only [Real.dist_eq,sub_zero,Function.comp_apply] using Metric.tendsto_nhds.mp hu ε hε

theorem law (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun k => t k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Vanishing (fun k => ρ k (t k)) ∧
    Tendsto (fun k => cost (ρ k (t k))/benchmark (n k) p (a*t k/2)) atTop (𝓝 1) ∧
    Tendsto (fun k => trialCost (ρ k (t k))/benchmark (n k) p (a*t k/2)) atTop (𝓝 1) :=
  (h.sequence (ht.eventually (eventually_ge_atTop 0))).law (shear_early a he)
    (shear_top h.coupling ht)

theorem stability (C : ℝ) {q : ℝ} (hq : q < 1) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C,
      q * barrier p (a*t/2/scale (n k)) ≤ scale (n k)^2 * cost (ρ k t) := by
  apply uniform
  intro φ hφ t ht
  have hx : ∀ᶠ k in atTop, t k ∈ times ((n ∘ φ) k) C := Eventually.of_forall ht
  exact ((h.comp hφ).sample hx).stability (window_bound a hx) hq

theorem at_clock :
    Tendsto (fun k => scale (n k)^2 * cost (ρ k (clock p a*scale (n k)))) atTop
      (𝓝 (Optimal.minimum p)) ∧
    Tendsto (fun k => scale (n k)^2 * trialCost (ρ k (clock p a*scale (n k)))) atTop
      (𝓝 (Optimal.minimum p)) := by
  have hp := clock_pos h.positive h.coupling
  have ht := h.sequence (t:=fun k => clock p a*scale (n k)) (Eventually.of_forall fun _ =>
    (mul_pos hp (scale_positive _)).le)
  have hh := ht.cubic (div_ne_zero (mul_ne_zero h.coupling hp.ne') (by norm_num))
    (cubic_time n a (clock p a))
  have he : |a*clock p a/2| = Optimal.angle p := by
    have := h.coupling
    rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_of_pos hp,clock]
    field_simp
  rwa [←coefficient_abs,he] at hh

theorem readout {q : ℝ} (hq : Optimal.minimum p < q) :
    ∀ᶠ k in atTop, Witness (ρ k (clock p a * scale (n k))) (q/scale (n k)^2) := by
  have hp := clock_pos h.positive h.coupling
  have ht := h.sequence (t:=fun k => clock p a*scale (n k)) (Eventually.of_forall fun _ =>
    (mul_pos hp (scale_positive _)).le)
  have hs := ht.signal (GraphCost.cubic_early h.size (cubic_time n a (clock p a)))
  filter_upwards [ht.centered,hs,h.at_clock.2.eventually_lt_const hq] with k hk hu hv
  exact (hk.trial hu).mono ((le_div_iff₀' (sq_pos_of_pos (scale_positive _))).mpr hv.le)

end Family
end Squeezing.ProductCost
