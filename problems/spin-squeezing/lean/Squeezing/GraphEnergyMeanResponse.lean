module

public import Squeezing.GraphEnergyMeanDiffuse

@[expose] public section

/-!
# Recovering energy and order from small pressure perturbations

Any sequence whose entropy plus coupling agrees with the optimum up
to a subextensive error has the same macroscopic observables in the
limits below. The estimate does not assume exact equilibrium.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter Layer.Thermal
open scoped Topology

variable {N : ℕ} {u v m a b d e c L q δ ε : ℝ} {P : Mat N}

theorem uniform_coupling (N : ℕ) (b e : ℝ) :
    coupling (uniform N) b e =
      ((b/N:ℝ):ℂ) • planar N + ((e/N:ℝ):ℂ) • ((jz N)^2) := by
  rw [coupling,V,component_scale,component_scale,component_scale,
    component_uniform,component_uniform,component_uniform,
    ←x_halfSpin,←y_halfSpin,←z_halfSpin,planar]
  push_cast
  module

theorem coupling_scale (P : Mat N) (u v t : ℝ) :
    coupling P (t*u) (t*v) = (t:ℂ) • coupling P u v := by
  rw [coupling,coupling,←V_scale,smul_smul,smul_smul]

theorem coupling_zero (P : Mat N) : coupling P 0 0 = 0 := by
  have h := coupling_scale P 0 0 0
  rw [zero_mul,Complex.ofReal_zero,zero_smul ℂ (coupling P 0 0)] at h
  exact h

theorem uniform_mean (ρ : Op N) (b e : ℝ) :
    mean ρ (coupling (uniform N) b e)/N =
      b*(mean ρ (planar N)/(N:ℝ)^2) + e*(mean ρ ((jz N)^2)/(N:ℝ)^2) := by
  rw [uniform_coupling,mean_add,mean_scale,mean_scale]
  ring

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {ρ : ∀ k, Op (n k)}

def Optimal (P : ∀ k, Mat (n k)) (ρ : ∀ k, Op (n k)) (u v m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ f : Density (ρ k),
    n k*(pressure u m-ε) ≤ f.entropy + mean (ρ k) (coupling (P k) u v)

theorem Optimal.density (h : Optimal P ρ u v m) :
    ∀ᶠ k in atTop, Density (ρ k) :=
  (h 1 one_pos).mono fun _ hk => hk.choose

theorem Optimal.probe (h : Optimal P ρ u v m) (g : Diffuse P c) (hs : Support u L q)
    (ha : 0 ≤ a) (hb : -a*c ≤ b) (hL : a+b ≤ L)
    (hd : 0 ≤ d) (he : -d*c ≤ e) (hL' : d+e ≤ L) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      (mean (ρ k) (coupling (P k) a d)-mean (ρ k) (coupling (P k) u v))/n k +
       mean (ρ k) (coupling (uniform (n k)) b e)/n k ≤ q - pressure u m + ε := by
  filter_upwards [h _ (half_pos hε),g.ceiling hs ha hb hL hd he hL' (half_pos hε),
    g.sizes.eventually (eventually_gt_atTop 0)] with k hl hu hn
  obtain ⟨f,hf⟩ := hl
  have hh := hu _ f
  rw [mean_add] at hh
  rw [←add_div,div_le_iff₀ hn]
  linarith only [hf,hh]

theorem Phase.response {x : ℕ → ℝ} (h : Phase u m) (hδ : 0 < δ)
    (hh : ∀ t : ℝ, |t| ≤ δ → ∀ q, Support u (u+t) q →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, t*x k ≤ q-pressure u m+ε) :
    Tendsto x atTop (𝓝 (m^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hp⟩ := h.perturb (show 0 < ε/3 by positivity)
  let t := min r δ
  have ht : 0 < t := lt_min hr hδ
  have he : 0 < t*(ε/3) := by positivity
  have h₁ : |t| ≤ δ := (abs_of_pos ht).trans_le (min_le_right _ _)
  have h₂ : |t| ≤ r := (abs_of_pos ht).trans_le (min_le_left _ _)
  filter_upwards [hh _ h₁ _ (hp t h₂) _ he,hh _ ((abs_neg t).trans_le h₁) _
    (hp (-t) ((abs_neg t).trans_le h₂)) _ he] with k hu hl
  rw [abs_of_pos ht] at hu
  rw [abs_neg,abs_of_pos ht] at hl
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hl,he]
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hu,he]

theorem neg_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : -x*y ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hy

namespace Optimal
variable (h : Optimal P ρ u v m) (g : Diffuse P c) (hp : Phase u m)
include h g hp

theorem planar_limit (hc : 0 < c) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (ρ k) (planar (n k))/(n k:ℝ)^2) atTop (𝓝 (m^2)) := by
  apply hp.response (lt_min (mul_pos hp.positive hc) (sub_pos.mpr hu))
  intro t ht q hs ε hε
  have ht₁ := (abs_le.mp ht).1
  have hx : -u*c ≤ t := by linarith only [ht₁,min_le_left (u*c) (u-v)]
  have hz : v+0 ≤ u+t := by linarith only [ht₁,min_le_right (u*c) (u-v)]
  filter_upwards [h.probe g hs hp.positive.le hx le_rfl hv
    (neg_product hv hc.le) hz hε] with k hk
  simpa only [sub_self,zero_div,zero_add,uniform_mean,zero_mul,add_zero] using hk

theorem charge_limit (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (ρ k) ((jz (n k))^2)/(n k:ℝ)^2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := sub_pos.mpr hu
  have hx : -u*c ≤ 0 := neg_product hp.positive.le g.nonneg
  have hz : -v*c ≤ u-v := (neg_product hv g.nonneg).trans ht.le
  filter_upwards [h.density,h.probe g hp.supports hp.positive.le hx (by linarith) hv
    hz (by linarith) (half_pos (mul_pos ht hε))] with k d hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg d.axial_nonneg (sq_nonneg _))]
  simp only [sub_self,zero_div,zero_add,uniform_mean,zero_mul] at hk
  apply lt_of_mul_lt_mul_left _ ht.le
  exact hk.trans_lt (half_lt_self (mul_pos ht hε))

theorem energy_limit (hv : 0 ≤ v) (hu : v ≤ u) :
    Tendsto (fun k => mean (ρ k) (coupling (P k) u v)/n k) atTop (𝓝 (u*m^2)) := by
  have hpos := hp.positive
  suffices hh : Tendsto (fun k => mean (ρ k) (coupling (P k) u v)/n k/u)
      atTop (𝓝 (m^2)) by
    simpa only [mul_div_cancel₀ _ hpos.ne'] using hh.const_mul u
  apply hp.response hpos
  intro t ht q hs ε hε
  let a := (u+t)/u
  have hn : 0 ≤ u+t := by linarith only [(abs_le.mp ht).1]
  have ha : 0 ≤ a := div_nonneg hn hpos.le
  have hd := mul_nonneg ha hv
  have hx : a*u = u+t := div_mul_cancel₀ _ hpos.ne'
  have hz : a*v ≤ a*u := mul_le_mul_of_nonneg_left hu ha
  filter_upwards [h.probe g hs (mul_nonneg ha hpos.le)
    (neg_product (mul_nonneg ha hpos.le) g.nonneg)
    (by linarith) hd (neg_product hd g.nonneg)
    (by linarith) hε,g.sizes.eventually (eventually_gt_atTop 0)] with k hk hn'
  rw [coupling_scale,mean_scale,coupling_zero,mean_zero,zero_div,add_zero] at hk
  apply le_trans _ hk
  apply le_of_eq
  unfold a
  field_simp
  ring

end Optimal

end Squeezing.GraphEnergy.MeanField
