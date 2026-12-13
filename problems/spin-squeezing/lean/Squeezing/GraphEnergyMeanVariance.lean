module

public import Squeezing.GraphEnergyMeanCutPressure

@[expose] public section

/-!
# Concentration from differentiability of the pressure

Two small tilts of the Casimir are enough. In the negative tilt one
may discard the negative charge square, which keeps the comparison
valid even for an XY interaction with no longitudinal coupling.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter GraphDynamics GraphSpin Layer.Thermal
open scoped Topology
variable {N : ℕ} {G ρ : Op N} {P : Mat N} {u v m c t e q K δ : ℝ}

theorem Capped.spin_tilt (h : Capped (G+coupling (uniform N) t e) (q+N*t*m^2))
    (hte : t ≤ e) (hn : 0 < N) :
    Capped (G+((t/N:ℝ):ℂ) • spinError N m) q := by
  intro σ d
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hs := h σ d
  have hc : casimir N = planar N + (jz N)^2 := rfl
  rw [uniform_coupling,mean_add,mean_add,mean_scale,mean_scale] at hs
  rw [mean_add,mean_scale,spinError,hc,mean_sub,mean_add,mean_scale,mean_one d.trace,
    mul_one,mul_sub,mul_add,show t/N*((N:ℝ)^2*m^2)=N*t*m^2 by field_simp]
  linarith only [hs,mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hte hN.le)
    d.axial_nonneg]

theorem component_bound (h : Regular P c) (hc : 0 ≤ c) {a : Single} (ha : Axis a) (u : ℝ) :
    ‖component a (u • P)‖ ≤ N*(|u|/4) := by
  rw [component]
  apply (norm_sum_le _ _).trans
  have hh (i : Fin N) :
      ‖∑ j, (((u • P) i j:ℝ):ℂ) • (site a i * site a j)‖ ≤ |u|/4 := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun j _ => bond_norm ha i j ((u • P) i j)).trans
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (h.nonneg hc _ _),
      ←Finset.sum_div,←Finset.mul_sum,h.rows,mul_one]
    exact le_rfl
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

def localNorm (u v : ℝ) := |u|/4+|u|/4+|v|/4

theorem coupling_bound (h : Regular P c) (hc : 0 ≤ c) (u v : ℝ) :
    ‖coupling P u v‖ ≤ N*localNorm u v := by
  rw [coupling,V,localNorm,mul_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (component_bound h hc x_axis u) (component_bound h hc y_axis u)))
    (component_bound h hc z_axis v))

theorem spin_variance_bound (d : Density ρ) (hg : G.toLinearMap.IsSymmetric)
    (hb : Band 2 G) (hn : 0 < N) (hm₀ : 0 ≤ m) (hm₁ : m < 1/2)
    (ht : 0 < t) (hs : ‖G‖ ≤ N*K)
    (hp : Capped (G+((t/N:ℝ):ℂ) • spinError N m) q)
    (hm : Capped (G+((-t/N:ℝ):ℂ) • spinError N m) q)
    (hq : q ≤ d.entropy + mean ρ G + N*t*δ) :
    mean ρ ((spinError N m)^2)/(N:ℝ)^4 ≤ δ + (Real.log 2+5*K)/(N*t) := by
  rw [neg_div] at hm
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hx := mul_le_mul_of_nonneg_left (pressure_variance d hg hb hn hm₀ hm₁ hp hm) hN.le
  rw [←mul_assoc,←mul_assoc,mul_comm (N:ℝ) (2:ℝ),mul_assoc (2:ℝ) (N:ℝ) (t/N),
    mul_div_cancel₀ _ hN.ne'] at hx
  field_simp
  linarith only [hx,mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*(N:ℝ)^3),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 10*(N:ℝ)^2)]

theorem spin_variance_pos (d : Density ρ) (m : ℝ) : 0 ≤ mean ρ ((spinError N m)^2) := by
  rw [d.diagonal]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (d.p_nonneg i) ?_
  rw [expval,sq,mul_apply_eq_comp,←(spinError_symm N m).apply_clm,Ward.norm_square]
  exact sq_nonneg _

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {σ : ∀ k, Op (n k)}

theorem Optimal.spin_concentration (h : Optimal P σ u v m) (g : Diffuse P c)
    (hm : Phase u m) (hc : 0 < c) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) ((spinError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := hm.perturb (show 0 < ε/4 by positivity)
  let t := min δ (min (u*c) (u-v))
  have ht : 0 < t := lt_min hδ (lt_min (mul_pos hm.positive hc) (sub_pos.mpr hu))
  have h₁ : t ≤ δ := min_le_left _ _
  have h₂ : t ≤ u*c := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : t ≤ u-v := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ := hs t (by rwa [abs_of_pos ht])
  have h₅ := hs (-t) (by rwa [abs_neg,abs_of_pos ht])
  rw [abs_of_pos ht] at h₄
  rw [abs_neg,abs_of_pos ht] at h₅
  have he : 0 < t*ε/8 := by positivity
  have hv' := neg_product hv hc.le
  have hcap := g.ceiling h₄ hm.positive.le (by linarith only [h₂,ht])
    le_rfl hv (hv'.trans ht.le) (by linarith only [hu]) he
  have hcap' := g.ceiling h₅ hm.positive.le (by linarith only [h₂])
    le_rfl hv hv' (by linarith only [h₃]) he
  have small := g.sizes.const_div_atTop ((Real.log 2+5*localNorm u v)/t)
  filter_upwards [hcap,hcap',g.regular,g.growing.eventually (eventually_gt_atTop 0),
    h _ he,small.eventually_lt_const (half_pos hε)] with k hp hn hk hN hd hK
  obtain ⟨d,hd⟩ := hd
  let q := (n k:ℝ)*(pressure u m + t*(ε/4) + t*ε/8)
  rw [show (n k:ℝ)*(pressure u m+t*m^2+t*(ε/4)+t*ε/8) =
    q+n k*t*m^2 by unfold q; ring] at hp
  rw [show (n k:ℝ)*(pressure u m+ -t*m^2+t*(ε/4)+t*ε/8) =
    q+n k*(-t)*m^2 by unfold q; ring] at hn
  have hh := spin_variance_bound (G:=coupling (P k) u v) d (V_symmetric _ _ _) (V_band _ _ _) hN
    hm.bounds.1 hm.bounds.2 ht (coupling_bound hk le_rfl u v)
    (hp.spin_tilt le_rfl hN) (hn.spin_tilt (neg_nonpos.mpr ht.le) hN)
    (δ:=ε/2) (by unfold q; linarith only [hd])
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (spin_variance_pos d m) (by positivity))]
  rw [show (Real.log 2+5*localNorm u v)/t/n k =
    (Real.log 2+5*localNorm u v)/(n k*t) by ring] at hK
  apply hh.trans_lt
  linarith only [hK]

end Squeezing.GraphEnergy.MeanField
