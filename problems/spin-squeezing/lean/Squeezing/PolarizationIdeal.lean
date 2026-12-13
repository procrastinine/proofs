module

public import Squeezing.PolarizationScales

@[expose] public section

/-!
# Uniform determinant estimate for a moving initial polarization
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K C a : ℝ}

theorem determinant_split (m : ℕ) (b x : ℝ) :
    determinant m b x = 1-b^2 + b^2*determinant m 1 x := by
  unfold determinant Mixed.excess Mixed.shear
  ring

theorem convex_error {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (m : ℕ) (t : ℝ) :
    |determinant m b (t/particles m)/(1+Diffusive.cubic m b t)-1| ≤
      |determinant m 1 (t/particles m)/(1+Diffusive.cubic m 1 t)-1| := by
  have hr := Diffusive.cubic_nonneg m b t
  have ht := Diffusive.cubic_nonneg m 1 t
  have hv : Diffusive.cubic m b t = b^2 * Diffusive.cubic m 1 t := by
    unfold Diffusive.cubic
    ring
  rw [div_sub_one (by positivity),div_sub_one (by positivity),abs_div,abs_div,
    abs_of_pos (by positivity : 0 < 1+Diffusive.cubic m b t),
    abs_of_pos (by positivity : 0 < 1+Diffusive.cubic m 1 t),
    div_le_div_iff₀ (by positivity) (by positivity),determinant_split m b,hv,
    show 1-b^2 + b^2*determinant m 1 (t/particles m) - (1+b^2*Diffusive.cubic m 1 t) =
      b^2*(determinant m 1 (t/particles m)-(1+Diffusive.cubic m 1 t)) by ring,
    abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (b^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith only [hb,hb']

theorem ideal_early (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ k in atTop, 0 ≤ p k ∧ p k ≤ 1)
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    Tendsto (fun k => determinant (n k) (p k) (s k/particles (n k))/
      (1+Diffusive.cubic (n k) (p k) (s k))) atTop (𝓝 1) :=
  relative_limit (Diffusive.early_determinant hn ht 1)
    (hp.mono fun _ hk => convex_error hk.1 hk.2 _ _)

theorem normalization {b : ℝ} (hb : 0 < b) (m : ℕ) (t : ℝ) :
    determinant m b (t/particles m) / weight (coordinate m b t) =
      (((radius m b)⁻¹)^6 - 1/particles m + determinant m 1 (t/particles m)/particles m) /
        (((radius m b)⁻¹)^6+(t/Real.sqrt (particles m))^6/6) := by
  have hn := size_pos m
  have he : (radius m b)⁻¹^6 = 1/(b^2*particles m) := by
    rw [inv_pow,show 6=3*2 by rfl,pow_mul,rad_cube _ hb.le,mul_pow,Real.sq_sqrt hn.le,one_div]
  rw [he,weight_eq _ hb.le,Diffusive.cubic,determinant_split m b,div_pow t (Real.sqrt _),
    show Real.sqrt (particles m)^6=particles m^3 by
      rw [show 6=2*3 by rfl,pow_mul,Real.sq_sqrt hn.le]]
  field_simp

theorem ideal_collapse (hn : Tendsto n atTop atTop) (hp : ∀ᶠ k in atTop, 0 < p k)
    (hr : Tendsto (fun k => radius (n k) (p k)) atTop atTop)
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K)) (hk : K ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun k => determinant (n k) (p k) (s k/particles (n k)) /
      weight (coordinate (n k) (p k) (s k))) atTop (𝓝 d) := by
  have hs := (ht.eventually_ne hk).mono fun _ h => (div_ne_zero_iff.mp h).1
  have hd := Diffusive.determinant_limit hn hs ht 1
  have hz := hr.inv_tendsto_atTop.pow 6
  have hh := ((hz.sub (Diffusive.inverse_particles_limit hn)).add hd).div
    (hz.add ((ht.pow 6).div_const 6)) (by norm_num; positivity)
  simp only [zero_pow (by decide : 6 ≠ 0),sub_zero,zero_add] at hh
  refine ⟨_,div_pos (Diffusive.finite_positive one_ne_zero hk) (by positivity),hh.congr' ?_⟩
  filter_upwards [hp] with k hp'
  exact (normalization hp' _ _).symm

end Squeezing.Polarization
