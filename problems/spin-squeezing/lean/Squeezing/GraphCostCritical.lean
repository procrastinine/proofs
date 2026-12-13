module

public import Squeezing.GraphCostCompact

@[expose] public section

/-!
# Squeezing with larger graph perturbations

A perturbation of order N^(1/6) can change the coefficient at the
cube-root time. The uncertainty inequality controls all earlier times,
and the curvature of the ideal spin trajectory controls later ones.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

theorem Transfer.numerator {n : ℕ} {ρ : Op (n+2)} {s R κ : ℝ} (h : Transfer ρ s R κ)
    (hd : 0 ≤ determinant n 1 (s/particles n)) :
    spinDet ρ/scale n^2 ≤ 2*determinant n 1 (s/particles n)/scale n^2 +
      2*(s/scale n)^2*(R^2/particles n) := by
  have hr := (abs_le.mp h.residual).2
  rw [sub_le_iff_le_add] at hr
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  have ha (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]
  have hu := hh.trans (ha _ _)
  rw [Real.sq_sqrt h.centered.det_nonnegative,Real.sq_sqrt hd,div_pow,mul_pow,sq_abs,
    Real.sq_sqrt (size_pos _).le] at hu
  apply (div_le_div_of_nonneg_right hu (sq_nonneg (scale n))).trans_eq
  ring

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ} {x : ℝ}

theorem ideal_cubic (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k/scale (n k)) atTop (𝓝 x)) :
    Tendsto (fun k => determinant (n k) 1 (s k/particles (n k))) atTop (𝓝 (1+x^6/6)) := by
  have hr := Diffusive.early_determinant hn (cubic_early hn ht) 1
  simp only [one_pow,one_mul] at hr
  have hh := hr.mul (((ht.pow 6).div_const 6).const_add 1)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards with k
  rw [←bending_eq]
  exact div_mul_cancel₀ _ (by positivity)

def estimate (n : ℕ) (R : ℝ) := 1/scale n^2+R^2/particles n

theorem estimate_eq (n : ℕ) (R : ℝ) :
    scale n^2*estimate n R = 1+(|R|/Real.sqrt (scale n))^2 := by
  have hn := scale_positive n
  rw [estimate,div_pow,Real.sq_sqrt hn.le,sq_abs,←scale_cube]
  field_simp

namespace Sequence

variable {κ : ℝ} (h : Sequence ρ s R κ)
include h

/-- A true transverse axis with the stated cost exists even for
R much larger than N^(1/6), as long as R=o(√N). -/
theorem upper (hx : x ≠ 0) (ht : Tendsto (fun k => s k/scale (n k)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, Witness (ρ k) (C*estimate (n k) (R k)) ∧
      cost (ρ k) ≤ C*estimate (n k) (R k) := by
  have he := cubic_early h.size ht
  have hs := nonzero (cubic_grows h.size hx ht)
  have hb := (h.response he hs).mul ht
  norm_num at hb
  have hv : Tendsto (fun k => magnetization (ρ k)^2 * (cross (ρ k)/scale (n k))^2)
      atTop (𝓝 (x^2)) := by
    have hh := ((h.polarized he).pow 2).mul (hb.pow 2)
    rw [one_pow,one_mul] at hh
    apply hh.congr'
    filter_upwards [hs] with k hk
    rw [div_mul_div_cancel₀ hk]
  let M := 2 + x^2 + x^6/6
  have hM : 0 < M := by unfold M; positivity
  have hd := ideal_cubic h.size ht
  have h₁ : 1+x^6/6 < M := by unfold M; linarith only [sq_nonneg x]
  have h₂ : x^2 < M := by unfold M; linarith only [show 0 ≤ x^6 by positivity]
  refine ⟨2*M/(x^2/2),by positivity,?_⟩
  filter_upwards [h.finite,h.signal he,hd.eventually_const_lt (by positivity : 0 < 1+x^6/6),
    hd.eventually_lt_const h₁,(ht.pow 2).eventually_lt_const h₂,
    hv.eventually_const_lt (half_lt_self (sq_pos_of_ne_zero hx))] with k hk hp hd' hu ht' hl
  have hn := scale_positive (n k)
  have hw := size_pos (n k)
  have hnum : spinDet (ρ k)/scale (n k)^2 ≤ 2*M * estimate (n k) (R k) := by
    refine (hk.numerator hd'.le).trans ?_
    rw [estimate,mul_add,←mul_div_assoc (2*M) 1,mul_one]
    gcongr
  have hden : x^2/2 ≤ magnetization (ρ k)^2 * (1+cross (ρ k)^2)/scale (n k)^2 := by
    rw [div_pow,←mul_div_assoc] at hl
    refine hl.le.trans ?_
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  have hb' : trialCost (ρ k) ≤ 2*M/(x^2/2)*estimate (n k) (R k) := by
    rw [div_mul_eq_mul_div]
    rw [trialCost,←div_div_div_cancel_right₀ (pow_ne_zero 2 hn.ne')]
    exact div_le_div₀ (by unfold estimate; positivity) hnum (by positivity) hden
  exact ⟨(hk.centered.trial hp).mono hb',(hk.centered.cost_bounds hp).2.trans hb'⟩

theorem critical_upper (hR : Critical n R) (hx : x ≠ 0)
    (ht : Tendsto (fun k => s k/scale (n k)) atTop (𝓝 x)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, scale (n k)^2 * cost (ρ k) ≤ D := by
  obtain ⟨C,hC,hu⟩ := h.upper hx ht
  obtain ⟨M,hM,hm⟩ := hR
  refine ⟨C*(1+M^2),by positivity,?_⟩
  filter_upwards [hu,hm] with k hk hR'
  apply (mul_le_mul_of_nonneg_left hk.2 (sq_nonneg (scale (n k)))).trans
  rw [mul_left_comm,estimate_eq]
  gcongr

variable {C : ℝ} (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C)
include hb

theorem late_necessary (hc : Tendsto (fun k => scale (n k)^2 * cost (ρ k)) atTop (𝓝 0)) :
    Tendsto (fun k => (s k/scale (n k))^2) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hr := ((show Tendsto _ _ _ from h.strength).const_add 1).pow 2
  have hh := hc.mul ((((inverse_limit.comp h.size).pow 2).const_mul 2).add (hr.const_mul M))
  rw [zero_mul] at hh
  filter_upwards [h.finite,h.signal_bounded hb,hh.eventually_lt_const zero_lt_one]
    with k hk hp hl
  by_contra! ht
  have hn := scale_positive (n k)
  apply hl.not_ge
  apply (hk.cost_lower hp).trans
  calc
    _ = scale (n k)^2 * cost (ρ k) * (2*(scale (n k))⁻¹^2+
        (s k/scale (n k))^2 * (1+R k/Real.sqrt (particles (n k)))^2) := by
      field_simp
    _ ≤ _ := by
      have := hk.centered.cost_positive hp
      simp only [Function.comp_apply]
      gcongr

theorem no_faster (hR : Critical n R) :
    ¬ Tendsto (fun k => scale (n k)^2 * cost (ρ k)) atTop (𝓝 0) := by
  intro hc
  have hg := h.bounded_gain hb ((hc.eventually_lt_const zero_lt_one).mono fun _ hk => hk.le)
  have hs := h.unbounded hb hg
  have hl := h.late hR (h.late_necessary hb hc)
  have hv := (h.relative_law (h.before_collapse hb hg) hl hs).2.const_mul (Optimal.minimum 1)
  rw [mul_one] at hv
  apply (Optimal.minimum_pos zero_lt_one).not_ge
  apply le_of_tendsto_of_tendsto hv hc
  filter_upwards [h.centered,h.signal_bounded hb,nonzero hs,target_positive hs] with k hk hp hx ht
  have ha := shape_min (div_ne_zero hx (scale_positive (n k)).ne')
  rw [←shape_target] at ha
  have hj := mul_le_mul_of_nonneg_right ha (div_nonneg (hk.cost_positive hp).le ht.le)
  rwa [mul_assoc,mul_div_cancel₀ _ ht.ne'] at hj

end Sequence
end Squeezing.GraphCost
