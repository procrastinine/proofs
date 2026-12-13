module

public import Kpz.Profile.WaveAbelTransform

/-!
# Resolvent bounds near zero momentum

The binomial moments need to decay exponentially on a scale 1/ρ.
For a radial parameter at momentum k the new argument remains within
1 + ρ/2 whenever the squared chord of k is at most ρ. Thus the series
costs at most a constant times 1/ρ.
-/
@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Abel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a : X → ℝ} {g : X → ℂ} {z : ℂ} {ρ B : ℝ}

variable {ξ : ℂ} {r : ℝ}

lemma radial_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hξ : ‖ξ‖ = 1)
    (hk : ‖1-ξ‖^2 ≤ ρ) (hr : 0 ≤ r) (hr' : r < 1) :
    ‖(r:ℂ)*ξ‖ < 1 ∧ 1 ≤ ‖1+(r:ℂ)*ξ‖ ∧ ‖ratio ((r:ℂ)*ξ)‖ ≤ 1+ρ/2 := by
  have he : ‖(r:ℂ)*ξ‖ = r := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hr,hξ,mul_one]
  have hd : 1-ρ/2 ≤ ξ.re := by
    rw [← normSq_eq_norm_sq,normSq_sub,normSq_one,normSq_eq_norm_sq,hξ,
      one_mul,conj_re] at hk
    linarith
  have hs : 1+r*(1-ρ/2) ≤ ‖1+(r:ℂ)*ξ‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [add_re,one_re,re_ofReal_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hr)
  have hp : 1 ≤ ‖1+(r:ℂ)*ξ‖ := by linarith [mul_nonneg hr (show 0 ≤ 1-ρ/2 by linarith)]
  refine ⟨he.trans_lt hr',hp,?_⟩
  rw [ratio,norm_div,norm_mul,norm_ofNat,he,div_le_iff₀ (by linarith)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+ρ/2))
  have h := mul_le_of_le_one_left (sq_nonneg ρ) hr'.le
  nlinarith

lemma series_bound {b : ℕ → ℂ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ B/(1+ρ)^n) (hz : ‖z‖ ≤ 1+ρ/2) :
    ‖series b z‖ ≤ 4*B/ρ := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0)
  let q := (1+ρ/2)/(1+ρ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity : (0:ℝ)<1+ρ)).mpr (by linarith)
  have h (n : ℕ) : ‖z^n * b n‖ ≤ q^n * B := by
    unfold q
    rw [norm_mul,norm_pow,div_pow,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (hb n) (norm_nonneg _)
      (by positivity)
  have hg := (hasSum_geometric_of_lt_one hq hq').mul_right B
  have hi := Summable.of_norm_bounded hg.summable h
  refine (hi.hasSum.norm_le_of_bounded hg h).trans ?_
  have he : (1-q)⁻¹ = 2*(1+ρ)/ρ := by
    unfold q
    have h : 1 - (1+ρ/2)/(1+ρ) = ρ/(2*(1+ρ)) := by field_simp; ring
    rw [h,inv_div]
  rw [he,div_mul_eq_mul_div]
  gcongr
  nlinarith

theorem transform_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (ha : Integrable a μ) (hm : Measurable g) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hb : ∀ n, ‖moments μ a (mean g) n‖ ≤ B/(1+ρ)^n)
    (hξ : ‖ξ‖ = 1) (hk : ‖1-ξ‖^2 ≤ ρ) (hr : 0 ≤ r) (hr' : r < 1) :
    ‖transform μ a g ((r:ℂ)*ξ)‖ ≤ 4*B/ρ := by
  let U := (fun s : ℝ => (s:ℂ)*ξ) '' Icc 0 r
  have hu : IsPreconnected U := isPreconnected_Icc.image _ (by fun_prop)
  have h₀ : (0:ℂ) ∈ U := ⟨0,⟨le_rfl,hr⟩,by simp⟩
  have hU : ∀ w ∈ U, ‖w‖ < 1 ∧ 1+w ≠ 0 ∧ ‖ratio w‖ < 1+ρ := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨hs₁,hs₂,hs₃⟩ := radial_bound hρ hρ' hξ hk hs.1 (hs.2.trans_lt hr')
    exact ⟨hs₁,norm_pos_iff.mp (zero_lt_one.trans_le hs₂),hs₃.trans_lt (by linarith)⟩
  rw [transform_series (by positivity : 0 < 1+ρ) ha hm hg hb hu h₀ hU ⟨r,⟨hr,le_rfl⟩,rfl⟩,
    norm_mul,norm_inv]
  obtain ⟨_,hs,ht⟩ := radial_bound hρ hρ' hξ hk hr hr'
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)).trans
    (series_bound hρ hρ' hb ht)

end Kpz.Profile.Cut.Abel
