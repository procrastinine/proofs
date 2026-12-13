module

public import Squeezing.QuarticThermalWindow

@[expose] public section

/-!
# The full static crossover

When $T$ is much larger than $\sqrt N$, the quartic term alone narrows the
thermal charge distribution compared with $\sqrt{NT}$. For shorter windows
the quadratic coefficient is decisive. Both regimes follow from bounds
that allow the quadratic coefficient to vary without an upper limit.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open Axial ChainOperators HybridGibbs Conjecture Filter
open scoped Topology

variable {N : ℕ} {K : Op N}

/-- The two confining terms contribute additively to an inverse width.
The additive correction covers the half-integer charge lattice. -/
theorem crossover_upper (hN : 0 < N) (hK : Rotational K)
    {b β c T : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hβ : c ≤ β) (hT : 0 < T) :
    gibbs (K + profile N (potential N b)) ((jz N)^2) β / ((N:ℝ)*T) ≤
      (1/(2*c) + Real.exp (1/4)/(2*Real.sqrt c)) / (b*T + T/Real.sqrt N) +
        (Real.exp (1/4)/4)/((N:ℝ)*T) := by
  let S := gibbs (K + profile N (potential N b)) ((jz N)^2) β
  let e := Real.exp (1/4)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have ht := hc.trans_le hβ
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by norm_num)
  have hep : 0 < e := zero_lt_one.trans_le he
  have hq : (S-e/4)*b ≤ (N:ℝ)/(2*c) := by
    rcases hb.eq_or_lt with h|h
    · rw [←h,mul_zero]
      positivity
    have hq := positive_axial hN hK h β ht
    have hd : S-e/4 ≤ (N:ℝ)/(2*(c*b)) := by
      have hc' : (N:ℝ)/(2*(β*b)) ≤ (N:ℝ)/(2*(c*b)) :=
        div_le_div_of_nonneg_left hn.le (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ h.le) (by norm_num))
      unfold S
      linarith only [hq,he,hc']
    exact (mul_le_mul_of_nonneg_right hd h.le).trans_eq (by field_simp)
  have h₄ : (S-e/4)/Real.sqrt N ≤ (N:ℝ)*e/(2*Real.sqrt c) := by
    have hd := (uniform_axial hN hK hb β ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        (div_le_div_of_nonneg_left (show 0 ≤ (N:ℝ)*Real.sqrt N by positivity)
          (show 0 < 2*Real.sqrt c by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβ) (by norm_num))) (1/4)) hep.le)
    rw [div_le_iff₀ hs]
    unfold S e at *
    simp only [div_eq_mul_inv] at hd ⊢
    linarith only [hd]
  rw [←sub_le_iff_le_add, ←sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
  change (S-e/4)*(b*T + T/Real.sqrt N) ≤ (1/(2*c)+e/(2*Real.sqrt c))*((N:ℝ)*T)
  calc
    _ = ((S-e/4)*b + (S-e/4)/Real.sqrt N)*T := by ring
    _ ≤ ((N:ℝ)/(2*c)+(N:ℝ)*e/(2*Real.sqrt c))*T :=
      mul_le_mul_of_nonneg_right (add_le_add hq h₄) hT.le
    _ = _ := by ring

/-- On growing families, the finite-size crossover coefficient is
$b+N^{-1/2}$. We only require $NT\to\infty$ for the lattice correction. -/
theorem crossover_iff (f : Family) (K : (k : ℕ) → Op (f.sites k)) (b β T : ℕ → ℝ)
    {p c C : ℝ}
    (hK : ∀ k, Rotational (K k))
    (hf : ∀ k, f.H k = K k + profile (f.sites k) (potential (f.sites k) (b k)))
    (hb : ∀ᶠ k in atTop, 0 ≤ b k) (hp : 0 < p) (hc : 0 < c)
    (hβ : ∀ᶠ k in atTop, β k ∈ Set.Icc c C)
    (horder : ∀ᶠ k in atTop, p * (f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar (f.sites k)) (β k))
    (hNT : Tendsto (fun k => (f.sites k:ℝ)*T k) atTop atTop) :
    Tendsto (fun k => gibbs (f.H k) ((jz (f.sites k))^2) (β k) / ((f.sites k:ℝ)*T k))
      atTop (𝓝 0) ↔
    Tendsto (fun k => b k*T k + T k/Real.sqrt (f.sites k)) atTop atTop := by
  have hn : ∀ᶠ k in atTop, 0 < f.sites k := f.growing.eventually (eventually_gt_atTop _)
  have ht : ∀ᶠ k in atTop, 0 < T k := by
    filter_upwards [hNT.eventually (eventually_gt_atTop 0)] with k hk
    exact pos_of_mul_pos_right hk (by positivity)
  constructor
  · intro hv
    apply tendsto_atTop.2
    intro M
    have hsmall := ((hNT.const_div_atTop 1).add hv).const_mul ((5+16*C)*M)
    rw [zero_add,mul_zero] at hsmall
    filter_upwards [hn,ht,hb,hβ,horder,hsmall.eventually (eventually_lt_nhds hp)]
      with k hnk htk hbk hβk hok hsk
    by_contra! hM
    rw [hf k] at hok hsk
    have hpk := hc.trans_le hβk.1
    have hlow := window_lower hnk (hK k) hbk hpk.le htk hok
    have he : (5+16*β k) * (b k*T k + T k/Real.sqrt (f.sites k)) ≤
        (5+16*C)*M :=
      mul_le_mul (by linarith [hβk.2]) hM.le (by positivity) (by linarith [hβk.2])
    apply (not_le.mpr hsk)
    apply hlow.trans
    exact mul_le_mul_of_nonneg_right he (add_nonneg (by positivity)
      (div_nonneg (charge_nonneg (hK k) _ _) (by positivity)))
  · intro hv
    have hsmall := (hv.const_div_atTop (1/(2*c)+Real.exp (1/4)/(2*Real.sqrt c))).add
      (hNT.const_div_atTop (Real.exp (1/4)/4))
    rw [zero_add] at hsmall
    refine squeeze_zero' ?_ ?_ hsmall
    · filter_upwards [ht] with k htk
      rw [hf k]
      exact div_nonneg (charge_nonneg (hK k) _ _) (by positivity)
    · filter_upwards [hn,ht,hβ,hb] with k hnk htk hβk hbk
      rw [hf k]
      exact crossover_upper hnk (hK k) hbk hc hβk.1 htk

/-- Uniformly bounded second moment per spin in an ordered Gibbs family
is equivalent to a quadratic coefficient bounded away from zero. -/
theorem bounded_iff (f : Family) (K : (k : ℕ) → Op (f.sites k)) (b β : ℕ → ℝ)
    {p c C : ℝ}
    (hK : ∀ k, Rotational (K k))
    (hf : ∀ k, f.H k = K k + profile (f.sites k) (potential (f.sites k) (b k)))
    (hb : ∀ᶠ k in atTop, 0 ≤ b k) (hp : 0 < p) (hc : 0 < c)
    (hβ : ∀ᶠ k in atTop, β k ∈ Set.Icc c C)
    (horder : ∀ᶠ k in atTop, p * (f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar (f.sites k)) (β k)) :
    (∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop,
      gibbs (f.H k) ((jz (f.sites k))^2) (β k) ≤ M*(f.sites k:ℝ)) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ b k := by
  have hn : ∀ᶠ k in atTop, 0 < f.sites k := f.growing.eventually (eventually_gt_atTop _)
  constructor
  · rintro ⟨M,hM,hw⟩
    have ha : 0 < (5+16*|C|)*(1+M) := by positivity
    let δ := p / (2*((5+16*|C|)*(1+M)))
    have hδ : 0 < δ := by unfold δ; positivity
    have hN : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp f.growing
    have hsmall := (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop 1
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hn,hw,hb,hβ,horder,hsmall.eventually (eventually_lt_nhds hδ)]
      with k hnk hwk hbk hβk hok hsk
    rw [hf k] at hwk hok
    have hpk := hc.trans_le hβk.1
    have ht := window_lower hnk (hK k) hbk hpk.le zero_lt_one hok
    simp only [mul_one] at ht
    have h₁ : (1:ℝ) ≤ (f.sites k:ℝ) := by exact_mod_cast hnk
    have h₂ : 1/(f.sites k:ℝ) +
        gibbs (K k + profile (f.sites k) (potential (f.sites k) (b k)))
          ((jz (f.sites k))^2) (β k) / (f.sites k:ℝ) ≤ 1+M :=
      add_le_add ((div_le_iff₀ (by positivity)).mpr (by simpa using h₁))
        ((div_le_iff₀ (by positivity)).mpr hwk)
    have h₃ : p ≤ (5+16*|C|)*(1+M)*(b k + 1/Real.sqrt (f.sites k)) := by
      rw [mul_right_comm]
      apply ht.trans
      apply (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [hβk.2,le_abs_self C]) (by positivity)) (by positivity)
    have h₄ : 2*((5+16*|C|)*(1+M))*δ = p := by unfold δ; field_simp
    by_contra! he
    simp only [Function.comp_apply] at hsk
    have h₅ : b k + 1/Real.sqrt (f.sites k) < 2*δ := by linarith
    linarith only [h₃,h₄,mul_lt_mul_of_pos_left h₅ ha]
  · rintro ⟨δ,hδ,hw⟩
    refine ⟨1/(2*(c*δ)) + 1/4,by positivity,?_⟩
    filter_upwards [hn,hw,hβ] with k hnk hwk hβk
    rw [hf k]
    have hpk := hc.trans_le hβk.1
    have h₁ : (1:ℝ) ≤ (f.sites k:ℝ) := by exact_mod_cast hnk
    apply (positive_axial hnk (hK k) (hδ.trans_le hwk) _ hpk).trans
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul hβk.1 hwk hδ.le hpk.le) (by norm_num)))
      (by linarith only [h₁])

end Squeezing.QuarticThermal
