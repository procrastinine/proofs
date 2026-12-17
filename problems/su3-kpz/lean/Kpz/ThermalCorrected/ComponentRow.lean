import Kpz.ThermalCorrected.Components
import Kpz.ThermalCorrected.ResponseCoefficient

/-!
# From marked components to a cut response

Only the one-cell variance, the two leading local expansions and
summable length errors enter the stationary calculation. Terms in
which the two marks overlap may have bounded total current weight,
or total spin weight of order the spin squared.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}


open Kpz.ThermalTransport.FiniteRow.Renewal

variable {q : One d} {K D δ θ a u k s : ℝ}

theorem Renewal.eventually_small (K D : ℝ) (ha : 0 < a) (hc : C*a < θ) :
    ∀ᶠ n : ℕ in atTop, smallRatio θ K C D a n := by
  have ht : Tendsto (fun x : ℝ => (2:ℝ)*x^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop (by norm_num)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hh : Tendsto (fun n : ℕ => K*a^4/(2*(n:ℝ)^2) + (C*a^3+D/n)) atTop
      (𝓝 (0+(C*a^3+0))) :=
    (tendsto_const_nhds.div_atTop (ht.comp hn)).add
       (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn))
  exact hh.eventually (ge_mem_nhds (show 0+(C*a^3+0) < θ*a^2 by
    linarith only [mul_lt_mul_of_pos_right hc (sq_pos_of_pos ha)]))

theorem Renewal.Components.cost (X : Components θ K C D a s u) {N : ℕ}
    (hs : 1 ≤ s) (ha : 0 < a) (hθ : 0 < θ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsmall : smallRatio θ K C D a s) (hn : s^4 ≤ (N:ℝ)) {W : ℝ}
    (hw : 1 + (D + 2*(D/(θ*a^2))) ≤ W) (hw' : D + fluctuation θ C D a u ≤ W)
    {y : ℝ} {z : ℂ} (hy : y ≤ D*s^2 + 2*‖X.gram k N‖)
    (hz : ‖z - X.pairing k N‖ ≤ D) :
    y ≤ (W*s^2)^2 ∧
    |z.re - (s+2)*a*u| ≤ ((1+3*|u|)*C/θ)*s*a^2 + W*(1+|k| *s^3) := by
  have hs₀ := zero_lt_one.trans_le hs
  constructor
  · have he := X.gram_estimate hs ha hθ hsmall k N
    have h₀ : 0 ≤ D + 2*(D/(θ*a^2)) := by positivity
    have hw₁ : 1 ≤ W := by linarith only [h₀,hw]
    have hw₂ : D + 2*(D/(θ*a^2)) ≤ W^2 := by nlinarith only [hw,hw₁]
    refine hy.trans ?_
    calc
      _ ≤ D*s^4 + 2*(D/(θ*a^2)*s^4) := by gcongr;norm_num
      _ = (D+2*(D/(θ*a^2)))*s^4 := by ring
      _ ≤ W^2 * s^4 := by gcongr
      _ = _ := by ring
  · have he := X.pairing_estimate hs ha hθ hC hD hsmall k hn
    have h := (Complex.abs_re_le_norm (z - principal s a u)).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hz he))
    rw [Complex.sub_re,principal,Complex.ofReal_re] at h
    have hm : 1 ≤ 1+|k| *s^3 := le_add_of_nonneg_right (by positivity)
    linarith only [h, mul_le_mul_of_nonneg_right hw' (zero_le_one.trans hm),
      le_mul_of_one_le_right hD hm]

theorem LinearResponse.of_components (hθ : 0 < θ) (hC : 0 < C) (hδ : 0 < δ)
    (h : ∀ a : ℝ, 0 < a → a ≤ δ →
      ∃ B K D w : ℝ, 0 ≤ D ∧ 0 < w ∧
      ∀ᶠ s : ℕ in atTop, ∀ k : ℝ, |k| *(s:ℝ)^2 ≤ w →
      ∃ (R : SingleRow η q B k s (s^4) ((s^4)^4)) (X : Components θ K C D a s u),
        R.sizeSq β ≤ D*(s:ℝ)^2 + 2*‖X.gram k ((s^4)^4)‖ ∧
        ‖R.pair β - X.pairing k ((s^4)^4)‖ ≤ D) :
    LinearResponse η q β u := by
  refine ⟨(1+3*|u|)*C/θ,min δ (θ/(2*C)),by positivity,lt_min hδ (by positivity),?_⟩
  intro a ha hh
  obtain ⟨haδ,hat⟩ := le_min_iff.mp hh
  obtain ⟨B,K,D,w,hD,hw,h⟩ := h a ha haδ
  have he : C*a < θ := by
    linarith only [hθ, (le_div_iff₀ (show 0 < 2*C by positivity)).mp hat]
  let W := max (1 + (D + 2*(D/(θ*a^2)))) (D + fluctuation θ C D a u)
  have hw₀ : 0 < W := lt_max_of_lt_left (by positivity)
  refine ⟨B,W,w,hw₀,hw,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,Renewal.eventually_small K D ha he] with s h hs hs'
  intro k hk
  obtain ⟨R,X,hy,hz⟩ := h k hk
  have hs₀ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hn : (s:ℝ)^4 ≤ ↑((s^4)^4 : ℕ) := by
    push_cast
    exact le_self_pow₀ (one_le_pow₀ hs₀) (by norm_num)
  exact ⟨R,X.cost hs₀ ha hθ hC.le hD hs' hn (le_max_left ..) (le_max_right ..) hy hz⟩

end Kpz.ThermalTransport.FiniteRow
