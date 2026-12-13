module

public import Quench.Thermal.Corner.Angles
public import Quench.Thermal.Corner.Dominated

/-!
# A sector condition improves the growth exponent
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

/-- The real part keeps one sign, with a uniform margin, throughout the
transition between the regularized and the limiting power. -/
def Sector (K : ℂ → ℂ) (H : ℝ → ℝ) (p s c : ℝ) :=
  ∀ y : ℝ, 0 < y → ∀ v ∈ Set.Icc p s, c * H y ≤ (cis (π/2*v) * K (y*I)).re

theorem Sector.lower (g : Sector K H p s c) (hp : p ≤ s) (he : 0 < ε) (hy : 0 < y) :
    y^(s-1)*‖(y:ℂ)*I+ε‖^(p-s) * (c*H y) ≤ (edge K 0 ε s p y).re := by
  obtain ⟨v,hv,hv'⟩ := edge_formula K hp he hy
  rw [hv',mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (g y hy v hv) (by positivity)

theorem Sector.block (g : Sector K H p s c) (h : Data K H)
    (hc : 0 < c) (hs : 0 ≤ s) (hp : p ≤ s) (he : 0 < ε) (hy : y ∈ Set.Ioc (ε/2) ε) :
    ((ε/2)^s/ε * (2*ε)^(p-s)) * (c*H ε) ≤ (edge K 0 ε s p y).re := by
  have hy' := lt_trans (half_pos he) hy.1
  have ha : (ε/2)^s/ε ≤ y^(s-1) := by
    rw [Real.rpow_sub hy',Real.rpow_one]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow (half_pos he).le hy.1.le hs) hy' hy.2
  have hb : (2*ε)^(p-s) ≤ ‖(y:ℂ)*I+ε‖^(p-s) := by
    have h₁ : 0 < ‖(y:ℂ)*I+ε‖ :=
      he.trans_le (by simpa using (re_le_norm ((y:ℂ)*I+ε)))
    have h₂ : ‖(y:ℂ)*I+ε‖ ≤ 2*ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos hy',abs_of_pos he,two_mul]
      exact add_le_add_left hy.2 _
    exact Real.rpow_le_rpow_of_nonpos h₁ h₂ (sub_nonpos.mpr hp)
  refine le_trans ?_ (g.lower hp he hy')
  have h₃ := h.nonneg he
  exact mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (h.decreasing y ε hy' hy.2) hc.le) (by positivity) (by positivity)

theorem Data.gain (h : Data K H) (hH : Bound H u) (hus : u < s)
    (hs : s ≤ 5) (hs' : 0 ≤ s) (hp : p ≤ s) (hc : 0 < c)
    (g : Sector K H p s c) : Bound H p := by
  obtain ⟨M,hM,hm⟩ := h.uniform_edge hH hus hs hp
  let d := c/2 * (1/2:ℝ)^s * (2:ℝ)^(p-s)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨M/d,by positivity,?_⟩
  intro ε he he'
  have hi : IntegrableOn (fun y => (edge K 0 ε s p y).re) (Set.Ioc 0 1) :=
    (h.dominated hH hus hs hp he).1.integrable.re
  have he₂ := half_pos he
  have hs₁ : Set.Ioc (ε/2) ε ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc he₂.le he'
  have hj := hi.mono_set hs₁
  let A := ((ε/2)^s/ε * (2*ε)^(p-s)) * (c*H ε)
  rw [le_div_iff₀ hd]
  calc
    _ = ∫ _y in Set.Ioc (ε/2) ε, A := by
      rw [setIntegral_const,Real.volume_real_Ioc,sub_half,max_eq_left he₂.le,smul_eq_mul]
      unfold A d
      rw [show ε/2 = ε*(1/2) by ring, Real.mul_rpow he.le (by norm_num : (0:ℝ) ≤ 1/2),
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) he.le, Real.rpow_sub he]
      have hp' := Real.rpow_pos_of_pos he s
      field_simp
    _ ≤ ∫ y in Set.Ioc (ε/2) ε, (edge K 0 ε s p y).re :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) hj
        measurableSet_Ioc fun _ hy => g.block h hc hs' hp he hy
    _ ≤ ∫ y in Set.Ioc (0:ℝ) 1, (edge K 0 ε s p y).re := by
      refine setIntegral_mono_set hi ?_ (ae_of_all _ fun _ hx => hs₁ hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have h₁ := h.nonneg hy.1
      have hy' := hy.1
      change 0 ≤ (edge K 0 ε s p y).re
      refine le_trans ?_ (g.lower hp he hy')
      positivity
    _ ≤ M := hm ε he

end Quench.Thermal.Corner
end
