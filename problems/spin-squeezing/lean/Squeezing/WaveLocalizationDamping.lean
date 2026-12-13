module

public import Squeezing.WaveLocalizationInfluence

@[expose] public section

/-!
# Exponentially weighted estimates for spatial propagation
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

open DiffuseSpin (Schur)
variable {ι : Type*} [Fintype ι]
variable {G D H : ℝ → ι → ι → ℝ}
variable {B M K P T t : ℝ}

variable {a b C d s : ℝ}

theorem integrate_growth (hb : 0 < b) (hc : 0 ≤ C) (t a : ℝ) :
    (∫ u in (0:ℝ)..t, C*Real.exp (a*t)*Real.exp (b*u)) ≤
      C/b*Real.exp ((a+b)*t) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.exp hb.ne',
    integral_exp,mul_zero,Real.exp_zero,smul_eq_mul,add_mul,Real.exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ zero_le_one) (inv_nonneg.mpr hb.le)) (by positivity : 0 ≤ C*Real.exp (a*t)))
  exact le_of_eq (by ring)

variable [PseudoMetricSpace ι]

theorem Growth.accumulate_le (g : Growth ι C d) (hs : d < s)
    (hg : regular G) (hd : regular D) (ht : t ∈ Set.Icc 0 T)
    (hb : 0 < b) (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hG : ∀ u ∈ Set.Icc 0 T, ∀ i j, |G u i j| ≤ P*Real.exp (a*u)*kernel s i j)
    (hD : ∀ u ∈ Set.Icc 0 T, ∀ i j, |D u i j| ≤ M*Real.exp ((a+b)*u)*kernel s i j)
    (i j : ι) :
    accumulate G D t i j ≤ P*M*convolution C d s/b*Real.exp ((a+b)*t)*kernel s i j := by
  have hf := convolution_nonneg g.constant hs
  let z := P*M*convolution C d s*kernel s i j
  have hz := mul_nonneg (mul_nonneg (mul_nonneg hp hm) hf) (kernel_nonneg s i j)
  have hv (u) (hu : u ∈ Set.Icc 0 t) : conv (G (t-u)) (D u) i j ≤
      z*Real.exp (a*t)*Real.exp (b*u) := by
    have htu : t-u ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1).trans ht.2⟩
    have hut : u ∈ Set.Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    apply (le_abs_self _).trans
    apply (g.product hs (by positivity : 0 ≤ P*Real.exp (a*(t-u)))
      (by positivity : 0 ≤ M*Real.exp ((a+b)*u)) (hG _ htu) (hD _ hut) i j).trans
    rw [mul_mul_mul_comm P,←Real.exp_add,show a*(t-u)+(a+b)*u = a*t+b*u by ring,Real.exp_add]
    exact le_of_eq (by unfold z; ring)
  have hcont : Continuous (fun u => z*Real.exp (a*t)*Real.exp (b*u)) := by fun_prop
  apply (intervalIntegral.integral_mono_on ht.1 ((continuous_conv hg hd t i j).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) hv).trans
  exact (integrate_growth hb hz t a).trans (le_of_eq (by ring))

theorem spatial_absorb (hd : regular D) (hn : ∀ u ∈ Set.Icc 0 T, ∀ i j, 0 ≤ D u i j)
    (hstep : ∀ m, 0 ≤ m →
      (∀ u ∈ Set.Icc 0 T, ∀ i j, D u i j ≤ m*Real.exp (a*u)*kernel s i j) →
      ∀ u ∈ Set.Icc 0 T, ∀ i j, D u i j ≤ (B+m/2)*Real.exp (a*u)*kernel s i j) :
    ∀ u ∈ Set.Icc 0 T, ∀ i j, D u i j ≤ 2*B*Real.exp (a*u)*kernel s i j := by
  let f (u : ℝ) (p : ι × ι) := D u p.1 p.2 / (Real.exp (a*u)*kernel s p.1 p.2)
  let h (p : Set.Icc (0:ℝ) T × (ι × ι)) := f p.1 p.2
  have hpos (u : ℝ) (i j : ι) := mul_pos (Real.exp_pos (a*u)) (kernel_pos s i j)
  have hf (p) : Continuous (fun u => f u p) :=
    (hd _ _).div (by fun_prop) (fun u => (hpos u _ _).ne')
  have hp (p) : 0 ≤ h p := div_nonneg (hn _ p.1.property _ _) (hpos _ _ _).le
  have hc (b) (hall : ∀ p, h p ≤ b) (u : ℝ) (hu : u ∈ Set.Icc 0 T) (i j : ι) :
      D u i j ≤ b*Real.exp (a*u)*kernel s i j := by
    rw [mul_assoc]
    exact (div_le_iff₀ (hpos _ _ _)).mp (hall (⟨u,hu⟩,i,j))
  apply hc
  apply absorb h hp (finite_bound f hf T)
  intro m hm hall p
  apply (div_le_iff₀ (hpos _ _ _)).mpr
  rw [←mul_assoc]
  exact hstep m hm (hc m hall) _ p.1.property _ _

theorem Growth.spatial_response (g : Growth ι C d) (hs : d < s)
    (hg : regular G) (hd : regular D)
    (hn : ∀ u ∈ Set.Icc 0 T, ∀ i j, 0 ≤ D u i j)
    (hb : 0 < b) (hp : 0 ≤ P) (hk : 0 ≤ K) (hsmall : K*P*convolution C d s ≤ b/2)
    (hG : ∀ u ∈ Set.Icc 0 T, ∀ i j, |G u i j| ≤ P*Real.exp (a*u)*kernel s i j)
    (h : ∀ u ∈ Set.Icc 0 T, ∀ i j,
      D u i j ≤ B*Real.exp ((a+b)*u)*kernel s i j + K*accumulate G D u i j) :
    ∀ u ∈ Set.Icc 0 T, ∀ i j, D u i j ≤ 2*B*Real.exp ((a+b)*u)*kernel s i j := by
  apply spatial_absorb hd hn
  intro m hm hall u hu i j
  have hD (w) (hw : w ∈ Set.Icc 0 T) (x y) :
      |D w x y| ≤ m*Real.exp ((a+b)*w)*kernel s x y :=
    (abs_of_nonneg (hn _ hw _ _)).le.trans (hall _ hw _ _)
  apply (h u hu i j).trans
  rw [add_mul B,add_mul _ _ (kernel s i j)]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (g.accumulate_le hs hg hd hu hb hp hm hG hD i j) hk).trans
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (kernel_nonneg _ _ _)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [←mul_div_assoc,div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_right hsmall hm]

end Squeezing.WaveLocalization
