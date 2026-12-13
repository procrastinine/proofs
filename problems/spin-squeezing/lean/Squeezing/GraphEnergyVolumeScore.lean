module

public import Squeezing.GraphEnergyVolumeLower
public import Squeezing.GraphEnergyGaussianRadial

@[expose] public section

/-!
# A quadratic error in squared polarization

The curvature at the ordered maximum vanishes towards the transition.
A bound in squared polarization remains uniform there, and it allows
a whole annulus of trials to achieve the same pressure up to a constant.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

variable {N : ℕ} {u v p x y r t s : ℝ}
variable {m δ : ℝ}


def score (u x : ℝ) := spinEntropy x + u*x^2/4
def drift (u x : ℝ) := u*x/2 - Real.artanh x

theorem deriv_artanh (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt Real.artanh (1/(1-x^2)) x := by
  have ha : 0 < 1+x := by linarith [hx.1]
  have hb : 0 < 1-x := sub_pos.mpr hx.2
  have h := ((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) hb.ne'
  have hq := (h.log (div_pos ha hb).ne').const_mul (1/2:ℝ)
  rw [show (1:ℝ)-x^2 = (1+x)*(1-x) by ring]
  convert! hq.congr_of_eventuallyEq (f₁ := Real.artanh)
    (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun z hz => Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hz)) using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem deriv_score (u : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (score u) (drift u x) x := by
  have h := deriv_artanh hx
  have hc := Real.cosh_pos (Real.artanh x)
  have ht := Real.tanh_artanh hx
  rw [Real.tanh_eq_sinh_div_cosh,(div_eq_iff hc.ne')] at ht
  have hd := (((Real.hasDerivAt_cosh _).comp x h).const_mul 2).log
    (by simpa using (mul_pos two_pos hc).ne')
  convert! (hd.sub (h.mul (hasDerivAt_id' x))).add
    ((((hasDerivAt_id' x).pow 2).const_mul u).div_const 4) using 1
  rw [drift,ht,Function.comp_apply]
  have hx' : 0 < 1-x^2 := by nlinarith only [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  field_simp
  ring

theorem deriv_drift (u : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (drift u) (u/2 - 1/(1-x^2)) x := by
  convert! (((hasDerivAt_id' x).const_mul u).div_const 2).sub
    (deriv_artanh hx) using 1
  ring

theorem derivative_floor {f g : ℝ → ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Set.Icc x y, HasDerivAt f (g t) t)
    (h : ∀ t ∈ Set.Icc x y, r ≤ g t) :
    r * (y-x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with rfl|hxy
  · simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (fun z hz => hf z (Set.Ioo_subset_Icc_self hz))
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp
    ((h z (Set.Ioo_subset_Icc_self hz)).trans_eq he)


theorem score_floor (hr : 0 ≤ r) (hp : r ≤ p) (hδ : 0 < δ)
    (hs : p^2 ≤ 1-δ) (hu : 2 ≤ u) (hz : drift u r = 0) :
    score u r - (p^2-r^2)^2/δ ≤ score u p := by
  have hx (t : ℝ) (ht : t ∈ Set.Icc r p) : t ∈ Set.Ioo (-1:ℝ) 1 :=
    ⟨by linarith only [ht.1,hr],by nlinarith only [ht.2,hs,hδ]⟩
  have hb (t : ℝ) (ht : t ∈ Set.Icc r p) :
      -(p^2/δ) ≤ u/2-1/(1-t^2) := by
    have h₁ := pow_le_pow_left₀ (hr.trans ht.1) ht.2 2
    have h₂ : δ ≤ 1-t^2 := by linarith only [h₁,hs]
    have h₃ : t^2/(1-t^2) ≤ p^2/δ :=
      div_le_div₀ (sq_nonneg _) h₁ hδ h₂
    rw [show 1/(1-t^2) = 1 + t^2/(1-t^2) by
      field_simp [(hδ.trans_le h₂).ne']
      ring]
    linarith only [h₃,hu]
  have hd (t : ℝ) (ht : t ∈ Set.Icc r p) :
      -(p^2/δ) * (p-r) ≤ drift u t := by
    have hi : Set.Icc r t ⊆ Set.Icc r p := Set.Icc_subset_Icc_right ht.2
    have h := derivative_floor (f := drift u) (g := fun x => u/2-1/(1-x^2)) ht.1
      (fun x h => deriv_drift u (hx x (hi h))) (fun x h => hb x (hi h))
    rw [hz,sub_zero] at h
    exact le_trans (mul_le_mul_of_nonpos_left (sub_le_sub ht.2 le_rfl)
      (neg_nonpos.mpr (by positivity))) h
  have h := derivative_floor (f := score u) (g := drift u) hp
    (fun x h => deriv_score u (hx x h)) hd
  have h₁ := hr.trans hp
  have h₂ : p^2 * (p-r)^2 ≤ (p^2-r^2)^2 := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg h₁ (sub_nonneg.mpr hp))
    rw [sq_sub_sq]
    have := sub_nonneg.mpr hp
    gcongr
    linarith only [hr]
  rw [show -(p^2/δ)*(p-r)*(p-r) = -(p^2*(p-r)^2/δ) by ring] at h
  linarith only [h,div_le_div_of_nonneg_right h₂ hδ.le]


theorem ordered_score (hn : 0 < N) (h : Phase u m) (hu : 2 ≤ u)
    (hp : 2*m ≤ p) (hδ : 0 < δ) (hs : p^2 ≤ 1-δ)
    (hg : p^2-(2*m)^2 ≤ 4*Gaussian.step N) :
    N*Layer.Thermal.pressure u m - 16/δ ≤ N*spinEntropy p + N*u*p^2/4 := by
  have hr : 0 ≤ 2*m := by linarith only [h.bounds.1]
  have hz : drift u (2*m) = 0 := by
    rw [drift,←h.fixed,Real.artanh_tanh,h.fixed]
    ring
  have hh := score_floor hr hp hδ hs hu hz
  rw [score,show u*(2*m)^2/4 = u*m^2 by ring,h.entropy_eq,score] at hh
  have hg' := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_left₀ hr hp 2)) hg 2
  have h₁ : N * ((p^2-(2*m)^2)^2/δ) ≤ 16/δ := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hδ.le
    linarith only [mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg N),
      Gaussian.step_normal hn]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N),h₁]

end Squeezing.GraphEnergy.Volume
