module

public import Kpz.YangianEnergy.EntireGrowth
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A uniform complex neighbourhood for the pressure

The derivative of a log partition function is a sum of local
expectations. If that sum differs from a common density times the
length by an exponentially small error, the same is true of the
logarithmic cost of splitting the ring. Normalization at the
origin removes the integration constant.
-/
@[expose] public section
noncomputable section

open Filter Set Topology Metric

namespace Kpz.Yangian.Thermodynamic



structure Normalized (P : ℕ → ℂ → ℂ) : Prop where
  entire : Growth P
  origin : ∀ᶠ n in atTop, P n 0 = 1
  real : ∀ᶠ n in atTop, ∀ x : ℝ, P n x = ((P n x).re:ℂ) ∧ 0 < (P n x).re
  slow : ∀ a : ℝ, 1 < a → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
    ∀ x : ℝ, |x| ≤ R → ‖P n x‖ ≤ a^n

def logP (P : ℕ → ℂ → ℂ) (n : ℕ) (x : ℝ) := Real.log (P n x).re

def PressureSlope (P : ℕ → ℂ → ℂ) :=
  ∃ (b : ℝ → ℝ) (C q : ℝ), 0 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x : ℝ, |x| ≤ 1 → ∃ v : ℝ,
      HasDerivAt (logP P n) v x ∧ |v - n * b x| ≤ C * q^n

private lemma exp_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y| ≤ |Real.log x - Real.log y| * max x y := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a-b ≤ |Real.log a - Real.log b| * max a b := by
    have he := Real.add_one_le_exp (Real.log b - Real.log a)
    rw [Real.exp_sub,Real.exp_log hb,Real.exp_log ha,le_div_iff₀ ha] at he
    calc
      _ ≤ (Real.log a - Real.log b)*a := by linarith
      _ ≤ _ := mul_le_mul (le_abs_self _) (le_max_left ..) ha.le (abs_nonneg _)
  apply abs_sub_le_iff.mpr
  exact ⟨h x y hx hy, by simpa only [abs_sub_comm (Real.log y),max_comm y] using h y x hy hx⟩

private lemma log_difference {P : ℕ → ℂ → ℂ} {n e : ℕ}
    {b : ℝ → ℝ} {C q : ℝ} (hc : 0 ≤ C) (hq : 0 < q) (hr : q < 1)
    (hs : ∀ m, n ≤ m → P m 0 = 1 ∧ ∀ x : ℝ, |x| ≤ 1 → ∃ v : ℝ,
      HasDerivAt (logP P m) v x ∧ |v - m * b x| ≤ C * q^m)
    (x : ℝ) (hx : |x| ≤ 1) :
    |logP P (2*n+e) x - (logP P n x + logP P (n+e) x)| ≤ 3 * C * q^n := by
  let f (y : ℝ) := logP P (2*n+e) y - (logP P n y + logP P (n+e) y)
  have hz : f 0 = 0 := by
    simp only [f, logP, Complex.ofReal_zero, (hs (2*n+e) (by omega)).1, (hs n le_rfl).1,
      (hs (n+e) (by omega)).1, Complex.one_re, Real.log_one, add_zero, sub_zero]
  have he (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      DifferentiableAt ℝ f y ∧ ‖deriv f y‖ ≤ 3*C*q^n := by
    have h (m : ℕ) (hm : n ≤ m) : ∃ v : ℝ, HasDerivAt (logP P m) v y ∧
        |v - m * b y| ≤ C * q^n := by
      obtain ⟨v,hv,ht⟩ := (hs m hm).2 y (abs_le.mpr hy)
      exact ⟨v,hv,ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hr.le hm) hc)⟩
    obtain ⟨u,u₁,u₂⟩ := h (2*n+e) (by omega)
    obtain ⟨v,v₁,v₂⟩ := h n le_rfl
    obtain ⟨w,w₁,w₂⟩ := h (n+e) (by omega)
    have hd : HasDerivAt f (u-(v+w)) y := u₁.sub (v₁.add w₁)
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv,Real.norm_eq_abs]
    push_cast at u₂ w₂
    rw [abs_le] at u₂ v₂ w₂ ⊢
    constructor <;> linarith
  have ht := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (he y hy).1) (fun y hy => (he y hy).2)
    (by constructor <;> norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1) (abs_le.mp hx)
  rw [hz,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) hx)

theorem Normalized.regular {P : ℕ → ℂ → ℂ} (hp : Normalized P) (hs : PressureSlope P) :
    Regular P := by
  obtain ⟨b,C,q,hc,hq,hr,hd⟩ := hs
  refine regular_of_split ((hp.entire.holomorphic.and hp.origin).mono
    (fun _ h => ⟨h.1.continuous.continuousAt,h.2⟩)) ?_
  intro e he
  refine (hp.entire.split he).small_of_cost (C := 3*C) hq hr ?_
  intro a ha
  obtain ⟨R,hR,ht⟩ := hp.slow a ha
  refine ⟨min R 1,lt_min hR one_pos,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.origin.and (hd.and (ht.and hp.real)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h₁
  intro x hx
  have hv := log_difference (P := P) (n := n) (e := e) (b := b) hc hq hr (fun m hm =>
    ⟨(hN m (hn.trans hm)).1,(hN m (hn.trans hm)).2.1⟩) x (le_min_iff.mp hx).2
  let p (m : ℕ) := (P m x).re
  have h (m : ℕ) (hm : N ≤ m) : P m x = (p m:ℂ) ∧ 0 < p m ∧ p m ≤ a^m := by
    obtain ⟨hu,hw⟩ := (hN m hm).2.2.2 x
    exact ⟨hu,hw,(Complex.re_le_norm _).trans ((hN m hm).2.2.1 x (le_min_iff.mp hx).1)⟩
  obtain ⟨u,u₁,u₂⟩ := h (2*n+e) (by omega)
  obtain ⟨v,v₁,v₂⟩ := h n hn
  obtain ⟨w,w₁,w₂⟩ := h (n+e) (by omega)
  rw [defect,u,v,w,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (exp_difference u₁ (mul_pos v₁ w₁)).trans (mul_le_mul ?_ ?_
    (le_max_of_le_left u₁.le) (by positivity))
  · rw [Real.log_mul v₁.ne' w₁.ne']
    exact hv
  · have hu : max (p (2*n+e)) (p n * p (n+e)) ≤ a^(2*n+e) := by
      refine max_le u₂ ?_
      rw [show 2*n+e=n+(n+e) by omega,pow_add]
      exact mul_le_mul v₂ w₂ w₁.le (by positivity)
    exact hu.trans (pow_le_pow_right₀ ha.le (by omega))

end Kpz.Yangian.Thermodynamic
