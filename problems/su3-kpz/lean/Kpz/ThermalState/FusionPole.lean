import Kpz.ThermalState.FusionHessian
import Kpz.ThermalHierarchy.Boost

/-!
# The physical pole and its derivatives along the hierarchy
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open ThermalHierarchy

def source (m : Family d) : Flows →ₗ[ℝ] Field d :=
  Finsupp.linearCombination ℝ (fun n i u => (-1:ℝ)^n * (iteratedDeriv n (m i) (u:ℂ)).re)

lemma source_coord (m : Family d) (c : Flows) (i : RowIndex d) (u : ℝ) :
    source m c i u =
      ∑ n ∈ c.support, c n * ((-1:ℝ)^n * (iteratedDeriv n (m i) (u:ℂ)).re) := by
  change (∑ n ∈ c.support, c n • (fun j x => (-1:ℝ)^n *
    (iteratedDeriv n (m j) (x:ℂ)).re : Field d)) i u = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma source_line (m : Family d) (a b : Flows) (t : ℝ) :
    source m (a+t • b) = line (source m a) (source m b) t := by
  rw [map_add,map_smul]
  rfl

def half : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ 1/2}

def tip : ℂ := Complex.I / 2

lemma tip_mem : tip ∈ half := by norm_num [tip,half]

lemma real_mem (u : ℝ) : (u:ℂ) ∈ half := by norm_num [half]

lemma half_inside {z : ℂ} (hz : z ∈ half) : Jet.Strip.inside z := by
  rw [Jet.Strip.inside,abs_of_nonneg hz.1]
  exact hz.2

lemma half_connected : IsPreconnected half :=
  ((convex_halfSpace_ge Complex.imLm.isLinear 0).inter
    (convex_halfSpace_le Complex.imLm.isLinear (1/2))).isPreconnected

lemma half_identity {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f half)
    (hg : AnalyticOnNhd ℂ g half) (he : ∀ u : ℝ, f u = g u) :
    f tip = g tip := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg half_connected (real_mem 0) ?_ tip_mem
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro S hS
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hS
  have hm : ((δ/2:ℝ):ℂ) ∈ Metric.ball ((0:ℝ):ℂ) δ := by
    rw [Metric.mem_ball,Complex.ofReal_zero,dist_zero_right,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact ⟨_,hb hm,he _,fun hx => (half_pos hδ).ne' (Complex.ofReal_injective hx)⟩

/-- A holomorphic numerator on the upper half-strip which represents a pole
of order exactly n+1 at i/2. -/
structure Pole (f : ℂ → ℂ) (n : ℕ) (G : ℂ → ℂ) : Prop where
  analytic : ∀ u : ℝ, AnalyticAt ℂ f (u:ℂ)
  real : ∀ u : ℝ, (f u).im = 0
  numerator : AnalyticOnNhd ℂ G half
  nonzero : G tip ≠ 0
  value : ∀ u : ℝ, G u = ((u:ℂ)-tip)^(n+1) * f u

lemma zero_imag_deriv {f : ℝ → ℂ} {p : ℂ} {x : ℝ} (h : HasDerivAt f p x)
    (hr : ∀ u, (f u).im = 0) : p.im = 0 := by
  have hd : HasDerivAt (fun t => (f t).im) p.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  simp only [hr] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma Pole.derivative {f G : ℂ → ℂ} (h : Pole f n G) :
    Pole (deriv f) (n+1) (fun z => (z-tip)*deriv G z - (n+1:ℂ)*G z) := by
  refine ⟨fun u => (h.analytic u).deriv,fun u =>
    zero_imag_deriv (h.analytic u).differentiableAt.hasDerivAt.comp_ofReal h.real,?_,?_,?_⟩
  · intro z hz
    exact (((analyticAt_id.sub analyticAt_const).mul (h.numerator.deriv z hz)).sub
      (analyticAt_const.mul (h.numerator z hz)))
  · simp [h.nonzero,show (n:ℂ)+1 ≠ 0 by exact_mod_cast (Nat.succ_ne_zero n)]
  intro u
  have hD := (((hasDerivAt_id' (u:ℂ)).sub_const tip).fun_pow (n+1)).mul
    (h.analytic u).differentiableAt.hasDerivAt
  have hG := (h.numerator _ (real_mem u)).differentiableAt.hasDerivAt.comp_ofReal
  have he : (fun x : ℝ => G x) = fun x : ℝ => ((x:ℂ)-tip)^(n+1) * f x :=
    funext h.value
  rw [he] at hG
  rw [hG.unique hD.comp_ofReal,h.value]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

lemma Pole.higher {f G : ℂ → ℂ} (h : Pole f 0 G) (n : ℕ) :
    ∃ H, Pole (iteratedDeriv n f) n H := by
  induction n with
  | zero => exact ⟨G,by simpa using h⟩
  | succ n ih =>
    obtain ⟨H,hH⟩ := ih
    rw [iteratedDeriv_succ]
    exact ⟨_,hH.derivative⟩

end Kpz.ThermalState.Fusion
