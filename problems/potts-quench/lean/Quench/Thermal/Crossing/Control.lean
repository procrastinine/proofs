module

public import Quench.Thermal.Crossing.Box

/-!
# From transverse positivity and two orientations to uniform interior estimates
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real
open Potts.HarmonicBox

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

/-- One orientation of a rectangular torus gives a holomorphic function
on a strip, with at most exponential growth in the aspect index n.
In the other orientation the exterior approaches its vacuum exponentially
on each vertical line to the right or left of the axis. -/
structure RotatedTraces (F : ℕ → ℝ → ℂ → ℂ) (V : ℝ → ℂ → ℂ) : Prop where
  holomorphic : ∀ n θ z, |z.im| + |π-θ| < π → |z.re| ≤ 1 → DifferentiableAt ℂ (F n θ) z
  positive : ∀ n θ t, |t| + |π-θ| < π →
    (F n θ (t*I)).im = 0 ∧ 0 ≤ (F n θ (t*I)).re
  growth : ∀ a : ℝ, a ∈ Set.Ioo 0 π → ∃ C : ℝ, 0 < C ∧
    ∀ n θ z, |z.im| + |π-θ| ≤ a → |z.re| ≤ 1 →
      ‖F n θ z‖ ≤ C * Real.exp (C*n)
  exterior : ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, r ∈ Set.Ioc 0 1 → ∃ B : ℝ, 0 < B ∧
    ∀ n θ z, |z.im| + |π-θ| < π → |z.re|=r →
      ‖F n θ z - V θ (if 0 < z.re then z else -z)‖ ≤ B * Real.exp (-d*n)

variable {V : ℝ → ℂ → ℂ} {F : ℕ → ℝ → ℂ → ℂ} {θ : ℝ}

def extended (F : ℕ → ℝ → ℂ → ℂ) (θ : ℝ) (z : ℂ) := atTop.limUnder fun n => F n θ z

theorem inner_box (hz : z ∈ box (-r) r (t-a) (t+a)) :
    |z.re| ≤ r ∧ |z.im| ≤ |t| + a := by
  refine ⟨abs_le.mpr ⟨hz.1,hz.2.1⟩,abs_le.mpr ?_⟩
  constructor <;> linarith [neg_le_abs t,le_abs_self t,hz.2.2.1,hz.2.2.2]

namespace RotatedTraces

variable (H : RotatedTraces F V)
include H

theorem geometric (ha : a ∈ Set.Ioo 0 π) :
    ∃ r B q : ℝ, r ∈ Set.Ioc 0 1 ∧ 0 < B ∧ 0 < q ∧ q < 1 ∧
      ∀ θ z, |z.im| + |π-θ| ≤ a → |z.re| ≤ r →
        ∀ n : ℕ, dist (F n θ z) (F (n+1) θ z) ≤ B * q^n := by
  obtain ⟨b,hab,hb⟩ := exists_between ha.2
  obtain ⟨C,hC,hg⟩ := H.growth b ⟨ha.1.trans hab,hb⟩
  obtain ⟨d,hd,he⟩ := H.exterior
  obtain ⟨R,r,hR,hr,hr',h₀⟩ := rectangle_constants (sub_pos.mpr hab) hd hC
  obtain ⟨D,hD,hv⟩ := he r hr
  let A := max (D+D) (C + C*Real.exp C)
  have hA : 0 < A := lt_max_of_lt_left (by positivity)
  have h₁ : D+D ≤ A := le_max_left _ _
  have h₂ : C + C*Real.exp C ≤ A := le_max_right _ _
  refine ⟨r,A,Real.exp (-(d/2)),hr,hA,Real.exp_pos _,Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (half_pos hd)),?_⟩
  intro θ z hz hx n
  have hbox (w : ℂ) (hw : w ∈ box (-r) r (z.im-(b-a)) (z.im+(b-a))) :
      |w.im|+|π-θ| ≤ b ∧ |w.re| ≤ 1 :=
    ⟨by linarith [(inner_box hw).2],(inner_box hw).1.trans hr.2⟩
  rw [dist_eq_norm,← Real.exp_nat_mul,show (n:ℝ)* -(d/2) = -(d*n/2) by ring]
  refine bridge_rectangle (F := fun w => F n θ w - F (n+1) θ w)
    (R := R*n) (C := C*n) hA (by positivity) ?_ (a := b-a) ?_ ?_ ?_ ?_ hx rfl (by linarith)
  · linarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) n)]
  · linarith [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) n)]
  · intro w hw
    have ⟨hp,hq⟩ := hbox w hw
    exact (H.holomorphic n θ w (hp.trans_lt hb) hq).sub
      (H.holomorphic (n+1) θ w (hp.trans_lt hb) hq)
  · intro w hw hside
    have h' := (hbox w hw).1.trans_lt hb
    have him := hv (n+1) θ w h' hside
    rw [Nat.cast_add,Nat.cast_one] at him
    have h₃ := him.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show -d*(n+1) ≤ -d*n by linarith)) hD.le)
    rw [neg_mul] at h₃
    have h₄ := hv n θ w h' hside
    rw [neg_mul] at h₄
    have hu := norm_sub_le_norm_sub_add_norm_sub (F n θ w)
      (V θ (if 0 < w.re then w else -w)) (F (n+1) θ w)
    rw [norm_sub_rev (V θ _) (F (n+1) θ w)] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
    rw [add_mul]
    exact hu.trans (add_le_add h₄ h₃)
  intro w hw
  have ⟨hp,hq⟩ := hbox w hw
  have h₃ := hg (n+1) θ w hp hq
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add] at h₃
  refine (norm_sub_le _ _).trans ((add_le_add (hg n θ w hp hq) h₃).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)))
  exact le_of_eq (by ring)

end RotatedTraces

end Quench.Thermal
end
