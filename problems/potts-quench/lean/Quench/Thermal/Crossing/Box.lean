module

public import Quench.Three.Contour.HarmonicBox
public import Quench.Protocol.Normal

/-!
# Propagation between two exponentially accurate vertical edges
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real
open Potts.HarmonicBox

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

def quadraticBound (B c R t : ℝ) (z : ℂ) : ℂ :=
  (Real.log B:ℂ) - c - R*(z-t*I)^2

theorem quadratic_re (B c R t : ℝ) (z : ℂ) :
    (quadraticBound B c R t z).re = Real.log B - c - R*(z.re^2 - (z.im-t)^2) := by
  simp [quadraticBound,sq,mul_re,mul_im]

theorem quadratic_upper (hB : 0 < B) (c R : ℝ) :
    Real.exp (quadraticBound B c R t z).re =
      B * Real.exp (-c-R*(z.re^2-(z.im-t)^2)) := by
  rw [quadratic_re,show Real.log B-c-R*(z.re^2-(z.im-t)^2) =
    Real.log B+(-c-R*(z.re^2-(z.im-t)^2)) by ring,Real.exp_add,Real.exp_log hB]

/-- Smallness propagates to the whole middle line of a rectangle. The
width can be chosen after the height and the allowed growth are fixed. -/
theorem bridge_rectangle {F : ℂ → ℂ} {R : ℝ}
    (hB : 0 < B) (hR : 0 ≤ R) (hr : R*r^2 ≤ d/2) (ha : C+d ≤ R*a^2)
    (hd : ∀ w ∈ box (-r) r (t-a) (t+a), DifferentiableAt ℂ F w)
    (hs : ∀ w ∈ box (-r) r (t-a) (t+a), |w.re|=r → ‖F w‖ ≤ B * Real.exp (-d))
    (ht : ∀ w ∈ box (-r) r (t-a) (t+a), ‖F w‖ ≤ B * Real.exp C)
    (hz : |z.re| ≤ r) (hi : z.im = t) (h : 0 ≤ a) :
    ‖F z‖ ≤ B * Real.exp (-(d/2)) := by
  have hu : z ∈ box (-r) r (t-a) (t+a) :=
    ⟨(abs_le.mp hz).1,(abs_le.mp hz).2,by linarith,by linarith⟩
  refine le_trans (maximum (g := quadraticBound B (d/2) R t) hd
    (by unfold quadraticBound;fun_prop) ?_ hu) ?_
  · intro w hw he
    rw [quadratic_upper hB]
    have hs' : R*w.re^2 ≤ d/2 := (mul_le_mul_of_nonneg_left
      (sq_le_sq' hw.1 hw.2.1) hR).trans hr
    rcases he with hm|hm|hm|hm
    · refine (hs w hw (by rw [hm,abs_neg,abs_of_nonneg (by linarith [abs_nonneg z.re])])).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [mul_nonneg hR (sq_nonneg (w.im-t))])) hB.le
    · refine (hs w hw (by rw [hm,abs_of_nonneg (by linarith [abs_nonneg z.re])])).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [mul_nonneg hR (sq_nonneg (w.im-t))])) hB.le
    · refine (ht w hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
      rw [hm,show t-a-t = -a by ring,neg_sq]
      linarith
    refine (ht w hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    rw [hm,add_sub_cancel_left]
    linarith
  rw [quadratic_upper hB,hi,sub_self,sq (0:ℝ),zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_self _ (mul_nonneg hR (sq_nonneg _)))) hB.le

theorem rectangle_constants (ha : 0 < a) (hd : 0 < d) (hC : 0 < C) :
    ∃ R r : ℝ, 0 < R ∧ r ∈ Set.Ioc 0 1 ∧ R*r^2 ≤ d/2 ∧ C+d ≤ R*a^2 := by
  let R := (C+d)/a^2
  have hp : 0 < R := by unfold R;positivity
  have h : 0 < Real.sqrt (d/2/R) := by positivity
  refine ⟨R,min 1 (Real.sqrt (d/2/R)),hp,⟨lt_min one_pos h,min_le_left _ _⟩,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ hp]
    exact (sq_le_sq' (by linarith [lt_min one_pos h]) (min_le_right 1 _)).trans
      (Real.sq_sqrt (by positivity)).le
  exact (div_mul_cancel₀ _ (by positivity : a^2 ≠ 0)).ge

end Quench.Thermal
end
