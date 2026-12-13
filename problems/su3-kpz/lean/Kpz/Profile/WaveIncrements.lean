import Kpz.Profile.WaveIncrementRows
import Kpz.Profile.WaveIncrementSegment

/-!
# Increments of a rectangular row

Along real rapidities the lifted phase has the same mean-square
regularity as its exponential. For a step in width the two rows
have no common choice of phase, so we compare their exponentials.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


def Increments (C k : ℝ) : Prop :=
  ∀ (i : RowIndex d) (u v : ℝ),
    let s := (i.2:ℝ)+1
    (Integrable (fun z => ‖A.θ (k,z) i u - A.θ (k,z) i v‖^2) (κ k) ∧
      (∫ z, ‖A.θ (k,z) i u - A.θ (k,z) i v‖^2 ∂κ k) ≤
        C*Dk k^2*(s+|u|+|v|)^2*log (2*s)*|u-v|^2) ∧
    (∫ z, ‖A.F (k,z) i u - A.F (k,z) (i.1,i.2+1) u‖^2 ∂κ k) ≤
      C*Dk k^2*(s+|u|)^2*log (2*s)

theorem Increments.of_chords {C k : ℝ} (hC : 0 < C) (h : A.Chords C k) :
    A.Increments (4*C) k := by
  intro i u v s
  have hs : 1 ≤ s := by simp [s]
  have hl : 0 ≤ log (2*s) := log_nonneg (by linarith)
  constructor
  · let H := fun (z : Ω) (t : ℝ) => (A.θ (k,z) i t).re
    have he (z : Ω) (t : ℝ) : (H z t:ℂ) = A.θ (k,z) i t :=
      Complex.ext rfl ((A.phase i (k,z)).real t).symm
    have hm (t : ℝ) : Measurable (fun z => H z t) := by
      have h₀ : Measurable (fun z : Ω => ((k,z),(i,(t:ℂ)))) :=
        measurable_prodMk_left.prodMk measurable_const
      exact (A.measurable_θ.comp h₀).re
    have hc (z : Ω) : Continuous (H z) := Complex.continuous_re.comp
      ((A.phase i (k,z)).lift.continuousOn.comp_continuous Complex.continuous_ofReal strip_real)
    have h₁ (z : Ω) (t : ℝ) : Angle.unit (H z t) = A.F (k,z) i t := by
      rw [Angle.unit,he,mul_comm]
      exact (A.phase i (k,z)).exponential t (strip_real t)
    have h₂ (z : Ω) : (H z u - H z v)^2 = ‖A.θ (k,z) i u - A.θ (k,z) i v‖^2 := by
      rw [← he,← he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hb (u v : ℝ) : Integrable (fun z => ‖Angle.unit (H z u) - Angle.unit (H z v)‖^2) (κ k) ∧
        (∫ z, ‖Angle.unit (H z u) - Angle.unit (H z v)‖^2 ∂κ k) ≤
          (C*Dk k^2*log (2*s))*(s+|u|+|v|)^2*|u-v|^2 := by
      simp only [h₁]
      have h₃ := h i i.2 le_rfl (Nat.le_succ _) u v
      simp only [sub_self,zero_add,Prod.mk.eta] at h₃
      exact ⟨h₃.1,h₃.2.trans_eq (by unfold s; ring)⟩
    have h₃ := Angle.segment_lift (zero_le_one.trans hs)
      (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hl) hm hc hb u v
    simp only [h₂] at h₃
    exact ⟨h₃.1,h₃.2.trans_eq (by ring)⟩
  have h₃ := (h i (i.2+1) (Nat.le_succ _) le_rfl u u).2
  rw [Nat.cast_succ,add_sub_cancel_left,sub_self,abs_zero,add_zero,one_pow,mul_one] at h₃
  refine h₃.trans ?_
  have hw : s+|u|+|u| ≤ 2*(s+|u|) := by linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith [abs_nonneg u]) hw 2) (by positivity : 0 ≤ C*Dk k^2)) hl).trans_eq ?_
  ring

theorem increments [IsMarkovKernel κ] :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ k ∂brillouin, A.Increments C k := by
  obtain ⟨C,hC,h⟩ := A.chords_simultaneous
  exact ⟨4*C,by positivity,h.mono fun _ hk => Increments.of_chords A hC hk⟩

end Continuation
end JointRows
end Kpz.Profile.Cut
