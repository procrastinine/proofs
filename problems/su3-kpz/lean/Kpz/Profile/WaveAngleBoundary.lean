import Kpz.Profile.WaveAngleEstimate

/-!
# An explicit bound for the sine defect

The only input from real or paired gates, besides the physical
representation, is a uniform bound for the expected chord error.
The scale at which the logarithm is linearized is chosen once for
the whole interval of imaginary shifts.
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


variable [IsMarkovKernel κ] {k B K T t : ℝ} {i : RowIndex d}

theorem lift_boundary_at {M : ℝ} (hM : 1 ≤ M) (he : A.RowEnergy k i B) (hB : 0 ≤ B)
    (u : ℝ) (hT : 0 ≤ T) (hT' : T < 1)
    (hk : ∀ t ∈ Ioc 0 T, ∫ w, A.penalty (k,w) i u t ∂κ k ≤ K) :
    let s := (i.2:ℝ)+1
    Integrable (fun w => Angle.defect (A.H (k,w) i u T)) (κ k) ∧
    ∫ w, |Angle.defect (A.H (k,w) i u T)| ∂κ k ≤
      8 * ((log (M/(1-T)) + 2)*K + 16*B*(s+|u|)^2/M) * (-log (1-T)) := by
  intro s
  have hM' : 0 < M := by linarith
  have hd : 0 < 1 - T := by linarith
  let L := M/(1-T)
  have hL : 1 ≤ L := (le_div_iff₀ hd).mpr (by nlinarith)
  have hL' : 0 < L := by linarith
  have hm : Measurable (fun w => A.H (k,w) i u T) :=
    (A.measurable_H i u T).comp measurable_prodMk_left
  refine Angle.integrate_variation hT hT' (g := fun w => A.variation (k,w) i u)
    (A.measurable_variation k i u) (hm.sub hm.sin)
    (fun w => A.lift_integral (k,w) i u hT hT') ?_
  intro t ht
  obtain ⟨hi,h⟩ := A.variation_bound he hB u ht.1.le (ht.2.trans_lt hT') hL (hk t ht)
  refine ⟨hi,h.trans ?_⟩
  have ht' : 0 < 1-t := by linarith [ht.2]
  have h₁ : 2/L * (8*B * (s+|u|)^2/(1-t)) ≤ 16*B*(s+|u|)^2/M := by
    calc
      _ ≤ 2/L * (8*B * (s+|u|)^2/(1-T)) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hd (by linarith [ht.2])) (by positivity)
      _ = _ := by unfold L; field_simp; ring
  have hr : 0 < Angle.radius t := Angle.radius_pos (by linarith)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁)
    (by positivity : 0 ≤ 2 / Angle.radius t)).trans_eq ?_
  unfold L Angle.radius
  rw [div_div_eq_mul_div,div_mul_eq_mul_div]
  ring

theorem lift_boundary (he : A.RowEnergy k i B) (hB : 0 ≤ B)
    (u : ℝ) (hT : 0 ≤ T) (hT' : T < 1)
    (hk : ∀ t ∈ Ioc 0 T, ∫ w, A.penalty (k,w) i u t ∂κ k ≤ K) :
    let s := (i.2:ℝ)+1
    Integrable (fun w => Angle.defect (A.H (k,w) i u T)) (κ k) ∧
    ∫ w, |Angle.defect (A.H (k,w) i u T)| ∂κ k ≤
      8 * ((log (s^2/(1-T)) + 2)*K + 16*B*(s+|u|)^2/s^2) * (-log (1-T)) := by
  exact A.lift_boundary_at (M := ((i.2:ℝ)+1)^2) (one_le_pow₀ (by simp))
    he hB u hT hT' hk

end Continuation
end JointRows
end Kpz.Profile.Cut
