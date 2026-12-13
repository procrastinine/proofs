import Kpz.Profile.WaveContactCommon
import Kpz.Profile.WaveIncrementSegment

/-!
# A real phase bound with the same uniform constant

Along the segment from v to u the absolute rapidity is bounded
by the larger endpoint. Consequently, passing from the chords of
the multiplier to its lifted phase does not enlarge the constant.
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


variable [IsMarkovKernel κ]



private lemma abs_segment (u v t : ℝ) (ht : t ∈ Icc 0 1) :
    |Angle.between u v t| ≤ max |u| |v| := by
  rw [Angle.between]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_right |u| |v|)
    (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left (le_max_left |u| |v|) ht.1)).trans_eq ?_
  ring

def RealPhaseControl (k : ℝ) : Prop :=
  ∀ (i : RowIndex d), d ≤ i.2+1 → ∀ u v : ℝ,
    Integrable (fun z => ‖A.θ (k,z) i u - A.θ (k,z) i v‖^2) (κ k) ∧
    (∫ z, ‖A.θ (k,z) i u - A.θ (k,z) i v‖^2 ∂κ k) ≤
      800000*d*Dk k^2*((i.2:ℝ)+1+max |u| |v|)^2*log (2*((i.2:ℝ)+1))*|u-v|^2

omit [IsMarkovKernel κ] in
theorem phase_from_width {k : ℝ} (h : A.WidthControl k) : A.RealPhaseControl k := by
  intro i hs u v
  let H := fun (z : Ω) (t : ℝ) => (A.θ (k,z) i (Angle.between u v t)).re
  have he (z : Ω) (t : ℝ) : (H z t:ℂ) = A.θ (k,z) i (Angle.between u v t) :=
    Complex.ext rfl ((A.phase i (k,z)).real _).symm
  have hm (t : ℝ) : Measurable (fun z => H z t) := by
    have h₀ : Measurable (fun z : Ω => ((k,z),(i,((Angle.between u v t):ℂ)))) :=
      measurable_prodMk_left.prodMk measurable_const
    exact (A.measurable_θ.comp h₀).re
  have hc (z : Ω) : Continuous (H z) :=
    Complex.continuous_re.comp (((A.phase i (k,z)).lift.continuousOn.comp_continuous
      Complex.continuous_ofReal strip_real).comp (show Continuous (Angle.between u v)
        by unfold Angle.between; fun_prop))
  have h₁ (z : Ω) (t : ℝ) : Angle.unit (H z t) = A.F (k,z) i (Angle.between u v t) := by
    rw [Angle.unit,he,mul_comm]
    exact (A.phase i (k,z)).exponential _ (strip_real _)
  have h₂ (z : Ω) : (H z 1 - H z 0)^2 = ‖A.θ (k,z) i u - A.θ (k,z) i v‖^2 := by
    rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,he,he]
    simp [Angle.between]
  simp_rw [← h₂]
  apply Angle.polygon_lift ((hm _).sub (hm _)) (.of_forall fun z => (hc z).continuousOn)
  intro r j hj
  rw [Finset.mem_range] at hj
  let x := Angle.between u v (Angle.mesh 1 r (j+1))
  let y := Angle.between u v (Angle.mesh 1 r j)
  have hx : |x| ≤ max |u| |v| := abs_segment _ _ _ (Angle.mesh_mem zero_lt_one hj)
  have hy : |y| ≤ max |u| |v| := abs_segment _ _ _ (Angle.mesh_mem zero_lt_one hj.le)
  have hg : x-y = (u-v)/((r:ℝ)+1) := by
    unfold x y Angle.between Angle.mesh
    rw [Nat.cast_succ]
    ring
  have hf := h i i.2 hs le_rfl (Nat.le_succ _) x y
  simp only [sub_self,zero_add,Prod.mk.eta] at hf
  simp only [Angle.polygon,h₁]
  refine ⟨hf.1,hf.2.trans ?_⟩
  have hl : 0 ≤ log (2*((i.2:ℝ)+1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i.2])
  rw [hg,abs_div,abs_of_pos (by positivity : (0:ℝ) < r+1)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : 0 ≤ (i.2:ℝ)+1+max |x| |y|) (add_le_add_right (max_le hx hy) _) 2)
      (by positivity : 0 ≤ 800000*d*Dk k^2)) hl) (sq_nonneg _)).trans_eq ?_
  rw [div_pow]
  ring

theorem uniform_increments : ∀ᵐ k ∂brillouin,
    A.WidthControl k ∧ A.HeightControl k ∧ A.RealPhaseControl k := by
  filter_upwards [A.width_control,A.height_control] with k hw hh
  exact ⟨hw,hh,A.phase_from_width hw⟩

end Continuation
end JointRows
end Kpz.Profile.Cut
