import Kpz.Profile.WaveAngleLag
import Kpz.Profile.WaveAnglePath
import Kpz.Profile.WaveCommonBounds

/-!
# The angular loss of a paired shift

The geometric bound for the moments of the cut difference controls
the expected cosine defect when the squared momentum is below the
decay rate. At other momenta the boundedness of the cosine suffices.
A common full set is obtained for all rapidities and heights of the
shift, so that the bound can then be integrated along the strip.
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


variable [IsMarkovKernel κ] {ρ B c : ℝ}

omit [IsMarkovKernel κ] in
lemma penalty_measurable (i : RowIndex d) (u t : ℝ) (k : ℝ) :
    Measurable (fun w => A.penalty (k,w) i u t) :=
  measurable_const.sub (((A.measurable_H i u t).comp measurable_prodMk_left).cos)

lemma penalty_integrable (i : RowIndex d) (u t : ℝ) (k : ℝ) :
    Integrable (fun w => A.penalty (k,w) i u t) (κ k) := by
  refine (integrable_const (2:ℝ)).mono' (A.penalty_measurable _ _ _ _).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (A.penalty_nonneg _ _ _ _)]
  exact A.penalty_le _ _ _ _

theorem penalty_pointwise (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u t : ℝ) (ht : |t| < 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ l, let z := cutDifference Q i u 0 t (by simp) ht.le
      ‖⟪z,averaged z l⟫_ℂ‖ ≤ B/(1+ρ)^l) :
    ∀ᵐ k ∂brillouin, ∫ w, A.penalty (k,w) i u t ∂κ k ≤ (2+8*π*B)*Dk k^2/ρ := by
  have h := A.chord_bound hJ hq i u 0 t (by simp) ht hρ hρ' hb
  filter_upwards [h] with k hk
  by_cases hd : Dk k^2 ≤ ρ
  · have he (w : Ω) := A.penalty_chord (k,w) i u ht
    have hs := (hk hd).2
    simp_rw [← he,integral_const_mul] at hs
    have hr : 0 ≤ Dk k^2/ρ := by positivity
    rw [show (2+8*π*B)*Dk k^2/ρ = 2*(Dk k^2/ρ) + Dk k^2*(16*π*B/ρ)/2 by ring]
    linarith
  have h₂ := integral_mono (A.penalty_integrable i u t k) (integrable_const (2:ℝ))
    (fun w => A.penalty_le (k,w) i u t)
  rw [integral_const,probReal_univ,one_smul] at h₂
  refine h₂.trans ((le_div_iff₀ hρ).mpr ?_)
  nlinarith [show 0 ≤ 8*π*B*Dk k^2 by positivity]

omit [IsMarkovKernel κ] in
lemma shift_continuous (p : ℝ × Ω) (i : RowIndex d) :
    Continuous (fun y : ℝ × Ico (0:ℝ) 1 => A.H p i y.1 y.2) := by
  have hθ : ContinuousOn (A.θ p i) strip := (A.phase i p).lift.continuousOn
  let z := fun y : ℝ × Ico (0:ℝ) 1 => upperPoint y.1 y.2
  have hz : Continuous z := by unfold z upperPoint; fun_prop
  have ht (y : ℝ × Ico (0:ℝ) 1) : |(y.2:ℝ)| < 1 :=
    (abs_of_nonneg y.2.property.1).trans_lt y.2.property.2
  have h₁ : Continuous (fun y => A.θ p i (z y)) :=
    hθ.comp_continuous hz fun y => upper_mem_strip (ht y) _
  have h₂ : Continuous (fun y => A.θ p i (conj (z y))) :=
    hθ.comp_continuous (Complex.continuous_conj.comp hz) fun y => lower_mem_strip (ht y) _
  have h₃ : Continuous (fun y : ℝ × Ico (0:ℝ) 1 => A.θ p i (y.1:ℂ)) :=
    hθ.comp_continuous (Complex.continuous_ofReal.comp continuous_fst) fun _ => strip_real _
  exact Complex.continuous_re.comp ((h₁.add h₂).sub (continuous_const.mul h₃))

omit [IsMarkovKernel κ] in
theorem penalty_continuous (p : ℝ × Ω) (i : RowIndex d) :
    Continuous (fun y : ℝ × Ico (0:ℝ) 1 => A.penalty p i y.1 y.2) := by
  exact continuous_const.sub (Real.continuous_cos.comp (A.shift_continuous p i))

theorem penalty_all {R : RowIndex d → ℝ} (hJ : J.Physical) (hq : trace q = 0) (hc : 0 < c) (hc' : c ≤ 1)
    (hB : ∀ i, 0 ≤ R i)
    (hb : ∀ (i : RowIndex d) (u t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (l : ℕ),
      let s := (i.2:ℝ)+1
      let z := cutDifference Q i u 0 t (by simp) (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
      ‖⟪z,averaged z l⟫_ℂ‖ ≤ R i / (1 + c/((s+|u|)^2*(1+log s)))^l) :
    ∀ᵐ k ∂brillouin, ∀ (i : RowIndex d) (u t : ℝ), t ∈ Ico (0:ℝ) 1 →
      ∫ w, A.penalty (k,w) i u t ∂κ k ≤
        ((2+8*π*R i)/c) * Dk k^2 * ((i.2:ℝ)+1+|u|)^2 * (1+log ((i.2:ℝ)+1)) := by
  refine ae_all_iff.mpr fun i => ?_
  let s := (i.2:ℝ)+1
  have hs : 1 ≤ s := by unfold s; simp
  have hL := log_nonneg hs
  let f := fun (k : ℝ) (y : ℝ × Ico (0:ℝ) 1) (w : Ω) => A.penalty (k,w) i y.1 y.2
  let b := fun (k : ℝ) (y : ℝ × Ico (0:ℝ) 1) =>
    ((2+8*π*R i)/c) * Dk k^2 * (s+|y.1|)^2 * (1+log s)
  have hcont (k) : Continuous (b k) :=
    (continuous_const.mul ((continuous_const.add continuous_fst.abs).pow 2)).mul continuous_const
  have h (y : ℝ × Ico (0:ℝ) 1) :
      ∀ᵐ k ∂brillouin, y ∈ univ →
        Integrable (f k y) (κ k) ∧ ∫ w, f k y w ∂κ k ≤ b k y := by
    have hy := y.2.property
    have hw : 1 ≤ (s+|y.1|)^2 := one_le_pow₀ (by linarith [abs_nonneg y.1])
    have hv : 1 ≤ (s+|y.1|)^2*(1+log s) := one_le_mul_of_one_le_of_one_le hw (by linarith)
    have hp : 0 < (s+|y.1|)^2*(1+log s) := by linarith
    have ht := (abs_of_nonneg hy.1).trans_lt hy.2
    have hu := A.penalty_pointwise hJ hq i y.1 y.2 ht (div_pos hc hp)
      (div_le_one_of_le₀ (hc'.trans hv) hp.le) (hB i) (hb i y.1 y.2 hy)
    filter_upwards [hu] with k hk _
    refine ⟨A.penalty_integrable _ _ _ _,hk.trans_eq ?_⟩
    unfold b
    rw [div_div_eq_mul_div]
    ring
  have he := simultaneous_bound (fun k => κ k) f b (fun _ => univ)
    (fun k y => A.penalty_measurable _ _ _ _) (fun k y w => A.penalty_nonneg _ _ _ _)
    (fun k w => A.penalty_continuous (k,w) i) hcont (fun _ => isOpen_univ) h
  filter_upwards [he] with k hk u t ht
  exact (hk (u,⟨t,ht⟩) (mem_univ _)).2

end Continuation
end JointRows
end Kpz.Profile.Cut
