import Kpz.Profile.JetPairing
import Kpz.Profile.WaveIncrements

/-!
# The cost of comparing neighbouring rectangular rows

For a change of height the distance to the identity suffices.
Its extra factor of the width squared is compensated by the probability
of a change of height in the two-channel identity.
-/
noncomputable section
open Real Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate Topology
namespace Kpz.Profile.Cut
open Kpz.LaxFamily Scatter.Cell Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {J : JointRows hS q Q κ}

namespace JointRows.Continuation
open Jet
variable (A : J.Continuation)


def RiskEstimate (C k : ℝ) : Prop :=
  ∀ (i : RowIndex d) (u : ℝ), let s := (i.2:ℝ)+1
    Integrable (fun z => A.risk (k,z) i u) (κ k) ∧
    (∫ z, A.risk (k,z) i u ∂κ k) ≤ C * Dk k^2 * (s+|u|)^2 * log (2*s)

lemma real_size (hJ : J.Physical) :
    ∀ᵐ k ∂brillouin, ∀ (i : RowIndex d) (u : ℝ), let s := (i.2:ℝ)+1
      Integrable (fun z => ‖A.F (k,z) i u - 1‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i u - 1‖^2 ∂κ k) ≤
        Innovation.complexBound Q * Dk k^2 * s^2 * (s+|u|)^2 := by
  filter_upwards [A.complex_error_all hJ] with k hk i u
  simpa using hk i u (strip_real u)

lemma risk_integrable (k : ℝ) (i : RowIndex d) (u : ℝ) (a s : ℕ) :
    Integrable (fun z => ‖A.extended (k,z) a s u - A.F (k,z) i u‖^2) (κ k) := by
  have hm : Measurable (fun z => A.extended (k,z) a s u) :=
    (A.measurable_extended a s).comp (measurable_const.prodMk measurable_prodMk_left)
  have hf : Measurable (fun z => A.F (k,z) i u) :=
    (A.measurable_fibre k i).comp measurable_prodMk_right
  refine (integrable_const (2^2:ℝ)).mono'
    ((hm.sub hf).norm.pow_const _).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact (norm_sub_le _ _).trans (by rw [A.extended_unit,A.unit]; norm_num)

private lemma risk_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {g f : α → ℂ}
    {B : ℝ} (hf : Integrable (fun z => ‖f z - 1‖^2) μ)
    (hg : Integrable (fun z => ‖g z - 1‖^2) μ)
    (hi : Integrable (fun z => ‖g z - f z‖^2) μ)
    (hb : (∫ z, ‖f z - 1‖^2 ∂μ) ≤ B)
    (hb' : (∫ z, ‖g z - 1‖^2 ∂μ) ≤ B) :
    (∫ z, ‖g z - f z‖^2 ∂μ) ≤ 4*B := by
  have hm : (∫ z, ‖g z - f z‖^2 ∂μ) ≤
      ∫ z, 2*(‖g z - 1‖^2 + ‖f z - 1‖^2) ∂μ := by
    apply integral_mono hi ((hg.add hf).const_mul _)
    intro z
    dsimp
    have ht := norm_sub_le_norm_sub_add_norm_sub (g z) 1 (f z)
    rw [norm_sub_rev (1:ℂ)] at ht
    nlinarith [sq_nonneg (‖g z-1‖-‖f z-1‖),sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr ht]
  rw [integral_const_mul,integral_add hg hf] at hm
  linarith

theorem risk_estimate (hJ : J.Physical) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ k ∂brillouin, A.RiskEstimate C k := by
  obtain ⟨C,hC,h⟩ := A.increments
  let B := Innovation.complexBound Q
  have hB : 0 ≤ B := Innovation.complexBound_nonneg Q
  refine ⟨2*C + (2+16*(d:ℝ)^2)*B,by positivity,?_⟩
  filter_upwards [A.real_size hJ,h] with k he hi i u s
  let D := Dk k^2 * (s+|u|)^2
  let r := Scatter.verticalWeight d (height i.1) (i.2+1)
  let F := fun a n => ∫ z, ‖A.extended (k,z) a n u - A.F (k,z) i u‖^2 ∂κ k
  have hD : 0 ≤ D := by unfold D; positivity
  have hs : 1 ≤ s := by simp [s]
  have hl := (Angle.log_scale hs).1
  have hp : 0 < log (2*s) := by linarith
  have hr : 0 ≤ r := (weight_mem i).1
  have hr' : r ≤ 1 := (weight_mem i).2
  have he' : (∫ z, ‖A.F (k,z) i u - 1‖^2 ∂κ k) ≤ B*D*s^2 :=
    (he i u).2.trans_eq (by unfold B D s; ring)
  have hv (a : ℕ) : F a (i.2+1) ≤ 4 * (B*D*s^2) := by
    refine risk_add (he i u).1 ?_ (A.risk_integrable k i u a (i.2+1)) he' ?_
    · by_cases ha : 1 ≤ a ∧ a < d
      · simpa only [extended,dite_eq_left (show 1 ≤ a ∧ a < d ∧ 1 ≤ i.2+1 by omega),
          Nat.add_sub_cancel] using (he (⟨a-1,by omega⟩,i.2) u).1
      · simp [A.extended_boundary _ (a := a) (s := i.2+1) (by omega)]
    · by_cases ha : 1 ≤ a ∧ a < d
      · simp only [extended,dite_eq_left (show 1 ≤ a ∧ a < d ∧ 1 ≤ i.2+1 by omega),
          Nat.add_sub_cancel]
        exact (he (⟨a-1,by omega⟩,i.2) u).2.trans_eq (by unfold B D s; ring)
      · simp only [A.extended_boundary _ (a := a) (s := i.2+1) (by omega), sub_self,
          norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
        positivity
  have hplus : F (height i.1) (i.2+1+1) ≤ C * D * log (2*s) := by
    unfold F
    simp only [height,show ∀ z, A.extended (k,z) (i.1.val+1) (i.2+1+1) u =
      A.F (k,z) (i.1,i.2+1) u from fun z => A.extended_index _ (i.1,i.2+1) _]
    simp_rw [norm_sub_rev (A.F _ (i.1,i.2+1) _)]
    exact (hi i u u).2.trans_eq (by unfold D s; ring)
  have hminus : F (height i.1) (i.2+1-1) ≤ (C+2*B) * D * log (2*s) := by
    rcases i with ⟨a,m⟩
    cases m with
    | zero =>
      simp only [F,Nat.add_sub_cancel,A.extended_boundary _ (Or.inr (Or.inr rfl))]
      simp_rw [norm_sub_rev (1:ℂ)]
      refine he'.trans ?_
      have hs' : s = 1 := by simp [s]
      rw [hs']
      rw [hs'] at hl hp
      calc
        _ = 2*B*D*(1/2) := by ring
        _ ≤ (C+2*B)*D*log (2*1) := by
          apply mul_le_mul _ hl (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hD
    | succ m =>
      simp only [F,Nat.add_sub_cancel,height,
        show ∀ z, A.extended (k,z) (a.val+1) (m+1) u =
          A.F (k,z) (a,m) u from fun z => A.extended_index _ (a,m) _]
      refine (hi (a,m) u u).2.trans ?_
      simp only [D,s,mul_assoc,Nat.cast_add,Nat.cast_one]
      have hl' : 0 ≤ log (2*((m:ℝ)+1)) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
      gcongr <;> linarith
  obtain ⟨hint,hmix⟩ := mix_integral i (g := fun z a n =>
    ‖A.extended (k,z) a n u - A.F (k,z) i u‖^2) (A.risk_integrable k i u)
  refine ⟨hint,hmix.le.trans ?_⟩
  change (1-r)*(F (height i.1) (i.2+1-1)+F (height i.1) (i.2+1+1)) +
    r*(F (height i.1-1) (i.2+1)+F (height i.1+1) (i.2+1)) ≤ _
  have hhor := (add_le_add hminus hplus)
  have hvert := add_le_add (hv (height i.1-1)) (hv (height i.1+1))
  refine (add_le_add (mul_le_mul_of_nonneg_left hhor (by linarith : 0 ≤ 1-r))
    (mul_le_mul_of_nonneg_left hvert hr)).trans ?_
  have hrw : r*s^2 ≤ (d:ℝ)^2 := weight_cost i
  have hc := mul_le_mul_of_nonneg_left hrw (mul_nonneg hB hD)
  have hlb := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (d:ℝ)^2 * B * D)
  have hrb := mul_nonneg hr (by positivity :
    0 ≤ (C+2*B)*D*log (2*s)+C*D*log (2*s))
  rw [mul_assoc _ (Dk k^2)]
  change _ ≤ (2*C + (2+16*(d:ℝ)^2)*B)*D*log (2*s)
  linarith


end JointRows.Continuation
end Kpz.Profile.Cut
