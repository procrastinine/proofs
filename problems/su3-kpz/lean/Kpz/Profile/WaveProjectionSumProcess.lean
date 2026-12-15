module

public import Kpz.Profile.WaveProjectionSumJensen
public import Mathlib.Probability.Process.Filtration

/-!
# A filtration of random projections

After i observations the predictable remainder is the conditional
expectation of the projections still to be observed. The tower
property gives the exact recursion for the second input to the
trace potential.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

open MeasureTheory Set Filter

variable {m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

def past (P : Fin m → Ω → Operator n) (i : ℕ) :=
  ∑ j : Fin m with j.val < i, P j

def future (P : Fin m → Ω → Operator n) (i : ℕ) :=
  ∑ j : Fin m with i ≤ j.val, P j

def predict (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (P : Fin m → Ω → Operator n) (i : ℕ) :=
  μ[future P i | ℱ i]

def input (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (P : Fin m → Ω → Operator n) (i : ℕ) :=
  fun w => 1 + predict μ ℱ P i w

structure Observed (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (P : Fin m → Ω → Operator n) : Prop where
  planes : ∀ᵐ w ∂μ, Planes (fun i => P i w)
  adapted : ∀ j, StronglyMeasurable[ℱ (j.val+1)] (P j)

variable {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {P : Fin m → Ω → Operator n}

omit mΩ in
lemma past_zero : past P 0 = 0 := by simp [past]

omit mΩ in
lemma past_end : past P m = ∑ j : Fin m, P j := by
  simp [past]

omit mΩ in
lemma past_step (j : Fin m) : past P (j.val+1) = past P j.val + P j := by
  have hs : Finset.univ.filter (fun i : Fin m => i.val < j.val+1) =
      insert j (Finset.univ.filter fun i : Fin m => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    omega
  unfold past
  rw [hs,Finset.sum_insert (by simp),add_comm]

omit mΩ in
lemma future_step (j : Fin m) : future P j.val = future P (j.val+1) + P j := by
  have hs : Finset.univ.filter (fun i : Fin m => j.val ≤ i.val) =
      insert j (Finset.univ.filter fun i : Fin m => j.val+1 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    omega
  unfold future
  rw [hs,Finset.sum_insert (by simp),add_comm]

lemma predict_end : predict μ ℱ P m = 0 := by
  have he : future P m = 0 := by simp [future,not_le.mpr (Fin.isLt _)]
  rw [predict,he,condExp_zero]

lemma measurable_input (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (P : Fin m → Ω → Operator n) (i : ℕ) :
    AEStronglyMeasurable (input μ ℱ P i) μ :=
  aestronglyMeasurable_const.add integrable_condExp.aestronglyMeasurable

lemma integrable_augmented (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (P : Fin m → Ω → Operator n) (i : ℕ) :
    Integrable (input μ ℱ P i) μ :=
  (integrable_const _).add integrable_condExp

namespace Observed

variable (h : Observed μ ℱ P)

include h in
lemma projection (j : Fin m) : ∀ᵐ w ∂μ, IsStarProjection (P j w) := by
  filter_upwards [h.planes] with w hw
  exact ⟨hw.idempotent j,hw.hermitian j⟩

include h in
lemma past_measurable (i : ℕ) : StronglyMeasurable[ℱ i] (past P i) :=
  Finset.stronglyMeasurable_sum _ fun j hj =>
    (h.adapted j).mono (ℱ.mono (Finset.mem_filter.mp hj).2)

include h in
lemma past_bounds (i : ℕ) :
    ∀ᵐ w ∂μ, past P i w ∈ Icc 0 ((m:ℝ) • (1 : Operator n)) := by
  filter_upwards [h.planes] with w hw
  have hp (j : Fin m) : IsStarProjection (P j w) := ⟨hw.idempotent j,hw.hermitian j⟩
  rw [past,Finset.sum_apply]
  refine ⟨Finset.sum_nonneg (fun j _ => (hp j).nonneg),?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ =>
    (hp j).nonneg)).trans ?_
  simpa [Nat.cast_smul_eq_nsmul] using (Finset.sum_le_sum (s:=Finset.univ) fun j _ => (hp j).le_one)

include h in
lemma input_lower (i : ℕ) : ∀ᵐ w ∂μ, 1 ≤ input μ ℱ P i w := by
  have ht : 0 ≤ᵐ[μ] future P i := by
    filter_upwards [h.planes] with w hw
    have hp (j : Fin m) : IsStarProjection (P j w) := ⟨hw.idempotent j,hw.hermitian j⟩
    rw [future,Finset.sum_apply]
    exact Finset.sum_nonneg (fun j _ => (hp j).nonneg)
  filter_upwards [condExp_nonneg (m:=ℱ i) ht] with w hw
  exact le_add_of_nonneg_right hw

variable [IsFiniteMeasure μ]

include h in
lemma integrable (j : Fin m) : Integrable (P j) μ := by
  apply (integrable_const ‖(1 : Operator n)‖).mono'
    ((h.adapted j).mono (ℱ.le _)).aestronglyMeasurable
  filter_upwards [h.projection j] with w hw
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hw.le_one hw.nonneg

include h in
lemma tower (j : Fin m) :
    μ[input μ ℱ P (j.val+1) + P j | ℱ j.val] =ᵐ[μ] input μ ℱ P j.val := by
  let k := j.val+1
  have hi : Integrable (future P k) μ :=
    integrable_finsetSum' _ (fun l _ => h.integrable l)
  have hc := condExp_add hi (h.integrable j) (ℱ k)
  rw [condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted j) (h.integrable j),
    ← future_step] at hc
  have ht : μ[predict μ ℱ P k + P j | ℱ j.val] =ᵐ[μ] predict μ ℱ P j.val :=
    (condExp_congr_ae hc.symm).trans (condExp_condExp_of_le
      (ℱ.mono (Nat.le_succ _)) (ℱ.le _))
  have h₀ := condExp_add (integrable_const (μ:=μ) (1 : Operator n))
    ((show Integrable (predict μ ℱ P k) μ from integrable_condExp).add (h.integrable j)) (ℱ j.val)
  rw [condExp_const (ℱ.le _) 1,← add_assoc] at h₀
  exact h₀.trans ((EventuallyEq.rfl).add ht)

end Observed

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
