module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A common positive eigenvector

For a strictly positive real matrix, maximize the componentwise lower bound
on its action on the simplex. Any slack would give strict slack everywhere
after multiplication by the matrix, contradicting maximality. Simplicity
then gives a common eigenvector for every matrix that commutes with it.
-/

@[expose] public section
noncomputable section

open Matrix Set
open scoped BigOperators
namespace Quench.Perron

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {A : Matrix ι ι ℝ} {x : ι → ℝ}

omit [Nonempty ι] in
theorem positive_mulVec (hA : ∀ i j, 0 < A i j) (hx : ∀ i, 0 ≤ x i)
    (h : ∃ i, 0 < x i) (i : ι) : 0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ := h
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hx k))
    ⟨j, Finset.mem_univ j, mul_pos (hA i j) hj⟩

private def feasible (A : Matrix ι ι ℝ) : Set (ℝ × (ι → ℝ)) :=
  {p | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.2 i) = 1 ∧
    ∀ i, p.1 * p.2 i ≤ (A *ᵥ p.2) i}

omit [Nonempty ι] in
private theorem closed_feasible (A : Matrix ι ι ℝ) : IsClosed (feasible A) := by
  have hc (i : ι) : Continuous fun p : ℝ × (ι → ℝ) => p.2 i :=
    (continuous_apply i).comp continuous_snd
  have hd (i : ι) : Continuous fun p : ℝ × (ι → ℝ) => (A *ᵥ p.2) i :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)
  simp only [feasible, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_iInter fun i => isClosed_le continuous_const (hc i)).inter <|
    (isClosed_eq (continuous_finsetSum _ (fun i _ => hc i)) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le (continuous_fst.mul (hc i)) (hd i))

omit [Nonempty ι] in
private theorem compact_feasible (hA : ∀ i j, 0 < A i j) : IsCompact (feasible A) := by
  let B := ∑ i, ∑ j, A i j
  have hc : IsCompact ((Icc (0 : ℝ) B) ×ˢ (Icc (0 : ι → ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset (closed_feasible A) ?_
  rintro ⟨a, y⟩ ⟨ha, hy, hsum, hle⟩
  have hy' : ∀ i, y i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)).trans_eq hsum
  refine ⟨⟨ha, ?_⟩, hy, hy'⟩
  change a ≤ B
  calc
    a = ∑ i, a * y i := by rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i, (A *ᵥ y) i := Finset.sum_le_sum (fun i _ => hle i)
    _ ≤ B := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (hA i j).le (hy' j))

private theorem feasible_of_pos {a : ℝ} (ha : 0 ≤ a) (hx : ∀ i, 0 < x i)
    (hle : ∀ i, a * x i ≤ (A *ᵥ x) i) : ∃ y, (a, y) ∈ feasible A := by
  let d := ∑ i, x i
  have hd : 0 < d := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  refine ⟨d⁻¹ • x, ha, fun i => mul_nonneg (inv_nonneg.mpr hd.le) (hx i).le, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hd.ne'
  · intro i
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle i) (inv_nonneg.mpr hd.le)

theorem exists_positive (hA : ∀ i j, 0 < A i j) :
    ∃ (x : ι → ℝ) (a : ℝ), (∀ i, 0 < x i) ∧ 0 < a ∧ A *ᵥ x = a • x := by
  have hne : (feasible A).Nonempty := by
    obtain ⟨y, hy⟩ := feasible_of_pos (A := A) le_rfl (x := fun _ => 1)
      (fun _ => one_pos) (by
        intro i
        rw [zero_mul]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j).le zero_le_one)
    exact ⟨_, hy⟩
  obtain ⟨⟨a, y⟩, ⟨ha, hy, hsum, hle⟩, hmax⟩ :=
    (compact_feasible hA).exists_isMaxOn hne continuous_fst.continuousOn
  change ∀ i, a * y i ≤ (A *ᵥ y) i at hle
  change 0 ≤ a at ha
  have hny : ∃ i, 0 < y i := by
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (fun i _ => hy i)).mp (by rw [hsum]; exact one_pos)
    exact ⟨i, hi⟩
  let z := A *ᵥ y
  have hz : ∀ i, 0 < z i := positive_mulVec hA hy hny
  have he : z = a • y := by
    by_contra hn
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hh := positive_mulVec (x := z - a • y) hA
      (fun i => sub_nonneg.mpr (hle i)) ⟨j, sub_pos.mpr ((hle j).lt_of_ne (Ne.symm hj))⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at hh
    have hlt (i : ι) : a < (A *ᵥ z) i / z i :=
      (lt_div_iff₀ (hz i)).mpr (sub_pos.mp (hh i))
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_min_image Finset.univ (fun i => (A *ᵥ z) i / z i) Finset.univ_nonempty
    obtain ⟨w, hw⟩ := feasible_of_pos (A := A) (ha.trans (hlt i).le) hz
      (fun j => (le_div_iff₀ (hz j)).mp (hi j (Finset.mem_univ j)))
    exact (hlt i).not_ge (hmax hw)
  have ha' : 0 < a := by
    obtain ⟨i, hi⟩ := hny
    exact pos_of_mul_pos_left (show 0 < a * y i from show 0 < (a • y) i by rw [← he]; exact hz i) hi.le
  exact ⟨z, a, hz, ha', by rw [show A *ᵥ z = A *ᵥ (a • y) by rw [← he], Matrix.mulVec_smul]⟩

/-- Any eigenvector at the positive eigenvalue is a scalar multiple of x,
even without a sign restriction on the eigenvector. -/
theorem simple (hA : ∀ i j, 0 < A i j) (hx : ∀ i, 0 < x i)
    {a : ℝ} (he : A *ᵥ x = a • x) {y : ι → ℝ} (hy : A *ᵥ y = a • y) :
    ∃ c : ℝ, y = c • x := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_min_image Finset.univ (fun i => y i / x i) Finset.univ_nonempty
  let c := y i / x i
  have hc (j : ι) : c * x j ≤ y j := (le_div_iff₀ (hx j)).mp (hi j (Finset.mem_univ j))
  refine ⟨c, ?_⟩
  by_contra hn
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have hh := positive_mulVec (x := y - c • x) hA
    (fun k => sub_nonneg.mpr (hc k)) ⟨j, sub_pos.mpr ((hc j).lt_of_ne (Ne.symm hj))⟩ i
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, he, hy] at hh
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh
  rw [mul_left_comm c, show c * x i = y i from div_mul_cancel₀ _ (hx i).ne',
    sub_self] at hh
  exact lt_irrefl _ hh

theorem commute (hA : ∀ i j, 0 < A i j) (hx : ∀ i, 0 < x i)
    {a : ℝ} (he : A *ᵥ x = a • x) {B : Matrix ι ι ℝ} (hB : A * B = B * A) :
    ∃ c : ℝ, B *ᵥ x = c • x := by
  apply simple hA hx he
  rw [mulVec_mulVec, hB, ← mulVec_mulVec, he, mulVec_smul]

end Quench.Perron
end
