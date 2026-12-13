module

public import Quench.Potts.Torus.SpinContactKernel
public import Quench.Potts.Marks.Projection

/-!
# Space averaging at a single time separation

The expansion by momentum differences is nonnegative after averaging
the spatial positions in a block. Its full sum is controlled by the
sum of the absolute correlations over one spatial period.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.RowSpectrum

open Heat SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {j n m : ℕ} [NeZero n] {l : ℝ} {P : Bulk l}
  {S : RowSpectrum C n} (h : S.Orthonormal) (D : Calibrated C P)

local notation "X" => (Fin n → C)

def markSlice (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (j t s : ℕ) (A : Finset (Fin n → C)) :=
  ∑ i ∈ A, ∑ k, blockWeight j (S.ratio i k) * S.strength P f t s i k

omit [Nonempty C] in
theorem markSlice_le (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (j t s : ℕ) (A : Finset X) :
    S.markSlice P f j t s A ≤ S.markSlice P f j t s univ :=
  sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (blockWeight_nonneg _ _) (S.strength_nonneg _ _ _ _ _ _)

theorem markSlice_axis (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (hj : 0 < j) (t s : ℕ) (A : Finset X) :
    S.markSlice P f j t s A ≤ ∑ i ∈ A, ∑ k, S.strength P f t s i k :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_of_le_one_left (S.strength_nonneg _ _ _ _ _ _) (blockWeight_le hj (S.ratio_norm _ _))

theorem intervalMean_finset {Y : Type*} (A : Finset Y) (g : Fin j → Y → ℝ) :
    intervalMean j (fun a => ∑ i ∈ A, g a i) = ∑ i ∈ A, intervalMean j (fun a => g a i) := by
  simp only [intervalMean,← Finset.mul_sum]
  rw [sum_comm]

theorem pairBlock_slice (S : RowSpectrum C n) (P : Bulk l) (f : C → ℝ)
    (j m : ℕ) (A : Finset X) :
    (∑ i ∈ A, ∑ k, S.pairBlock P f j m i k) =
      Heat.window j m (fun t s => S.markSlice P f j t s A) := by
  simp only [Heat.window,markSlice,intervalMean_finset,pairBlock]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
    intervalMean_ext fun a => intervalMean_ext fun b => ?_
  rw [S.sample_norm,strength,blockWeight]
  ring

variable [NeZero m]

include h D

theorem Orthonormal.markSlice_eq (f : C → ℝ) (i : Fin m) (hj : j ≤ n) :
    S.markSlice P f j i.val (m-i.val) univ = Heat.window j j
      (fun p _ => if hp : p < n then correlation P f i ⟨p,hp⟩ else 0) := by
  simp only [markSlice,blockWeight_sum (S.ratio_norm _ _),Heat.window,
    ← intervalMean_mul,← intervalMean_sum]
  refine intervalMean_ext fun a => intervalMean_ext fun b => ?_
  have hp := (distance_lt a b).trans_le hj
  rw [dite_eq_left hp]
  have he := congrArg Complex.re (h.correlation_expansion D f i ⟨_,hp⟩)
  rw [Complex.ofReal_re] at he
  rw [he]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem Orthonormal.markSlice_space (f : C → ℝ) (i : Fin m) (hj : 0 < j)
    (hn : j ≤ n) (A : Finset X) :
    S.markSlice P f j i.val (m-i.val) A ≤
      2/(j:ℝ) * ∑ p : Fin n, |correlation P f i p| := by
  refine (S.markSlice_le P f j _ _ A).trans ?_
  rw [h.markSlice_eq D f i hn]
  let : NeZero j := ⟨hj.ne'⟩
  let g (t : ℕ) := if ht : t < n then |correlation P f i ⟨t,ht⟩| else 0
  have hg (t : ℕ) : 0 ≤ g t := by unfold g;split <;> simp
  have h₀ : (∑ t ∈ range j, g t) ≤ ∑ p : Fin n, |correlation P f i p| := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) (f := g)
      (fun _ _ _ => hg _)).trans_eq ?_
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun p _ => dite_eq_left p.isLt
  refine le_trans (b := intervalMean j (fun _ =>
    2/(j:ℝ) * ∑ p : Fin n, |correlation P f i p|)) ?_ (intervalMean_const _).le
  refine intervalMean_mono fun a => ?_
  have h₁ := (distance_sum g hg a).trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  refine le_trans (b := intervalMean j fun b => g (distance a b)) ?_ ?_
  · refine intervalMean_mono fun b => ?_
    have hp := (distance_lt a b).trans_le hn
    simp only [g,dite_eq_left hp]
    exact le_abs_self _
  exact (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (j:ℝ)⁻¹ by positivity)).trans_eq (by ring)

end Quench.Potts.RowSpectrum
end
