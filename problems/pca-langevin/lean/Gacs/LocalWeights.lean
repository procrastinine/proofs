import Gacs.Deletion

/-!
# Deletion for scalar weights

The factorization over disjoint supports is enough to apply the
induction for two-sided bounds in a cone. A strict scalar lower
bound follows by deleting one mark at a time.
-/

open Finset
noncomputable section
namespace Gacs.LocalWeights.Control

variable {ι : Type*} [DecidableEq ι] (K : Control ι)

structure Admissible (w : Finset ι → ℝ) : Prop where
  unit : w ∅ = 1
  bound : ∀ A, |w A| ≤ ∏ i ∈ A, K.b i
  separate : ∀ A B, Disjoint A B → (∀ i ∈ A, ∀ j ∈ B, ¬ K.touch i j) →
    w (A ∪ B) = w A * w B

/-- Both statements are needed for the induction. The one on the
right for a singleton implies positivity on a larger set. -/
def Good (w : Finset ι → ℝ) (L : Finset ι) : Prop :=
  0 < Z w L ∧ ∀ A, Disjoint A L → |total w A L| ≤ K.cost A L * Z w L

variable {K} {w : Finset ι → ℝ} {L : Finset ι}

theorem Good.step (g : K.Good w L) {j : ι} (hj : j ∉ L) :
    (1 - K.r j) * Z w L ≤ Z w (insert j L) ∧
    Z w (insert j L) ≤ (1 + K.r j) * Z w L := by
  have h := g.2 {j} (by simpa using hj)
  have hc : K.cost {j} L ≤ K.r j := by simpa [cost] using K.budget j L
  have ha := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hc g.1.le))
  rw [Z_add _ hj]
  constructor <;> linarith [ha.1, ha.2]

theorem good (hw : K.Admissible w) (L : Finset ι) : K.Good w L := by
  have g (S : Finset ι) := inCone_of_separated (K := K) (C := PointedCone.positive ℝ ℝ)
    (w := w) (by simp [hw.unit]) (fun A L hd hsep hpos => by
      have hf : total w A L = w A * Z w L := by
        rw [total,Z_eq,mul_sum]
        exact sum_congr rfl fun B hB => hw.separate A B
          (hd.mono_right (mem_powerset.mp hB))
          (fun i hi j hj => hsep i hi j (mem_powerset.mp hB hj))
      have hz : 0 ≤ Z w L := hpos
      have hh : |total w A L| ≤ K.cost A L * Z w L := by
        rw [hf,abs_mul,abs_of_nonneg hz]
        exact mul_le_mul_of_nonneg_right ((hw.bound A).trans (K.cost_ge A L)) hz
      simp only [OrderBound, PointedCone.mem_positive,smul_eq_mul,sub_nonneg]
      exact ⟨by linarith [(abs_le.mp hh).1],(abs_le.mp hh).2⟩) S
  have hp : 0 < Z w L := by
    induction L using Finset.induction_on with
    | empty => simp [Z,total,hw.unit]
    | @insert i L hi ih =>
      have h := ((g L).step hi).1
      simp only [Below,PointedCone.mem_positive,smul_eq_mul,sub_nonneg] at h
      exact (mul_pos (sub_pos.mpr (K.small i)) ih).trans_le h
  refine ⟨hp,fun A hd => ?_⟩
  have hh := (g L).2 A hd
  simp only [OrderBound, PointedCone.mem_positive,smul_eq_mul,sub_nonneg] at hh
  exact abs_le.mpr ⟨by linarith [hh.1], hh.2⟩

theorem positive (hw : K.Admissible w) (L : Finset ι) : 0 < Z w L :=
  (good hw L).1

theorem deletion (hw : K.Admissible w) {j : ι} (hj : j ∉ L) :
    (1 - K.r j) * Z w L ≤ Z w (insert j L) ∧
    Z w (insert j L) ≤ (1 + K.r j) * Z w L :=
  (good hw L).step hj

end Gacs.LocalWeights.Control
