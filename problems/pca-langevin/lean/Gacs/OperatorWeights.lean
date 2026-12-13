import Gacs.Footprints

/-!
# Operator estimates for local expansions

Products are required only for disjoint supports. In that case the
operators commute, so multiplication preserves the order between the
two scalar bounds on a self-adjoint contribution. For overlapping
supports the argument uses sums and positive scalar multiples only.
-/

open Finset
noncomputable section
namespace Gacs.LocalWeights

variable {V : Type*} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]

namespace Within

variable {T M : V} {r : ℝ}

theorem upper (h : IsSelfAdjoint T) (hm : 0 ≤ M) (hc : Commute T M)
    (hb : ‖T‖ ≤ r) : T * M ≤ r • M := by
  have hp : T ≤ r • (1 : V) := by
    refine h.le_algebraMap_norm_self.trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right hb zero_le_one
  have hcm := ((Commute.one_left M).smul_left r).sub_left hc
  have hd := hcm.mul_nonneg (sub_nonneg.mpr hp) hm
  rwa [sub_mul,smul_mul_assoc,one_mul,sub_nonneg] at hd

theorem independent (h : IsSelfAdjoint T) (hm : 0 ≤ M) (hc : Commute T M)
    (hb : ‖T‖ ≤ r) : OrderBound (PointedCone.positive ℝ V) (T * M) (r • M) := by
  simp only [OrderBound, PointedCone.mem_positive, sub_nonneg]
  refine ⟨?_,upper h hm hc hb⟩
  have hn := upper h.neg hm hc.neg_left (r := r) (by simpa using hb)
  rw [neg_mul] at hn
  exact neg_le_iff_add_nonneg.mp hn

end Within

namespace Control
variable {ι : Type*} [DecidableEq ι] (K : Control ι)

/-- Admissibility of a self-adjoint expansion. For a matrix algebra
the norm here is the spectral norm and the order is Loewner order. -/
structure Operator (w : Finset ι → V) : Prop where
  unit : w ∅ = 1
  star : ∀ A, IsSelfAdjoint (w A)
  bound : ∀ A, ‖w A‖ ≤ ∏ i ∈ A, K.b i
  separate : ∀ A B, Disjoint A B → (∀ i ∈ A, ∀ j ∈ B, ¬ K.touch i j) →
    w (A ∪ B) = w A * w B ∧ Commute (w A) (w B)

variable {K} {w : Finset ι → V} {L : Finset ι}

theorem Operator.separated (hw : K.Operator w) (hp : 0 ≤ Z w L)
    {A : Finset ι} (hd : Disjoint A L) (ht : ∀ i ∈ A, ∀ j ∈ L, ¬K.touch i j) :
    OrderBound (PointedCone.positive ℝ V) (total w A L) (K.cost A L • Z w L) := by
  have hs (S : Finset ι) (hS : S ∈ L.powerset) := hw.separate A S
    (hd.mono_right (mem_powerset.mp hS))
    (fun i hi j hj => ht i hi j (mem_powerset.mp hS hj))
  have hf : total w A L = w A * Z w L := by
    rw [total,Z_eq,mul_sum]
    exact sum_congr rfl fun S hS => (hs S hS).1
  have hc : Commute (w A) (Z w L) := by
    rw [Z_eq]
    exact Commute.sum_right _ _ _ fun S hS => (hs S hS).2
  rw [hf]
  exact Within.independent (hw.star A) hp hc ((hw.bound A).trans (K.cost_ge A L))

theorem Operator.controlled (hw : K.Operator w) (L : Finset ι) :
    K.InCone (PointedCone.positive ℝ V) w L :=
  inCone_of_separated (by simp [hw.unit]) (fun _ _ hd ht hp => hw.separated hp hd ht) L

theorem Operator.deletion (hw : K.Operator w) {j : ι} (hj : j ∉ L) :
    (1-K.r j) • Z w L ≤ Z w (insert j L) ∧ Z w (insert j L) ≤ (1+K.r j) • Z w L := by
  simpa only [Below,PointedCone.mem_positive,sub_nonneg] using (hw.controlled L).step hj

theorem Operator.lower (hw : K.Operator w) (L : Finset ι) :
    (∏ i ∈ L, (1-K.r i)) • (1 : V) ≤ Z w L := by
  induction L using Finset.induction_on with
  | empty => simp [Z,total,hw.unit]
  | @insert a L ha ih =>
    rw [prod_insert ha,mul_smul]
    exact (smul_le_smul_of_nonneg_left ih
      (sub_nonneg.mpr (K.small a).le)).trans (hw.deletion ha).1

end Control
end Gacs.LocalWeights
