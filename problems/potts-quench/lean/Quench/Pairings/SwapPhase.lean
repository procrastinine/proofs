module

public import Quench.Pairings.Flux

/-!
# The seam phase compensates a change of the signed prefix
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}
variable {A : Matching n} {i k : Fin (2*n)} {y z : Arrows n}

theorem Exchanged.flux_delta (hs : Exchanged y z i) (hu : bits y (prev i) ≠ bits y i)
    (k : Fin (2*n)) :
    flux z k - flux y k = (if prev i < k then 2*sign (bits y i) else 0)
       - (if i < k then 2*sign (bits y i) else 0) := by
  have he (p : Fin (2*n)) : sign (bits z p) - sign (bits y p) =
      (if p = prev i then 2*sign (bits y i) else 0) -
      (if p = i then 2*sign (bits y i) else 0) := by
    by_cases hl : p=prev i
    · rw [hl,hs.left,sign_opposite _ _ hu,ite_eq_left rfl,ite_eq_right (prev_ne i)]
      ring
    by_cases hr : p=i
    · rw [hr,hs.right,sign_opposite _ _ hu,ite_eq_left rfl,ite_eq_right (prev_ne i).symm]
      ring
    simp [hs.other hl hr,hl,hr]
  rw [flux,flux,← sum_sub_distrib]
  simp only [he,sum_sub_distrib,sum_ite_eq',mem_Iio]

variable [NeZero n]

def weight (i : Fin (2*n)) (y : Arrows n) (c : ℝ) :=
  if i=0 then seamPhase c (bits y i) else 1

theorem Exchanged.adjust (hs : Exchanged y z i) (hu : bits y (prev i) ≠ bits y i)
    (k : Fin (2*n)) : flux z k + (if i=0 then 2*sign (bits y i) else 0) =
      flux y k + (if k=i then 2*sign (bits y i) else 0) := by
  have h := hs.flux_delta hu k
  have hv : (finRotate (2*n) (prev i)).val = i.val := by rw [prev,Equiv.apply_symm_apply]
  rw [rotate_val] at hv
  simp only [show i=0 ↔ i.val=0 from Fin.ext_iff]
  split_ifs at hv h ⊢ <;> first | omega | linarith

theorem Exchanged.compensate (hs : Exchanged y z i)
    (hu : bits y (prev i) ≠ bits y i) (k : Fin (2*n)) (c : ℝ) :
    weight i y c * factor c (flux z k) =
    factor c (flux y k + (if k=i then 2*sign (bits y i) else 0)) := by
  rw [← hs.adjust hu k,factor_add,mul_comm]
  congr 1
  by_cases he : i=0
  · rw [weight,ite_eq_left he,ite_eq_left he,seamPhase,factor]
    congr 1
    push_cast
    ring
  simp [weight,he]

theorem Exchanged.slide {y z : Half n} (hs : Exchanged y.val z.val i)
    (hu : bits y.val (prev i) ≠ bits y.val i) (hz : fits A z.val)
    (ha : A.pair i ≠ prev i) (c : ℝ) :
    weight i y.val c * factor c (flux z.val k) =
    factor c (flux y.val (nextCut A k i)) := by
  by_cases hk : k=i
  · have hn : finRotate (2*n) (A.pair i) ≠ i := mt (finRotate _).eq_symm_apply.mpr ha
    rw [hk,nextCut,ite_eq_left rfl,ite_eq_right ha,← hz.slide i,hs.compensate hu,
      ite_eq_right hn,add_zero]
  rw [hs.compensate hu,ite_eq_right hk,add_zero,nextCut,ite_eq_right hk]

omit [NeZero n] in
theorem fits.flux_nextCut {y : Half n} (hy : fits A y.val) (ha : A.pair i ≠ prev i) :
    flux y.val (nextCut A k i) = flux y.val k := by
  by_cases hk : k=i
  · rw [hk,nextCut,ite_eq_left rfl,ite_eq_right ha]
    exact hy.slide i
  rw [nextCut,ite_eq_right hk]

end Quench.Bethe.Pairings
end
