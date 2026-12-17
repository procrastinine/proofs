import Kpz.ThermalRegister.CurrentSuffix

/-!
# Selecting the first two differences

Subtract the empty sweep and all single differences from a register
moment. In every remaining term, the first two selected sites are
ordered. Their two weights are evaluated against a full sweep on the
remaining sites. A uniform approximation there gives a block estimate
with a quadratic length factor.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

variable (R : Gate α d) (Z H : Mat α) (f : Index d → Index d → ℂ)

/-- The contribution involving at least two differences. -/
def multiple (E : Finset (Fin n)) : Obs d n :=
  moment R Z H E - ntr (H * Z) • 1 -
    ∑ i ∈ E, vertexMoment (vertexDelta R i (auxHom α _ Z)) H

lemma multiple_empty : multiple R Z H (∅ : Finset (Fin n)) = 0 := by
  rw [multiple,empty,sub_self,sum_empty,sub_self]

lemma multiple_next (hi : ∀ j ∈ E, i < j) :
    multiple R Z H (insert i E) = multiple R Z H E +
      ∑ p : Index d, physical i p * (moment R Z (weight R p H) E -
        ntr (weight R p H * Z) • 1) := by
  have hm : Fresh i (auxHom α (Cfg d n) Z) := fun _ => aux_site_comm _ _
  have h (p : Index d) : vertexMoment (auxHom α (Cfg d n) Z) (weight R p H) =
      ntr (weight R p H * Z) • 1 := by
    simpa only [moment,pass_empty] using empty (n:=n) R Z (weight R p H)
  rw [multiple,multiple,next R Z H hi,sum_insert (fun h => lt_irrefl i (hi i h)),delta R H hm]
  simp only [h,Matrix.mul_sub,Finset.sum_sub_distrib]
  abel

def oneTerm (p : Index d) (i : Fin n) : Obs d n :=
  ∑ q : Index d, physical i q * (f p q • 1)

def twoTerm (i j : Fin n) : Obs d n :=
  ∑ p : Index d, physical i p * oneTerm f p j

def pairs (F : Fin n → Fin n → Obs d n) (E : Finset (Fin n)) : Obs d n :=
  ∑ i ∈ E, ∑ j ∈ E, if i < j then F i j else 0

lemma pairs_next (F : Fin n → Fin n → Obs d n) (hi : ∀ j ∈ E, i < j) :
    pairs F (insert i E) = pairs F E + ∑ j ∈ E, F i j := by
  have hn : i ∉ E := fun h => lt_irrefl i (hi i h)
  rw [pairs,pairs,sum_insert hn,add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [sum_insert hn,ite_eq_right (hi j hj).not_gt,zero_add]
  · rw [sum_insert hn,ite_eq_right (lt_irrefl i),zero_add]
    exact sum_congr rfl fun j hj => ite_eq_left (hi j hj)

lemma pairs_empty (F : Fin n → Fin n → Obs d n) : pairs F ∅ = 0 := by
  rw [pairs,sum_empty]

lemma pairs_zero : pairs (twoTerm (d:=d) 0) E = 0 := by
  simp [pairs,twoTerm,oneTerm]

variable [NeZero d]

lemma physical_sum {B : ℝ} (X : Index d → Obs d n)
    (hx : ∀ p, ‖X p‖ ≤ B) :
    ‖∑ p, physical i p * X p‖ ≤ (Fintype.card (Index d) : ℝ) * B := by
  have h (p : Index d) : ‖physical i p * X p‖ ≤ B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (physical_norm i p)).trans
      (hx p))
  exact (norm_sum_le_of_le _ fun p _ => h p).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ])

variable {B : ℝ}
  (hb : 0 ≤ B)
  (hw : ∀ (p q : Index d) (S : Finset (Fin n)),
    ‖moment R Z (weight R q (weight R p H)) S - f p q • 1‖ ≤ B)
include hw

lemma first_bound (p : Index d) (E : Finset (Fin n)) :
    ‖moment R Z (weight R p H) E - ntr (weight R p H * Z) • 1 -
      ∑ j ∈ E, oneTerm f p j‖ ≤ (E.card:ℝ) * Fintype.card (Index d) * B := by
  induction E using Finset.induction_on_min with
  | empty =>
    rw [empty,sub_self,sum_empty,sub_self,norm_zero,card_empty,Nat.cast_zero,zero_mul,zero_mul]
  | insert i E hi ih =>
    have hn : i ∉ E := fun h => lt_irrefl i (hi i h)
    rw [next _ _ _ hi,sum_insert hn,oneTerm,add_sub_right_comm,add_comm (∑ q, _),
      add_sub_add_comm,← Finset.sum_sub_distrib]
    simp only [← Matrix.mul_sub]
    refine (norm_add_le _ _).trans ((add_le_add ih (physical_sum _ (fun q => hw p q E))).trans_eq ?_)
    rw [card_insert_of_notMem hn]
    push_cast
    ring

include hb in
theorem approx (E : Finset (Fin n)) :
    ‖multiple R Z H E - pairs (twoTerm f) E‖ ≤
      (E.card:ℝ)^2 * (Fintype.card (Index d):ℝ)^2 * B := by
  induction E using Finset.induction_on_min with
  | empty => simp [multiple_empty,pairs_empty]
  | insert i E hi ih =>
    have hn : i ∉ E := fun h => lt_irrefl i (hi i h)
    have he : (∑ j ∈ E, twoTerm f i j) =
        ∑ p : Index d, physical i p * ∑ j ∈ E, oneTerm f p j := by
      simp only [twoTerm, Finset.mul_sum]
      exact Finset.sum_comm
    rw [multiple_next _ _ _ hi,pairs_next _ hi,he,add_sub_add_comm,← Finset.sum_sub_distrib]
    simp only [← Matrix.mul_sub]
    refine (norm_add_le _ _).trans ((add_le_add ih
      (physical_sum _ (fun p => first_bound R Z H f hw p E))).trans ?_)
    rw [card_insert_of_notMem hn]
    push_cast
    have hm : 0 ≤ ((E.card:ℝ)+1) * (Fintype.card (Index d):ℝ)^2 * B := by positivity
    linarith

end Kpz.ThermalRegister.Response

