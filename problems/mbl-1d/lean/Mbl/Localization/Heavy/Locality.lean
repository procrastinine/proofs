module

public import Mbl.Localization.Heavy.Hierarchy
public import Mbl.Localization.Heavy.Diagonalize

/-!
# Two-sided operator locality of a nested diagonalization

To study a region M, omit just the gates meeting M which are not
contained in a chosen neighborhood S. The remaining product acts on
every observable of M by one unitary supported on S, in both directions.
The approximation error is at most twice the sum of the distances to
the identity of the omitted gates, times the norm of the observable.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


open Circuit

variable {J : Type*} [Fintype J] [DecidableEq J] {U V : Matrix J J ℂ}

lemma change_coords (hu : U ∈ unitary (Matrix J J ℂ)) (hv : V ∈ unitary (Matrix J J ℂ))
    (X : Matrix J J ℂ) : ‖coords U X - coords V X‖ ≤ 2 * ‖U-V‖ * ‖X‖ := by
  have he : coords U X - coords V X =
      star (U-V) * X * U + star V * (X * (U-V)) := by
    rw [coords, coords, star_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_assoc (star V), Matrix.mul_assoc (star V)]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hu, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hv)]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_
  rw [norm_star]
  ring

lemma commuted (hu : U ∈ unitary (Matrix J J ℂ)) (h : Commute U V) :
    coords U V = V := by
  rw [coords, Matrix.mul_assoc, ← h.eq, ← Matrix.mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]

lemma both_coordinates {A B X : Matrix J J ℂ} {r : ℝ}
    (hu : U ∈ unitary (Matrix J J ℂ)) (hv : V ∈ unitary (Matrix J J ℂ))
    (hb : B ∈ unitary (Matrix J J ℂ)) (hd : ‖U-V‖ ≤ r)
    (hab : V = A * B) (hba : V = B * A)
    (hc : Commute B X) (hc' : Commute (star B) X) :
    ‖coords U X - coords A X‖ ≤ 2 * r * ‖X‖ ∧
    ‖coords (star U) X - coords (star A) X‖ ≤ 2 * r * ‖X‖ := by
  have he : coords V X = coords A X := by rw [hba, coords_rotate, commuted hb hc]
  have he' : coords (star V) X = coords (star A) X := by
    rw [hab, star_mul, coords_rotate, commuted (Unitary.star_mem hb) hc']
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (show (0:ℝ) ≤ 2 by norm_num)) (norm_nonneg X)
  rw [← he, ← he']
  refine ⟨(change_coords hu hv X).trans hh,
    (change_coords (Unitary.star_mem hu) (Unitary.star_mem hv) X).trans ?_⟩
  rwa [← star_sub, norm_star]

variable {I : Type*} [DecidableEq I] [Fintype I] {σ : I → Type*}
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {M S : Finset I} {l : List (Gate σ)} {X : Op σ}

omit [∀ i, DecidableEq (σ i)] in
theorem coordinates_local {A : Op σ} (ha : OnSites S A) (hx : OnSites S X) :
    OnSites S (coords A X) := ((supported_adjoint ha).mul hx).mul ha

namespace Hierarchy

/-- Retain every gate disjoint from M and all gates supported on S. -/
def keep (M S : Finset I) (x : Gate σ) := Disjoint x.support M ∨ x.support ⊆ S

/-- The total operator-norm cost of the omitted gates. -/
def tail (l : List (Gate σ)) (M S : Finset I) := cost Gate.op (keep M S) l

/-- Factorization of a truncated hierarchy into commuting local and
exterior products. Sharing boundary controls is allowed. -/
theorem local_factors (h : Hierarchy l) (M S : Finset I) :
    ∃ A ∈ unitary (Op σ), ∃ B ∈ unitary (Op σ),
      OnSites S A ∧ OnSites (univ \ M) B ∧
      product Gate.op (retain (keep M S) l) = A*B ∧
      product Gate.op (retain (keep M S) l) = B*A := by
  let r := retain (keep M S) l
  let p := fun T : Finset I => ¬ Disjoint T M
  have hp : Monotone p := fun _ _ hst hnd hd => hnd (hd.mono_left hst)
  let a := retain (selected r p) r
  let b := retain (fun x => ¬selected r p x) r
  refine ⟨_,product_unitary Gate.unit a,_,product_unitary Gate.unit b,
    product_supported ?_,product_supported ?_,(h.retain_hierarchy _).factors hp⟩
  · intro x hx
    refine selected_support (p := p) (l := r) ?_ (mem_retain.mp hx).2
    intro y hy hn
    exact (mem_retain.mp hy).2.resolve_left hn
  · intro x hx
    obtain ⟨hr,hn⟩ := mem_retain.mp hx
    have hd : Disjoint x.support M := not_not.mp (fun hh => hn (self_selected hr hh))
    exact fun i hi => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hi⟩

set_option maxHeartbeats 600000 in
/-- A single neighborhood unitary approximates both directions of the
full change of basis on the entire algebra of M. -/
theorem two_sided (h : Hierarchy l) (M S : Finset I) :
    ∃ A ∈ unitary (Op σ), OnSites S A ∧ ∀ X : Op σ, OnSites M X →
      ‖coords (product Gate.op l) X - coords A X‖ ≤ 2 * tail l M S * ‖X‖ ∧
      ‖coords (star (product Gate.op l)) X - coords (star A) X‖ ≤
        2 * tail l M S * ‖X‖ := by
  obtain ⟨A,ha,B,hb,hs,ht,hab,hba⟩ := h.local_factors M S
  let P := product Gate.op (retain (keep M S) l)
  have hp : P ∈ unitary (Op σ) := product_unitary Gate.unit (retain (keep M S) l)
  have hu := product_unitary Gate.unit l
  have hd : ‖product Gate.op l - P‖ ≤ tail l M S := delete Gate.unit l (keep M S)
  refine ⟨A,ha,hs,fun X hx => ?_⟩
  have hdis : Disjoint (univ \ M) M := disjoint_left.mpr
    (fun _ hi => (mem_sdiff.mp hi).2)
  exact both_coordinates (X := X) (A := A) (B := B) (V := P) hu hp hb hd hab hba (ht.commute hx hdis)
    ((supported_adjoint ht).commute hx hdis)

end Hierarchy

end Mbl.Localization.Heavy
