module

public import Mbl.Heisenberg.Collar.Real

/-!
# Products of rotations on disjoint sets

A product of changes of coordinates acts separately on the two
summands of a decoupled Hamiltonian. Entrywise, its diagonal is the
product of the two diagonals at the restricted spin configurations.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {Λ Γ L R : Finset ℤ} {U V X : Op Λ}

lemma unitary_embed (k : Λ ⊆ Γ) (hu : U ∈ unitary (Op Λ)) :
    embed k U ∈ unitary (Op Γ) := by
  rw [Unitary.mem_iff,← map_star,← map_mul,← map_mul,
    (Unitary.mem_iff.mp hu).1,(Unitary.mem_iff.mp hu).2,map_one]
  exact ⟨rfl,rfl⟩

lemma coords_add (U X Y : Op Λ) : coords U (X + Y) = coords U X + coords U Y := by
  simp only [coords,mul_add,add_mul]

lemma coords_embed (k : Λ ⊆ Γ) (U X : Op Λ) :
    coords (embed k U) (embed k X) = embed k (coords U X) := by
  rw [coords,coords,map_mul,map_mul,map_star]

lemma coords_compose (U V X : Op Λ) : coords (U * V) X = coords V (coords U X) := by
  simp only [coords,star_mul,Matrix.mul_assoc]

lemma coords_cancel_left (hu : U ∈ unitary (Op Λ)) (hx : Commute U X) (V : Op Λ) :
    coords (U * V) X = coords V X := by
  have he : coords U X = X := by
    rw [coords,Matrix.mul_assoc,← hx.eq,← Matrix.mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul]
  rw [coords_compose,he]

lemma coords_cancel_right (hv : V ∈ unitary (Op Λ)) (hx : Commute V X) (h : Commute U V) :
    coords (U * V) X = coords U X := by
  rw [h.eq,coords_cancel_left hv hx]

lemma embedded_commute (k : L ⊆ Λ) (k' : R ⊆ Λ) (hd : Disjoint L R)
    (X : Op L) (Y : Op R) : Commute (embed k X) (embed k' Y) :=
  (embed_supported _ _).commute (embed_supported _ _) hd

lemma coords_disjoint (k : L ⊆ Λ) (k' : R ⊆ Λ) (hd : Disjoint L R)
    {A : Op L} {B : Op R} (ha : A ∈ unitary (Op L)) (hb : B ∈ unitary (Op R))
    (X : Op L) (Y : Op R) :
    coords (embed k A * embed k' B) (embed k X + embed k' Y) =
      embed k (coords A X) + embed k' (coords B Y) := by
  rw [coords_add,coords_cancel_right (unitary_embed k' hb) (embedded_commute k' k hd.symm B X)
    (embedded_commute k k' hd A B),coords_cancel_left (unitary_embed k ha)
      (embedded_commute k k' hd A Y),coords_embed,coords_embed]

lemma product_entry (k : L ⊆ Λ) (k' : R ⊆ Λ) (hd : Disjoint L R)
    (A : Op L) (B : Op R) (s : Config Λ) :
    (embed k A * embed k' B) s s =
    A (restrictConfig k s) (restrictConfig k s) * B (restrictConfig k' s) (restrictConfig k' s) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single s]
  · simp only [embed_apply,implies_true,ite_true]
  · intro t _ hne
    rw [embed_apply,embed_apply]
    split_ifs with hl hr hr
    · exfalso
      apply hne
      funext j
      by_cases hj : j.val ∈ L
      · exact hr j (disjoint_left.mp hd hj)
      · exact (hl j hj).symm
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · simp

lemma product_positive (k : L ⊆ Λ) (k' : R ⊆ Λ) (hd : Disjoint L R)
    {A : Op L} {B : Op R}
    (ha : ∀ s, ∃ a : ℝ, 7/8 ≤ a ∧ A s s = (a:ℂ))
    (hb : ∀ s, ∃ b : ℝ, 7/8 ≤ b ∧ B s s = (b:ℂ)) (s : Config Λ) :
    ∃ d : ℝ, 1/2 ≤ d ∧ (embed k A * embed k' B) s s = (d:ℂ) := by
  obtain ⟨a,ha,hea⟩ := ha (restrictConfig k s)
  obtain ⟨b,hb,heb⟩ := hb (restrictConfig k' s)
  refine ⟨a*b,le_trans (by norm_num : (1:ℝ)/2 ≤ 7/8 * (7/8))
    (mul_le_mul ha hb (by norm_num) (by linarith)),?_⟩
  rw [product_entry k k' hd,hea,heb,Complex.ofReal_mul]

end Mbl.Heisenberg.Collar
