module

public import Mbl.Heisenberg.Collar.Family

/-!
# Decoupling at a missing bond

Deleting one exchange term splits the Hamiltonian into two matrices
on disjoint sets. The sets may be empty, which lets us use the same
argument at either end of an interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {p : Base} {Λ Γ L R : Finset ℤ} {i : ℤ} {x : Point}

structure Split (Λ L R : Finset ℤ) (i : ℤ) : Prop where
  left : L ⊆ Λ
  right : R ⊆ Λ
  cover : L ∪ R = Λ
  lower : ∀ j ∈ L, j ≤ i
  upper : ∀ j ∈ R, i < j

lemma field_sum (Λ : Finset ℤ) (ω : ℤ → ℝ) :
    fieldOp Λ ω = ∑ j ∈ Λ, ((1 * ω j / 2 : ℝ) : ℂ) • Z Λ j := by
  have he := Rotation.H_split Λ 1 ω
  rw [H,sum_add_distrib,add_comm] at he
  exact (add_right_cancel he).symm

lemma Base.boundary_embed (p : Base) {Δ : Finset ℤ} (k : Λ ⊆ Γ) (k' : Γ ⊆ Δ)
    (hi : i ∈ Γ) (hj : i+1 ∈ Γ) (x : Point) :
    embed k' (p.boundary k i x) = p.boundary (k.trans k') i x := by
  rw [boundary,boundary,map_mul,map_mul,map_smul,embed_exchange k' hi hj,
    embed_trans,embed_trans]

lemma exchange_absent (Λ : Finset ℤ) (hi : i+1 ∉ Λ) : exchange Λ i = 0 := by
  simp [exchange,hi]

lemma weighted_embed (k : L ⊆ Λ) (p : Base) (x : Point) {j : ℤ} (hj : j ∈ L)
    (hin : x.bond j ≠ 0 → j+1 ∈ Λ → j+1 ∈ L) :
    p.coeff x j • exchange Λ j = embed k (p.coeff x j • exchange L j) := by
  by_cases hz : x.bond j = 0
  · simp [Base.coeff,hz]
  by_cases hj' : j+1 ∈ Λ
  · rw [map_smul,embed_exchange k hj (hin hz hj')]
  · rw [exchange_absent Λ hj',exchange_absent L (fun hj => hj' (k hj))]
    simp

namespace Split

variable (s : Split Λ L R i)
include s

lemma disjoint : Disjoint L R := by
  exact disjoint_left.mpr fun _ hl hr => (s.upper _ hr).not_ge (s.lower _ hl)

lemma sum (f : ℤ → Op Λ) : ∑ j ∈ Λ, f j = (∑ j ∈ L, f j) + ∑ j ∈ R, f j :=
  (sum_congr s.cover.symm (fun _ _ => rfl)).trans (sum_union s.disjoint)

lemma field (ω : ℤ → ℝ) :
    fieldOp Λ ω = embed s.left (fieldOp L ω) + embed s.right (fieldOp R ω) := by
  rw [field_sum,field_sum,field_sum,s.sum,map_sum,map_sum]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun j hj => by rw [map_smul,embed_Z s.left hj])
    (sum_congr rfl fun j hj => by rw [map_smul,embed_Z s.right hj])

lemma bare (p : Base) (x : Point) :
    p.bare Λ x = embed s.left (p.bare L x) + embed s.right (p.bare R x) := by
  simp only [Base.bare,s.field,map_add,map_smul,smul_add]
  abel

lemma exchange (p : Base) (hz : x.bond i = 0) :
    p.exchangePart Λ x =
    embed s.left (p.exchangePart L x) + embed s.right (p.exchangePart R x) := by
  rw [Base.exchangePart,Base.exchangePart,Base.exchangePart,s.sum,map_sum,map_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j hj =>
    weighted_embed s.left p x hj ?_) (sum_congr rfl fun j hj =>
    weighted_embed s.right p x hj ?_)
  · intro hne hin
    have hj' : j ≠ i := by rintro rfl; exact hne hz
    have hlj := s.lower j hj
    rw [← s.cover,mem_union] at hin
    exact hin.resolve_right fun hr => by have := s.upper _ hr; omega
  · intro _ hin
    have hrj := s.upper j hj
    rw [← s.cover,mem_union] at hin
    exact hin.resolve_left fun hl => by have := s.lower _ hl; omega

lemma model (p : Base) (hz : x.bond i = 0) :
    p.model Λ x = embed s.left (p.model L x) + embed s.right (p.model R x) := by
  rw [Base.model_eq,Base.model_eq,Base.model_eq,s.bare,s.exchange p hz,map_add,map_add]
  abel

end Split

end Mbl.Heisenberg.Collar
