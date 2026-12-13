module

public import Quench.FK.Exploration

/-!
# Joining the vertices of a finite set

Each imposed equality costs at most a factor q in the partition
function. The estimate is independent of the incident edges and
their strengths.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*} {S U : Finset V} {x y : V} {r : Setoid V}

def fuse (S : Finset V) : Setoid V where
  r a b := a = b ∨ (a ∈ S ∧ b ∈ S)
  iseqv := by
    refine ⟨fun _ => .inl rfl,fun {a b} h => ?_,fun {a b c} h k => ?_⟩
    · exact h.imp Eq.symm And.symm
    rcases h with rfl|h
    · exact k
    rcases k with rfl|k
    · exact .inr h
    exact .inr ⟨h.1,k.2⟩

theorem fuse_pair (hx : x ∈ S) (hy : y ∈ S) : fuse S x y := .inr ⟨hx,hy⟩

theorem fuse_mono (h : S ⊆ U) : fuse S ≤ fuse U := fun _ _ he =>
  he.imp id fun hh => ⟨h hh.1,h hh.2⟩

theorem fuse_root (hx : x ∈ S) (hr : r ≤ fuse S) : Rooted x r (fuse S) := by
  refine ⟨hr,fun {a b} ha h => ?_⟩
  rcases h with rfl|h
  · exact r.refl' _
  exact (ha (fuse_pair h.1 hx)).elim

theorem fuse_links (hx : x ∈ S) : fuse S = links (fun v => (x,v)) S := by
  apply le_antisymm
  · have h := links_le.mp (le_refl (links (fun v => (x,v)) S))
    intro a b hab
    rcases hab with rfl|⟨ha,hb⟩
    · exact Setoid.refl' _ _
    exact Setoid.trans' _ (Setoid.symm' _ (h a ha)) (h b hb)
  exact links_le.mpr fun _ ha => fuse_pair hx ha

variable [Finite V]

theorem Model.fuse_cost (P : Model V E) (T : Finset E) (hx : x ∈ S) :
    P.Z ⊥ T ≤ P.q ^ S.card * P.Z (fuse S) T := by
  rw [Z_sum,Z_sum,Finset.mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have ht := drop_many (links P.ends ω) (fun v => (x,v)) S
  rw [← fuse_links hx,sup_comm] at ht
  rw [weight,weight,bot_sup_eq,mul_left_comm,← pow_add,add_comm S.card]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le ht)
    (prod_nonneg fun e _ => P.nonneg e)

end Quench.FK
