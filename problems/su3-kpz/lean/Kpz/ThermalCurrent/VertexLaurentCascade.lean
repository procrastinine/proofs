import Kpz.ThermalCurrent.VertexLaurentPhase

/-!
# Two ways of multiplying a braid

At one end of the train the common crossing meets parallel factors
in the same order. When it is between the trains the factors occur
in opposite orders. These two identities account for both cases.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


scoped infix:50 " ≈ₚ " => Phase

namespace Phase

private lemma parallel_step {L U V C D : Mat α}
    (p : Phase (U*V*L) (L*V*U)) (q : Phase (C*D*L) (L*D*C))
    (h : Commute C V) (h' : Commute U D) :
    Phase (U*C*(V*D)*L) (L*(V*D)*(U*C)) := by
  calc
    _ = U*V*(C*D*L) := by simp only [mul_assoc,h.left_comm]
    _ ≈ₚ U*V*(L*D*C) := q.left _
    _ = U*V*L*(D*C) := by simp only [mul_assoc]
    _ ≈ₚ L*V*U*(D*C) := p.right _
    _ = _ := by simp only [mul_assoc,h'.left_comm]

private lemma corner_step {L U V C D : Mat α}
    (p : Phase (U*L*V) (V*L*U)) (q : Phase (C*L*D) (D*L*C))
    (h : Commute C V) (h' : Commute U D) :
    Phase (C*U*L*(V*D)) (V*D*L*(C*U)) := by
  calc
    _ = C*(U*L*V)*D := by simp only [mul_assoc]
    _ ≈ₚ C*(V*L*U)*D := (p.left _).right _
    _ = V*(C*L*D)*U := by simp only [mul_assoc,h.left_comm,h'.eq]
    _ ≈ₚ V*(D*L*C)*U := (q.left _).right _
    _ = _ := by simp only [mul_assoc]

variable {κ : Type*} {R : κ → κ → Prop} {l : List κ}

lemma parallel (X Y : κ → Mat α) (Z : Mat α)
    (hl : l.Pairwise R)
    (h : ∀ i ∈ l, Phase (X i * Y i * Z) (Z * Y i * X i))
    (hc : ∀ i ∈ l, ∀ j ∈ l, R i j → Commute (X j) (Y i) ∧ Commute (X i) (Y j)) :
    Phase ((l.map X).prod * (l.map Y).prod * Z)
      (Z * (l.map Y).prod * (l.map X).prod) := by
  induction l with
  | nil => simpa using refl Z
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    have ht (j) (hj : j ∈ l) := hc i (by simp) j (by simp [hj]) (hi j hj)
    refine parallel_step (h i (by simp)) (ih hl
      (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => hc j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))) ?_ ?_
    · refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact (ht j hj).1
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact (ht j hj).2

lemma corner (X Y : κ → Mat α) (Z : Mat α)
    (hl : l.Pairwise R)
    (h : ∀ i ∈ l, Phase (X i * Z * Y i) (Y i * Z * X i))
    (hc : ∀ i ∈ l, ∀ j ∈ l, R i j → Commute (X j) (Y i) ∧ Commute (X i) (Y j)) :
    Phase ((l.reverse.map X).prod * Z * (l.map Y).prod)
      ((l.map Y).prod * Z * (l.reverse.map X).prod) := by
  induction l with
  | nil => simpa using refl Z
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    have ht (j) (hj : j ∈ l) := hc i (by simp) j (by simp [hj]) (hi j hj)
    rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    refine corner_step (h i (by simp)) (ih hl
      (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => hc j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))) ?_ ?_
    · refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact (ht j (List.mem_reverse.mp hj)).1
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact (ht j hj).2

end Phase
end Laurent
end Kpz.ThermalCurrent
