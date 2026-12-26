import Kpz.ThermalCurrent.VertexLaurentEdge
import Kpz.ThermalCurrent.VertexLaurentEntry

/-!
# Exchanging two contiguous groups of rows
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.Operator Kronecker ComplexConjugate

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

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable (W : Network (T.rows Q))

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport

variable {c : Flows} [NeZero m]


/-- Each new register passes through the old list in reverse order.
The rightmost register passes first. -/
def shuffle (B A : List (Slot (T.rows Q) α)) := (B.map fun i => W.outgoing i A).prod

lemma shuffle_unit (hb : Independent B A) : IsUnitary (W.shuffle B A) :=
  IsUnitary.prod B _ (fun i hi => W.outgoing_unit (hb i hi))

lemma shuffle_cons (i : Slot (T.rows Q) α) (B A : List (Slot (T.rows Q) α)) :
    W.shuffle (i::B) A = W.outgoing i A * W.shuffle B A := by
  rw [shuffle,List.map_cons,List.prod_cons]
  rfl

lemma shuffle_commutes (hi : i.Away B) (he : i.Away A) :
    i.Orthogonal (W.shuffle B A) := by
  intro X
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact W.outgoing_commute he (hi j hj) X

lemma shuffle_pass (F : Slot (T.rows Q) α → PairM α γ)
    (hp : ∀ i : Slot (T.rows Q) α, i.Away A → SemiconjBy (auxHom α γ (W.outgoing i A))
      (F i * (A.map F).prod) ((A.map F).prod * F i))
    (hc : ∀ i : Slot (T.rows Q) α, ∀ Z, i.Orthogonal Z → Commute (F i) (auxHom α _ Z))
    (hb : Separated B) (hi : Independent B A) :
    SemiconjBy (auxHom α γ (W.shuffle B A))
      ((B.map F).prod * (A.map F).prod) ((A.map F).prod * (B.map F).prod) := by
  induction B with
  | nil =>
    rw [show W.shuffle [] A = 1 from rfl,map_one,List.map_nil,List.prod_nil,mul_one,one_mul]
    exact Commute.one_left _
  | cons i B ih =>
    obtain ⟨hv,hB⟩ := List.pairwise_cons.mp hb
    have hh := hi i (by simp)
    have hB' : Independent B A := fun j hj => hi j (List.mem_cons_of_mem _ hj)
    have hz : Commute ((B.map F).prod) (auxHom α γ (W.outgoing i A)) := by
      refine Commute.list_prod_left _ _ fun Z hZ => ?_
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hZ
      exact hc j _ (W.outgoing_commute (hB' j hj) (hv j hj).symm)
    have h₁ := SemiconjBy.mul_right (hc i _ (W.shuffle_commutes hv hh)).symm (ih hB hB')
    have h₂ := (hp i hh).mul_right hz.symm
    simp only [shuffle_cons,map_mul,List.map_cons,List.prod_cons,mul_assoc] at h₁ h₂ ⊢
    exact h₂.mul_left h₁

lemma shuffle_probe (hs : Separated (B++A)) (z : ℝ) :
    SemiconjBy (auxHom α _ (W.shuffle B A)) (W.probeList (B++A) z)
      (W.probeList (A++B) z) := by
  obtain ⟨hb,ha,hi⟩ := separated_iff.mp hs
  rw [probeList_append,probeList_append]
  refine W.shuffle_pass (fun i => W.probeAt i z) ?_ ?_ hb hi
  · intro i hh
    have hx := W.outgoing_probe ha hh z
    rw [probeList_cons,probeList_append,probeList_single] at hx
    exact hx
  · exact fun _ _ hh => extendStar_commutes _ _ _ hh

lemma shuffle_rows (hs : Separated (B++A)) (m : ℕ) :
    SemiconjBy (auxHom α _ (W.shuffle B A)) (W.rows m (B++A)) (W.rows m (A++B)) := by
  obtain ⟨hb,ha,hi⟩ := separated_iff.mp hs
  rw [rows_append,rows_append]
  refine W.shuffle_pass (W.sweep m) ?_ (fun _ _ hh => W.sweep_commute m hh) hb hi
  intro i hh
  rw [SemiconjBy,←mul_assoc]
  exact (W.outgoing_pass m ha hh).symm

lemma descFactor_eq (m : ℕ) (hs : Separated (B++A)) :
    W.descFactor m A B = W.rows m B * auxHom α _ (W.shuffle B A) := by
  obtain ⟨hb,ha,hi⟩ := separated_iff.mp hs
  clear hs
  induction B with
  | nil => simp [descFactor,rows,shuffle]
  | cons i B ih =>
    obtain ⟨hv,hB⟩ := List.pairwise_cons.mp hb
    have hB' : Independent B A := fun j hj => hi j (List.mem_cons_of_mem _ hj)
    have hz := W.rows_orthogonal (A:=B) m (W.outgoing i A)
      fun j hj => W.outgoing_commute (hB' j hj) (hv j hj).symm
    change W.entry m i A * W.descFactor m A B =
      (W.sweep m i * W.rows m B) * auxHom α _ (W.shuffle (i::B) A)
    rw [ih hB hB',shuffle_cons,map_mul,entry,mul_assoc,hz.symm.left_comm,mul_assoc]

end Network
end Laurent
end Kpz.ThermalCurrent
