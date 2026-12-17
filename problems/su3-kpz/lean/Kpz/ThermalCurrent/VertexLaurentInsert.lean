import Kpz.ThermalCurrent.VertexLaurentDisjoint

/-!
# Inserting a smaller register past an unused prefix

The only braids needed are on a smaller register, an old register
and a larger register, with three strictly ordered levels.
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

namespace Network

variable (W : Network T)


variable {P : List (Slot T α)}

lemma insert_single (ha : Separated A) (hp : Independent P A)
    (hi : i.Away A) (hj : j.Away A) (hf : i.Away P) (hij : i.Apart j)
    (hl : Higher A i.level) (hu : Lower A j.level) :
    Phase (W.incoming (P++A) j * W.link i j * W.outgoing i A)
      (W.outgoing i A * W.incoming (P++i::A) j) := by
  have hc := W.incoming_outgoing hp hf hj hij
  have hh := (W.between ha hi hj hij hl hu).symm.left (W.incoming P j)
  have he : W.incoming (i::A) j = W.link i j * W.incoming A j := by
    rw [incoming,List.map_cons,List.prod_cons]
    rfl
  rw [incoming_append,incoming_append,he]
  simp only [mul_assoc] at hh ⊢
  rw [hc.left_comm] at hh
  exact hh

lemma insert_bridge (ha : Separated A) (hb : Separated B)
    (hp : Independent P A) (hc : Independent B (P++A))
    (hi : i.Away A) (hf : i.Away P) (hg : i.Away B)
    (hl : Higher A i.level) (hu : ∀ j ∈ B, Lower A j.level) :
    Phase (W.bridge (P++A) B * W.outgoing i B * W.outgoing i A)
      (W.outgoing i A * W.bridge (P++i::A) B) := by
  induction B with
  | nil =>
    simp only [bridge,outgoing,List.reverse_nil,List.map_nil,List.prod_nil,one_mul,mul_one]
    exact .refl _
  | cons j B ih =>
    obtain ⟨hj,hB⟩ := List.pairwise_cons.mp hb
    have h₁ : Independent B (P++A) := fun a he => hc a (List.mem_cons_of_mem _ he)
    have h₂ : i.Away B := fun a he => hg a (List.mem_cons_of_mem _ he)
    have h₃ : j.Away A := fun a he => hc j (by simp) a (List.mem_append_right _ he)
    have h₄ := W.incoming_outgoing h₁.symm (hf.append hi) hj (hg j (by simp))
    have e : W.outgoing i (j::B) = W.outgoing i B * W.link i j := by
      simp only [outgoing,List.reverse_cons,List.map_append,List.prod_append,
        List.map_singleton,List.prod_singleton]
    have hi₁ := W.insert_single ha hp hi h₃ hf (hg j (by simp)) hl (hu j (by simp))
    have hi₂ := ih hB h₁ h₂ fun a he => hu a (List.mem_cons_of_mem _ he)
    have h₅ := hi₁.left (W.bridge (P++A) B * W.outgoing i B)
    have h₆ := hi₂.right (W.incoming (P++i::A) j)
    rw [bridge_cons,bridge_cons,e]
    simp only [mul_assoc] at h₅ h₆ ⊢
    rw [h₄.left_comm]
    exact h₅.trans h₆

lemma outgoing_pass (m : ℕ) (ha : Separated A) (hi : i.Away A) :
    W.rows m A * W.sweep m i * auxHom α _ (W.outgoing i A) =
      auxHom α _ (W.outgoing i A) * W.sweep m i * W.rows m A := by
  induction A with
  | nil => simp [rows,outgoing]
  | cons j A ih =>
    obtain ⟨hj,hA⟩ := List.pairwise_cons.mp ha
    have hij := hi j (by simp)
    have hk : i.Away A := fun a he => hi a (List.mem_cons_of_mem _ he)
    have hc := W.sweep_commute m (W.outgoing_commute hj hij.symm)
    have hg := W.rows_orthogonal (A:=A) m (W.link i j)
      fun a he => W.link_comm (hk a he).symm (hj a he).symm
    have h₁ : W.outgoing i (j::A) = W.outgoing i A * W.link i j := by
      simp only [outgoing,List.reverse_cons,List.map_append,List.prod_append,
        List.map_singleton,List.prod_singleton]
    have h₂ : W.rows m (j::A) = W.sweep m j * W.rows m A := by
      rw [rows,List.map_cons,List.prod_cons]
      rfl
    have h₃ := ih hA hk
    rw [h₁,h₂,map_mul,←mul_assoc,mul_assoc (W.sweep m j),
      mul_assoc (W.sweep m j),h₃]
    simp only [mul_assoc]
    rw [hc.left_comm,hg.eq,←mul_assoc (W.sweep m i) (auxHom α _ (W.link i j)),
      ←mul_assoc (W.sweep m j),←mul_assoc (W.sweep m j),←W.pass m hij]
    simp only [mul_assoc]

end Network
end Laurent
end Kpz.ThermalCurrent
