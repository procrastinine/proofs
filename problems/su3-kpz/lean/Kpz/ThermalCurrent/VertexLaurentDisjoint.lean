import Kpz.ThermalCurrent.VertexLaurentCorrelation

/-!
# Commutation on disjoint portions of a register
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


lemma Supported.idle {X : PairM α γ} (hx : Supported A X) (ha : Separated A)
    (hi : i.Away A) : i.Idle X := by
  obtain ⟨l,f,hf,hc⟩ := ha.realize
  obtain ⟨Z,rfl⟩ := hx f _ hf
  intro Y
  exact (extendStar_commutes _ _ _
    (hc (i.put Y) fun j hj U => (hi j hj Y U).symm)).symm

lemma incoming_outgoing (h : Independent A B) (hi : i.Away A) (hj : j.Away B)
    (hij : i.Apart j) : Commute (W.incoming A j) (W.outgoing i B) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact insertPair_commutes _ _ _ _ (W.outgoing_commute (h a ha) (hi a ha).symm)
    (W.outgoing_commute hj hij.symm)

lemma incoming_bridge (h : Independent A B) (hd : Independent A D) (hj : j.Away B)
    (hc : j.Away D) : Commute (W.incoming A j) (W.bridge B D) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact insertPair_commutes _ _ _ _ (W.bridge_commute (h a ha) (hd a ha))
    (W.bridge_commute hj hc)

lemma bridge_outgoing {P : List (Slot T α)} (ha : Independent A B)
    (hp : Independent P B) (hi : i.Away A) (hj : i.Away P) :
    Commute (W.bridge A P) (W.outgoing i B) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hx
  have hj₀ := List.mem_reverse.mp hj'
  exact W.incoming_outgoing ha hi (hp j hj₀) (hj j hj₀)

lemma rows_orthogonal (m : ℕ) (Z : Mat α) (hz : ∀ i ∈ A, i.Orthogonal Z) :
    Commute (W.rows m A) (auxHom α _ Z) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact W.sweep_commute m (hz i hi)

lemma link_idle {X : PairM α γ} (hi : i.Idle X) (hj : j.Idle X) :
    Commute (auxHom α γ (W.link i j)) X := by
  change Commute ((auxStar α γ) (W.link i j)) X
  rw [link,insertPair_map]
  exact insertPair_commutes _ _ _ _ hi hj

lemma outgoing_idle {X : PairM α γ} (hi : i.Idle X) (ha : ∀ j ∈ A, j.Idle X) :
    Commute (auxHom α γ (W.outgoing i A)) X := by
  rw [outgoing,map_list_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  exact W.link_idle hi (ha b (List.mem_reverse.mp hb))

lemma bridge_idle {X : PairM α γ} (ha : ∀ i ∈ A, i.Idle X) (hb : ∀ j ∈ B, j.Idle X) :
    Commute (auxHom α γ (W.bridge A B)) X := by
  rw [bridge,map_list_prod,List.map_map]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  simp only [Function.comp_apply,incoming,map_list_prod,List.map_map]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact W.link_idle (ha i hi) (hb j (List.mem_reverse.mp hj))

lemma bridge_split (ha : Independent A B) (hb : Independent D A)
    (hc : Independent D B) (hd : Separated D) :
    W.bridge (A++B) D = W.bridge A D * W.bridge B D := by
  induction D with
  | nil => simp [bridge]
  | cons i D ih =>
    obtain ⟨hi,hD⟩ := List.pairwise_cons.mp hd
    have h₁ : Independent D A := fun j hj => hb j (List.mem_cons_of_mem _ hj)
    have h₂ : Independent D B := fun j hj => hc j (List.mem_cons_of_mem _ hj)
    have hh := W.incoming_bridge ha h₁.symm (hc i (by simp)) hi
    rw [bridge_cons,incoming_append,ih h₁ h₂ hD,bridge_cons,bridge_cons]
    simp only [mul_assoc]
    rw [hh.left_comm]

end Network
end Laurent
end Kpz.ThermalCurrent
