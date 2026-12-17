import Kpz.ThermalCurrent.VertexLaurentWalk

/-!
# Active and unused copies in a padded sweep

The operator H below combines the active sweeps with the crossings
used for sorting. Moving H through a trial crossing splits it into a
walk on the unused slots and a pure register rotation on the active
ones. No physical sites are acted on by that last factor.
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


lemma raise_mul (X Y : PairM α γ) :
    raise T t (X * Y) = raise T t X * raise T t Y := map_mul _ _ _

lemma active_step (m t : ℕ) (hi : i.Away A) :
    raise T t (W.sweep m i) * W.walk m t (A++[i]) =
      W.walk m t A * W.touch m t i * raise T t (W.sweep m i) := by
  rw [walk,walk,contacts_append,contacts_single,
    mul_assoc _ (W.touch m t i), (W.touch_disjoint t m hi).symm.left_comm,
    ← mul_assoc (raise T t _) (W.touch m t i),W.touch_pass m t i]
  simp only [mul_assoc]

lemma unused_step (m : ℕ) (ha : Separated A) (hi : i.Away A)
    (hab : Independent B A) (hb : i.Away B) (hl : Lower A i.level) (ht : i.level < t) :
    Phase (raise T t (auxHom α _ (W.incoming A i)) * W.walk m t (A ++ i::B))
      (W.touch m t i * W.walk m t (A ++ B) * raise T t (auxHom α _ (W.incoming A i))) := by
  let R := raise T t (auxHom α (Cfg d m) (W.incoming A i))
  have he : Phase (R * W.contacts m t A * W.touch m t i)
      (W.touch m t i * W.contacts m t A * R) := by
    have hh := (W.through ha hi hl ht).map (auxStar _ (Cfg d m))
    simp only [map_mul] at hh
    unfold R raise Mixed.left
    rw [extend_auxHom]
    exact hh
  have hc : Commute (W.contacts m t B) R :=
    W.contacts_idle t (A:=B) (X:=auxHom α (Cfg d m) (W.incoming A i))
      (fun k hk => Slot.Idle.aux (W.incoming_commute (hab k hk) (hb k hk).symm))
  have hs : Commute (W.shift m t α) R := W.shift_aux _ _ _
  rw [walk,walk,contacts_append,contacts_append,contacts_cons]
  have hh := he.right (W.contacts m t B * W.shift m t α)
  simp only [mul_assoc] at hh ⊢
  rw [hc.symm.left_comm,hs.symm.eq] at hh
  exact hh

structure Resolved (A : List (Slot T α)) (H : PairM α (Cfg d m))
    (L R : List (Slot T α)) : Prop where
  perm : (L++R).Perm A
  unit : IsUnitary H
  idle : ∀ i : Slot T α, i.Away A → i.Idle H
  slide : ∀ t, Lower A t →
    Phase (raise T t H * W.walk m t A)
      (W.walk m t L * W.contacts m t R * raise T t H)

namespace Resolved

variable {W} {L R : List (Slot T α)} {H : PairM α (Cfg d m)}

lemma empty : W.Resolved ([] : List (Slot T α)) (1:PairM α (Cfg d m)) [] [] where
  perm := .refl _
  unit := .one
  idle _ _ _ := Commute.one_right _
  slide t _ := by
    simp only [walk,contacts_prod,List.map_nil,List.prod_nil,raise,map_one,mul_one,one_mul]
    exact .refl _

lemma active (hr : W.Resolved A H L R) (hi : i.Away A) :
    W.Resolved (A++[i]) (H * W.sweep m i) L (R++[i]) where
  perm := by rw [← List.append_assoc]; exact hr.perm.append_right _
  unit := hr.unit.mul (W.sweep_unit _ _)
  idle j hj := by
    have hg := hr.idle j (fun x hx => hj x (List.mem_append_left _ hx))
    apply hg.mul
    intro Y
    exact (W.sweep_commute _ (i:=i) (X:=j.put Y)
      (fun Z => (hj i (by simp) Y Z).symm)).symm
  slide t ht := by
    have hc := W.touch_idle t (hr.idle i hi)
    have hs := (hr.slide t (fun j hj => ht j (List.mem_append_left _ hj))).right
      (W.touch m t i * raise T t (W.sweep m i))
    rw [raise_mul,contacts_append,contacts_single,mul_assoc,W.active_step m t hi]
    simp only [mul_assoc] at hs ⊢
    rw [hc.symm.left_comm] at hs
    exact hs

lemma unused (hr : W.Resolved (A++B) H L R) (ha : Separated A) (hi : i.Away A)
    (hab : Independent B A) (hb : i.Away B) (hl : Lower A i.level) :
    W.Resolved (A++i::B) (H*auxHom α _ (W.incoming A i)) (i::L) R where
  perm := (hr.perm.cons _).trans List.perm_middle.symm
  unit := hr.unit.mul ((W.incoming_unit hi).map (auxStar _ _))
  idle j hj := by
    have h₁ : j.Away A := fun x hx => hj x (List.mem_append_left _ hx)
    have h₂ : j.Away B := fun x hx => hj x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    exact (hr.idle j (h₁.append h₂)).mul
      (Slot.Idle.aux (W.incoming_commute h₁ (hj i (by simp))))
  slide t ht := by
    have hh : Lower (A++B) t := by
      intro j hj
      apply ht
      simp only [List.mem_append,List.mem_cons] at hj ⊢
      tauto
    have hs := (W.unused_step m ha hi hab hb hl (ht i (by simp))).left (raise T t H)
    have hc := W.touch_idle t (hr.idle i (hi.append hb))
    have hd := ((hr.slide t hh).left (W.touch m t i)).right
      (raise T t (auxHom α _ (W.incoming A i)))
    rw [raise_mul]
    simp only [walk,contacts_cons,mul_assoc] at hs hd ⊢
    rw [hc.symm.left_comm] at hs
    exact hs.trans hd

end Resolved
end Network
end Laurent
end Kpz.ThermalCurrent
