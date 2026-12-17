import Kpz.ThermalCurrent.VertexLaurentPair

/-!
# Removing a fresh copy from a tracial pairing

Both the old register and each added copy are embedded in a fixed
ambient matrix algebra. To take a partial trace, enlarge the old
register by one copy and use the induced product homomorphism.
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


lemma incoming_last (t : ℕ) (A : List (Slot T α)) :
    W.incoming (A.map (Slot.map (auxStar α (T.Carrier t))))
      (last T α t) = W.future t A := by
  rw [incoming,List.map_map,future]
  exact congrArg List.prod (List.map_congr_left fun j _ => W.link_last t j)

lemma join_map (f : Emb α δ) (g : Emb β δ) (hc : ∀ X Y, Commute (f X) (g Y))
    (A : List (Slot T α)) :
    (A.map (Slot.map (auxStar α β))).map (Slot.map (productStar f g hc)) =
      A.map (Slot.map f) := by
  rw [List.map_map]
  exact List.map_congr_left fun j _ => Slot.join_aux _ _ _ _

lemma joined_walk (f : Emb α δ) (j : Slot T δ)
    (hc : ∀ X Y, Commute (f X) (j.put Y)) (A : List (Slot T α)) (m : ℕ) :
    extendStar (Cfg d m) (productStar f j.put hc) (W.walk m j.level A) =
      auxHom δ _ (W.incoming (A.map (Slot.map f)) j) * (W.sweep m j)ᴴ := by
  have hl : (last T α j.level).map (productStar f j.put hc) = j := by
    have hs : (productStar f j.put hc).comp (siteStar _ _) = j.put :=
      StarAlgHom.ext (productStar_site f j.put hc)
    change (⟨j.level,(productStar f j.put hc).comp (siteStar _ _)⟩ : Slot T δ) = j
    rw [hs]
  rw [walk,contacts,shift,map_mul,extendStar_aux,star_adj,extendStar_right,
    ←incoming_last,incoming_map,hl,join_map]
  rfl

def Clear (f : Emb α δ) (D : List (Slot T δ)) :=
  ∀ i ∈ D, ∀ X Y, Commute (f X) (i.put Y)

lemma Clear.join {f : Emb α δ} {D : List (Slot T δ)} {j : Slot T δ}
    (h : Clear f D) (hj : j.Away D) (hc : ∀ X Y, Commute (f X) (j.put Y)) :
    Clear (productStar f j.put hc) D := by
  intro i hi X Y
  rw [productStar_apply]
  exact insertPair_commutes _ _ _ _ (fun Z => h i hi Z Y) (fun Z => hj i hi Z Y)

/-- Each unmatched copy contributes exactly one application of the
same channel. No factor depending on the dimension occurs. -/
lemma peel [Nonempty α] [Nonempty δ] {D : List (Slot T δ)}
    (hd : Separated D) (hl : AtLevel D t) (f : Emb α δ) (hc : Clear f D)
    (A : List (Slot T α)) (X Y : PairM α (Cfg d m)) :
    paired (extendStar _ f X)
      (turnBy (W.whole m (A.map (Slot.map f)) D) (extendStar _ f Y)) =
      paired X ((W.read m t A ^ D.length) Y) := by
  induction D using List.reverseRecOn generalizing α with
  | nil =>
    have hh : W.whole m (A.map (Slot.map f)) [] = 1 := by
      simp [whole,bridge,rows]
    rw [hh,turnBy,one_mul,conjTranspose_one,mul_one]
    exact paired_map _ _ _
  | append_singleton D j ih =>
    have ht := hl j (by simp)
    subst t
    obtain ⟨hD,_,hj⟩ := separated_iff.mp hd
    have ha : j.Away D := hj.symm j (by simp)
    have hb := hc j (by simp)
    have hg : Clear f D := fun i hi => hc i (List.mem_append_left _ hi)
    have hh : j.Away (A.map (Slot.map f)) := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
      exact fun Z U => (hb (a.put U) Z).symm
    let g := productStar f j.put hb
    have he := ih hD (fun i hi => hl i (List.mem_append_left _ hi)) g (hg.join ha hb)
      (A.map (Slot.map (auxStar α (T.Carrier j.level))))
      (turnBy (W.walk m j.level A)ᴴ (raise T j.level X)) (raise T j.level Y)
    have hp : (W.read m j.level (A.map (Slot.map (auxStar α (T.Carrier j.level))))
        ^ D.length) (raise T j.level Y) =
        raise T j.level ((W.read m j.level A ^ D.length) Y) :=
      (W.read_map (auxStar _ _) _ _ _ _).symm
    unfold g at he
    rw [turn_map,star_adj,joined_walk,join_map,
      show extendStar _ (productStar f j.put hb) (raise T j.level X) = extendStar _ f X from
        extendStar_left _ _ _ _,
      show extendStar _ (productStar f j.put hb) (raise T j.level Y) = extendStar _ f Y from
        extendStar_left _ _ _ _,hp,paired_turn (W.walk m j.level A),paired_walk] at he
    rw [whole_append _ hh ha,← turnBy_comp,paired_move,List.length_append,
      List.length_singleton,pow_succ',mul_apply_eq_comp]
    exact he

end Network
end Laurent
end Kpz.ThermalCurrent
