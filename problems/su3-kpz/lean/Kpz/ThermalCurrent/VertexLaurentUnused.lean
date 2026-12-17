import Kpz.ThermalCurrent.VertexLaurentLayer

/-!
# Reading the unused registers

The effective channel of one later copy intertwines conjugation by an
earlier resolved product with the channel for just its unused slots.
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


abbrev read (m t : ℕ) (A : List (Slot T α)) := observe (W.future t A) (W.row m t)

lemma read_map (f : Emb α β) (A : List (Slot T α)) (t n : ℕ) (X : PairM α (Cfg d m)) :
    extendStar (Cfg d m) f ((W.read m t A ^ n) X) =
      (W.read m t (A.map (Slot.map f)) ^ n) (extendStar _ f X) := by
  rw [read,observe_power,future_map]

lemma read_idle (hA : Separated A) (hi : i.Away A)
    (t n : ℕ) (X : Mat (Cfg d m)) :
    i.Idle ((W.read m t A ^ n) (siteHom α _ X)) := by
  intro Z
  obtain ⟨l,f,hf,hc⟩ := hA.realize
  have hh : ∀ Y, Commute (f Y) (i.put Z) := hc _ fun j hj Y => (hi j hj Z Y).symm
  rw [hf,←extendStar_site f,←read_map]
  exact (extendStar_commutes _ _ _ hh).symm

lemma read_eq (t : ℕ) (A : List (Slot T α)) (X : PairM α (Cfg d m)) :
    W.read m t A X = eraseMiddle (turnBy (W.walk m t A) (raise T t X)) :=
  observe_eq _ _ _

lemma unturn {H E F : Mat α} (hu : IsUnitary H) (hp : Phase (H*E) (F*H)) :
    Phase (E*Hᴴ) (Hᴴ*F) := by
  have h := (hp.left Hᴴ).right Hᴴ
  rwa [←mul_assoc,hu.left,one_mul,←mul_assoc Hᴴ F,mul_assoc _ H,hu.right,mul_one] at h

namespace Resolved

variable {W} {L R : List (Slot T α)} {H : PairM α (Cfg d m)}

lemma read_once (hr : W.Resolved A H L R) (ht : Lower A t)
    (Y : PairM α (Cfg d m)) (hi : ∀ i ∈ R, i.Idle Y) :
    W.read m t A (turnBy Hᴴ Y) = turnBy Hᴴ (W.read m t L Y) := by
  have hh : IsUnitary (raise T t H) :=
    hr.unit.map (extendStar _ (auxStar _ _))
  have he := (unturn hh (hr.slide t ht)).turn (raise T t Y)
  have hc := (W.contacts_unit m t R).commute_turn (W.contacts_idle t hi)
  have hg : raise T t (turnBy Hᴴ Y) = turnBy (raise T t H)ᴴ (raise T t Y) := by
    rw [show (raise T t H)ᴴ = raise T t Hᴴ from left_adj H]
    exact turn_map (extendStar _ (auxStar _ _)) Hᴴ Y
  rw [read_eq,read_eq,hg,turnBy_comp,he,←turnBy_comp,←turnBy_comp,hc,
    show (raise T t H)ᴴ = raise T t Hᴴ from left_adj H,middle_turn]

lemma read_power (hr : W.Resolved A H L R) (ha : Separated A) (ht : Lower A t)
    (X : Mat (Cfg d m)) (n : ℕ) :
    (W.read m t A ^ n) (turnBy Hᴴ (siteHom α _ X)) =
      turnBy Hᴴ ((W.read m t L ^ n) (siteHom α _ X)) := by
  have he : Separated (L++R) :=
    (hr.perm.pairwise_iff (fun h => Slot.Apart.symm h)).mpr ha
  obtain ⟨hl,_,hc⟩ := separated_iff.mp he
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
    exact hr.read_once ht _ (fun i hi => W.read_idle hl (hc.symm i hi) _ _ _)

lemma read_norm [Nonempty α] (hr : W.Resolved A H L R) (ha : Separated A)
    (ht : Lower A t) (X : Mat (Cfg d m)) (n : ℕ) :
    normalizedHS ((W.read m t A ^ n) (turnBy Hᴴ (siteHom α _ X))) =
      normalizedHS ((W.read m t L ^ n) (siteHom α _ X)) := by
  rw [hr.read_power ha ht]
  exact normalizedHS_hom (turnHom _ hr.unit.adj.left) _

end Resolved

end Network
end Laurent
end Kpz.ThermalCurrent
