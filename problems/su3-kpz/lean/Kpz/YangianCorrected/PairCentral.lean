import Kpz.YangianCorrected.PairLadder
import Kpz.Yangian.MixedLegs

/-!
# Simultaneous commutants of the auxiliary pair
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}


open Mixed

theorem spin_scalar (s : ℕ) : ScalarComm (leftGen s) := by
  intro Y hY
  apply symRep_commutant (by decide : 2 ≤ 2)
  intro a b
  have h := (symRep 2 s).tr
  rw [Fin.sum_univ_two] at h
  have h₁ := hY Axis.h
  change Commute Y ((symRep 2 s).g 0 0 - (symRep 2 s).g 1 1) at h₁
  have h₂ : Commute Y ((symRep 2 s).g 0 0 + (symRep 2 s).g 1 1) := by
    rw [h]
    exact (Commute.one_right _).smul_right _
  fin_cases a <;> fin_cases b
  · apply twice_cancel
    change 2*(Y * (symRep 2 s).g 0 0) = 2*((symRep 2 s).g 0 0 * Y)
    have he := (h₂.add_right h₁).eq
    linear_combination (norm := noncomm_ring) he
  · exact (hY Axis.e).eq
  · exact (hY Axis.f).eq
  · apply twice_cancel
    change 2*(Y * (symRep 2 s).g 1 1) = 2*((symRep 2 s).g 1 1 * Y)
    have he := (h₂.sub_right h₁).eq
    linear_combination (norm := noncomm_ring) he

lemma scalar_pair {Y : PairM (SymIdx 2 s) (SymIdx 2 t)}
    (ha : ∀ i, Commute Y (symA s t i)) (hb : ∀ i, Commute Y (symB s t i)) :
    ∃ z : ℂ, Y = z • 1 := by
  rw [reg_eq] at ha
  rw [site_eq] at hb
  have he := (spin_scalar s).first Y ha
  have hi (a : Axis) : Commute (trL Y) (leftGen t a) := by
    have hf := (hb a).eq
    rw [he,sitSpin,Function.comp_apply,← map_mul,← map_mul] at hf
    exact kron_left_injective (ι:=SymIdx 2 s) hf
  obtain ⟨z,hz⟩ := spin_scalar t _ hi
  exact ⟨z,he.trans (by rw [hz,map_smul,map_one])⟩

variable {α : Type} [Fintype α] [DecidableEq α]

lemma physical_only {X : PairM (SymIdx 2 s × SymIdx 2 t) α}
    (ha : ∀ i, Commute X (firstTwo _ _ α (symA s t i)))
    (hb : ∀ i, Commute X (firstTwo _ _ α (symB s t i))) :
    X = lastOnly _ _ α (trL X) := by
  apply ext_entry
  intro i k
  have hc (Y : PairM (SymIdx 2 s) (SymIdx 2 t))
      (hy : Commute X (firstTwo _ _ α Y)) : Commute (Mixed.entry i k X) Y := by
    have he := congrArg (Mixed.entry i k) hy.eq
    rw [firstTwo,entry_mul_aux,entry_aux_mul] at he
    exact he
  obtain ⟨z,hz⟩ := scalar_pair (fun a => hc _ (ha a)) (fun a => hc _ (hb a))
  rw [lastOnly,entry_site,entry_trL,hz,ntr_smul,ntr_one,mul_one]

end Kpz.Yangian.Corrected.Symmetric.Pair

