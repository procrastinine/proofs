import Kpz.ThermalState.FusionSpin

/-!
# Exchanging an arbitrary rectangular auxiliary spin and a string of defining spins

The ordered product exchanges the auxiliary spin with the level-one
operator of the string before projection to the physical representation.
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}


open Kpz.CurrentBound
variable {N : ℕ} {G : LieAlg N} {A : Rep G α} {F : Rep G (Fin d)}
  {R : RectangleModule α d a s}

lemma slotL (A : Rep G α) (p : Fin n) (x : Fin N) :
    thA (d:=d) p (siteL A x) = siteL A x := thA_aux p (A.T x)

lemma slotR (F : Rep G (Fin d)) (p : Fin n) (x : Fin N) :
    thA (α:=α) p (siteR F x) = spinSlot α F p x := thA_site p (F.T x)

lemma external (F : Rep G (Fin d)) (hp : p ≠ q) (M : PairM α (Fin d)) (x : Fin N) :
    Commute (thA p M) (spinSlot α F q x) :=
  (commute_siteHom_thA (fun i j => loc_comm hp.symm (F.T x) (eu i j)) M).symm

theorem slot_exchange (h : CasimirShift A F (flatten R.centered)) (ha : a ≤ d)
    (z : ℂ) (p : Fin (b*m)) :
    BlockExchange G (siteL A) (fun x => z • siteL A x)
      (spinSlot α F p) (intrinsic (spinSlot α F) p) (thA p (slotGate R z p)) := by
  have hs : flatten R.centered * flatten R.centered =
      ((RectangleModule.halfWidth a s : ℂ)^2) • 1 := by
    rw [← map_mul,(R.centered_quadratic ha).square,map_smul,map_one]
  have e := h.exchange hs z (-Complex.I * (slotShift p:ℂ))
  have hh : thA p ((z- -Complex.I * (slotShift p:ℂ)) • 1 +
        Complex.I • flatten R.centered) = thA p (slotGate R z p) := by
    simp only [slotGate,spectralFactor,map_add,map_smul,map_one,neg_mul,sub_neg_eq_add,
      add_comm z]
  constructor
  · intro x
    have he := congrArg (thA p) (e.spin x).eq
    simp only [map_mul,hh] at he
    simp only [map_add,slotL,slotR] at he
    exact he
  intro x
  have he := congrArg (thA p) (e.order x)
  simp only [map_mul,hh] at he
  simp only [map_add,map_sub,map_smul,twist_map,slotL,slotR] at he
  exact he

theorem slots_exchange (h : CasimirShift A F (flatten R.centered)) (ha : a ≤ d)
    (z : ℂ) :
    BlockExchange G (siteL A) (fun x => z • siteL A x)
      (spinOn (spinSlot α F) univ)
      (levelOneOn G (spinSlot α F) (intrinsic (spinSlot α F)) univ)
      (orderedSlots (slotGate (b:=b) (m:=m) R z)) := by
  have hl : (List.finRange (b*m)).toFinset = univ := by ext; simp
  have hc := BlockExchange.through (spinSlot α F) (intrinsic (spinSlot α F))
    (slot_exchange (b:=b) (m:=m) h ha z)
    (fun p q hp => external F hp (slotGate R z p))
    (fun p q hp x => (external F hp (slotGate R z p) x).smul_right _)
    (fun p q hp x y => by rw [← slotR]; exact external F hp _ y)
    (List.pairwise_lt_finRange (b*m))
  rw [hl] at hc
  exact hc

end Kpz.ThermalState.Fusion
