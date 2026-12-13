module

public import Squeezing.ProductEnergyCollectiveLog

@[expose] public section

/-!
# Dynamical comparison for a rotational magnet in a selecting field

A field-pressure gap and three thermal moments suffice for a uniform
comparison of the physical quench with one-axis twisting. The initial
state is the actual Gibbs state of the rotational interaction in the
selecting field. The three moments refer to the easy-plane magnet at
the same inverse temperature.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Collective

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed Ward
open Velocity GibbsSymmetry GraphCost TowerIdentity

variable {N : ℕ} {K T : Op N} {β J a m A c l M r W C : ℝ}

def cost (β J a m A c l M r W : ℝ) :=
  torqueBound β l M (logBound (β*J/2) (β*a/2) m A c) r W

def Action (K T : Op N) (β J a m C : ℝ) :=
  ∀ t : ℝ,
    rms (initial K β J m)
        (translate (magnet K J a+T) (jx N) t - translate (ideal N a) (jx N) t) ≤
      C * |t| ∧
    rms (initial K β J m)
        (translate (magnet K J a+T) (jy N) t - translate (ideal N a) (jy N) t) ≤
      C * |t|

structure Moments (K T : Op N) (β J a l M r W : ℝ) : Prop where
  threshold : β < l
  positive : 0 < r
  energy : Exponential (Pointer.base (magnet K J a) β) T l M
  plus : Exponential (Pointer.base (magnet K J a) β) (comm T (raising N)) r W
  minus : Exponential (Pointer.base (magnet K J a) β) (comm T (lowering N)) r W

theorem from_log (hk : Rotational K) (hT : T.toLinearMap.IsSymmetric) (ht : Commute T (jz N))
    (hβ : 0 ≤ β) (hm : Moments K T β J a l M r W)
    {B : Op N} (d : Frame (mix (initial K β J m)) B)
    (hd : D₂ (mix (initial K β J m)) B (gibbsLog (magnet K J a) β) ≤ C) :
    Action K T β J a m (torqueBound β l M C r W) := by
  have he := hk.add (rotational N J)
  have hh : magnet K J a = K + exchange N J + ideal N a := by
    rw [magnet,reference,add_assoc]
  obtain ⟨hl,hr,hw,hp,hq⟩ := hm
  rw [hh] at hw hp hq hd
  intro t
  rw [hh]
  exact d.spin (a:=a) (mix_agree _) (initial_density hk _ _ _).positive
    he.symmetric hT he.x he.y he.z ht hβ hl hw hd hr hp hq t

theorem quench (hN : 0 < N) (hk : Rotational K) (h : Gap K β J m A c)
    (hv : 0 < β*a/2) (hβ : 0 ≤ β)
    (hT : T.toLinearMap.IsSymmetric) (ht : Commute T (jz N))
    (hm : Moments K T β J a l M r W) :
    Action K T β J a m (cost β J a m A c l M r W) := by
  obtain ⟨B,⟨d⟩,hd⟩ := log_comparison hN hk h hv
  exact from_log hk hT ht hβ hm d hd

theorem uniform (hv : 0 < β*a/2) (hβ : 0 ≤ β) (J m A c l M r W : ℝ) :
    ∃ C : ℝ, ∀ {n : ℕ}, 0 < n → ∀ K T : Op n,
      Rotational K → Gap K β J m A c → T.toLinearMap.IsSymmetric → Commute T (jz n) →
      Moments K T β J a l M r W → Action K T β J a m C := by
  refine ⟨cost β J a m A c l M r W,?_⟩
  intro n hn K T hk h hT ht hm
  exact quench hn hk h hv hβ hT ht hm

end Squeezing.ProductEnergy.Collective
