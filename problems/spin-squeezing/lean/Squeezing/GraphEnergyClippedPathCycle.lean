module

public import Squeezing.GraphEnergyClippedPath

@[expose] public section

/-!
# Sliding open intervals on a periodic chain

For each starting site the interval contains r+1 distinct sites. Every
directed bond occurs exactly r times as the starting site varies.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


variable [NeZero N]

def cycleBonds (v : Space N) (y z : ℝ) :=
  ∑ i : Fin N, expval (field y z i * field y z (i+1)) v

def cycleEnergy (v : Space N) :=
  ∑ i : Fin N, Radius.separation v i (i+1) ^ 2

theorem cycleEnergy_nn (v : Space N) : 0 ≤ cycleEnergy v :=
  sum_nonneg fun _ _ => sq_nonneg _

def window (h : r < N) (i : Fin N) : Fin (r+1) ↪ Fin N where
  toFun e := i + e.castLE h
  inj' := by
    intro a b he
    have h' : a.castLE h = b.castLE h := add_left_cancel he
    have h'' := congrArg Fin.val h'
    exact Fin.ext h''

theorem window_succ (h : r < N) (i : Fin N) (e : Fin r) :
    window h i e.succ = window h i e.castSucc + 1 := by
  change i + e.succ.castLE h = i + e.castSucc.castLE h + 1
  rw [add_assoc]
  congr 1
  apply Fin.ext
  have hr := e.isLt
  have hn : 1 < N := by omega
  have h₁ : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hn
  rw [Fin.val_add,Fin.val_castLE,Fin.val_castLE,Fin.val_succ,Fin.val_castSucc,
    h₁, Nat.mod_eq_of_lt (show e.val + 1 < N by omega)]

theorem window_sum (h : r < N) (e : Fin (r+1)) (f : Fin N → ℝ) :
    ∑ i, f (window h i e) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight (e.castLE h)) f

theorem window_bonds (h : r < N) (v : Space N) (y z : ℝ) :
    ∑ i, bonds (window h i) v y z = (r:ℝ)*cycleBonds v y z := by
  simp only [bonds,window_succ]
  rw [sum_comm]
  have hh (e : Fin r) := window_sum h e.castSucc
    (fun i => expval (field y z i * field y z (i+1)) v)
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cycleBonds]

theorem window_energy (h : r < N) (v : Space N) :
    ∑ i, energy (window h i) v = (r:ℝ)*cycleEnergy v := by
  simp only [energy,window_succ]
  rw [sum_comm]
  have hh (e : Fin r) := window_sum h e.castSucc
    (fun i => Radius.separation v i (i+1)^2)
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cycleEnergy]

theorem window_depleted (h : r < N) (v : Space N) :
    ∑ i, depleted (window h i) v = ((r:ℝ)+1)*expval (Radius.number N) v := by
  unfold depleted
  rw [sum_comm]
  have hh (e : Fin (r+1)) := window_sum h e (fun i => expval (Radius.occ i) v)
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Radius.number,eval_sum]

end Path

end Squeezing.GraphEnergy.Clipped
