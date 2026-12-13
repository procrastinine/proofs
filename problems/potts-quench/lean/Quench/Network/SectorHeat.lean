module

public import Quench.Network.Connected
public import Quench.Network.Sector

/-!
# Strict positivity of imaginary-time propagation at fixed total residue
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable [Fintype E] {P : Network J E} {s : ZMod Q}

open NormedSpace

def reaches (P : Network J E) (k l : Sector J s) :=
  ∀ t : ℝ, 0 < t → 0 < exp (t • block P s) k l

theorem stationary (P : Network J E) (k : Sector J s) : reaches P k k := by
  let : Nonempty (Sector J s) := ⟨k⟩
  exact fun _ ht => lt_of_lt_of_le one_pos (Heat.exp_diagonal (block_nonneg P s) ht.le k)

theorem compose {k l r : Sector J s} (h : reaches P k l) (h' : reaches P l r) :
    reaches P k r := by
  let : Nonempty (Sector J s) := ⟨k⟩
  intro t ht
  have hh := half_pos ht
  rw [← add_halves t,add_smul,Matrix.exp_add_of_commute _ _ (Commute.refl _),Matrix.mul_apply]
  exact sum_pos' (fun i _ => mul_nonneg
    (Heat.exp_nonneg (block_nonneg P s) hh.le _ _)
    (Heat.exp_nonneg (block_nonneg P s) hh.le _ _))
    ⟨l,mem_univ _,mul_pos (h _ hh) (h' _ hh)⟩

theorem carries {e : E} (he : 0 < P.exchange e) (u : R) (k : Sector J s)
    (h : total (k.val + move (P.ends e) u) = s) :
    reaches P (⟨k.val + move (P.ends e) u,h⟩ : Sector J s) k := by
  let : Nonempty (Sector J s) := ⟨k⟩
  intro t ht
  refine lt_of_lt_of_le ?_ (Heat.exp_lower (block_nonneg P s) ht.le _ _)
  rw [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (by split <;> simp) (mul_pos ht (dual_move P he u k.val))

theorem block_positive [Nonempty J] (hc : P.Connected) (k l : Sector J s)
    (t : ℝ) (ht : 0 < t) : 0 < exp (t • block P s) k l := by
  let f (v : X) := ∃ hv : total v = s, reaches P (⟨v,hv⟩ : Sector J s) l
  have push (e) (he : 0 < P.exchange e) (u : R) (x : X) (h : f x) :
      f (x + move (P.ends e) u) := by
    obtain ⟨hx,hr⟩ := h
    have hk : total (x + move (P.ends e) u) = s := by rw [total_add,move_total,add_zero,hx]
    exact ⟨hk,compose (carries he u ⟨x,hx⟩ hk) hr⟩
  have eq : f k.val = f l.val := by
    refine along hc (fun e he u x => propext ⟨?_,push e he u x⟩) (k.property.trans l.property.symm)
    intro h
    simpa only [move_neg,add_neg_cancel_right] using push e he (-u) _ h
  have hf : f l.val := ⟨l.property,stationary P l⟩
  obtain ⟨_,hr⟩ := eq.mpr hf
  exact hr t ht

end Quench.FK.Network.Fourier
end
