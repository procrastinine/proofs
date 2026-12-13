module

public import Quench.Network.Transform

/-!
# Transport of a residue along a positive exchange bond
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

def move (p : J × J) (u : R) : X := Pi.single p.1 u - Pi.single p.2 u

omit [Fintype J] [NeZero Q] in
theorem move_neg (p : J × J) (u : R) : move p (-u) = -move p u := by
  simp only [move,Pi.single_neg]
  abel

omit [NeZero Q] in
theorem move_total (p : J × J) (u : R) : total (move p u) = 0 := by
  simp only [move,total_sub,total_single,sub_self]

theorem wave_move (p : J × J) (u : R) (a : X) :
    wave (move p u) a = ZMod.stdAddChar (u * (a p.1 - a p.2)) := by
  rw [move,sub_eq_add_neg,← Pi.single_neg,sum_left,mark,mark,
    ← AddChar.map_add_eq_mul,neg_mul,← sub_eq_add_neg,mul_sub]

theorem exchange_wave (p : J × J) (a k : X) :
    ∑ u, wave (k+move p u) a = (q R:ℂ) * (δ (a p.1) (a p.2):ℂ) * wave k a := by
  simp only [sum_left,wave_move,← mul_sum,single_orthogonal]
  rw [mul_comm]

def hop (p : J × J) (l k : X) : ℝ := ∑ u, δ (k + move p u) l

theorem hop_nonneg (p : J × J) (l k : X) : 0 ≤ hop p l k :=
  sum_nonneg fun _ _ => δ_nonneg _ _

theorem hop_pos (p : J × J) (u : R) (k : X) : 0 < hop p (k + move p u) k :=
  sum_pos' (fun _ _ => δ_nonneg _ _) ⟨u,mem_univ _,by rw [δ_self];exact one_pos⟩

theorem hop_symm (p : J × J) (l k : X) : hop p k l = hop p l k := by
  unfold hop
  rw [← Equiv.sum_comp (Equiv.neg R) (fun u => δ (l + move p u) k)]
  refine sum_congr rfl fun u _ => ?_
  change δ (l + move p (-u)) k = _
  simp only [move_neg,δ,← sub_eq_add_neg,sub_eq_iff_eq_add]
  simp only [eq_comm]

theorem hop_total (p : J × J) {l k : X} (h : total l ≠ total k) : hop p l k = 0 := by
  refine sum_eq_zero fun u _ => ?_
  have hn : k+move p u ≠ l := fun he => h (by rw [← he,total_add,move_total,add_zero])
  simp [δ,hn]

theorem hop_wave (p : J × J) (a k : X) :
    ∑ l, wave l a * (hop p l k : ℂ) = (q R:ℂ) * (δ (a p.1) (a p.2):ℂ) * wave k a := by
  rw [← exchange_wave]
  simp only [hop,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp [δ,apply_ite Complex.ofReal,mul_ite]

end Quench.FK.Network.Fourier
end
