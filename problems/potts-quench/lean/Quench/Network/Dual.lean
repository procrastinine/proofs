module

public import Quench.Network.Site
public import Quench.Network.Moves

/-!
# The nonnegative generator on the configurations of Fourier residues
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

variable [Fintype E] (P : Network J E)

def fieldWeight (k : X) := ∑ j, P.field j * (q R * δ (k j) 0)

def dual (Q : ℕ) [NeZero Q] : Matrix (J → ZMod Q) (J → ZMod Q) ℝ := fun l k =>
  δ l k * fieldWeight P k + ∑ e, P.exchange e * hop (P.ends e) l k

theorem dual_nonneg (l k : X) : 0 ≤ dual P Q l k :=
  add_nonneg (mul_nonneg (δ_nonneg _ _) (sum_nonneg fun _ _ =>
    mul_nonneg (P.field_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (δ_nonneg _ _))))
    (sum_nonneg fun _ _ => mul_nonneg (P.exchange_nonneg _) (hop_nonneg _ _ _))

theorem dual_symm (l k : X) : dual P Q l k = dual P Q k l := by
  by_cases h : l = k
  · rw [h]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun e _ => ?_)
  · simp [δ,h,Ne.symm h]
  rw [hop_symm]

theorem dual_zero {l k : X} (h : total l ≠ total k) : dual P Q l k = 0 := by
  have he : l ≠ k := mt (congrArg total) h
  simp [dual,δ,he,hop_total _ h]

theorem dual_move {e : E} (he : 0 < P.exchange e) (u : R) (k : X) :
    0 < dual P Q (k + move (P.ends e) u) k := by
  refine add_pos_of_nonneg_of_pos (mul_nonneg (δ_nonneg _ _) (sum_nonneg fun _ _ =>
    mul_nonneg (P.field_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (δ_nonneg _ _)))) ?_
  exact sum_pos' (fun _ _ => mul_nonneg (P.exchange_nonneg _) (hop_nonneg _ _ _))
    ⟨e,mem_univ _,mul_pos he (hop_pos _ _ _)⟩

omit [Fintype E] in
theorem field_wave (a k : X) :
    ∑ b, ((∑ j, P.field j * recolour j a b : ℝ) : ℂ) * wave k b =
      (fieldWeight P k : ℂ) * wave k a := by
  simp only [fieldWeight,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_assoc,← mul_sum,recolour_wave]

theorem bond_wave (a k : X) :
    ∑ l, wave l a * ((∑ e, P.exchange e * hop (P.ends e) l k : ℝ) : ℂ) =
      (∑ e, (P.exchange e : ℂ) * (q R * (δ (a (P.ends e).1) (a (P.ends e).2) : ℂ))) *
        wave k a := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_left_comm (wave _ _) (P.exchange e : ℂ),← mul_sum,hop_wave,mul_assoc]

end Quench.FK.Network.Fourier
end
