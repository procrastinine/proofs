module

public import Quench.Three.Characters.BiSeries

/-!
# Rank one of the matrix of microscopic descendant multiplicities

Letting the right temperature tend to zero identifies the generating
function for the left descendants above a primary. Uniqueness of the
two single-variable expansions then factors every joint count.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase

variable {z : ℂ}

theorem fringe_zero (i : Index) (hz : 0 < z.im) :
    fringe i z 0 = weight i * normalized i z := by
  have h := (normalized_axis i).const_mul ((weight i:ℂ)*normalized i z)
  rw [mul_one] at h
  exact tendsto_nhds_unique (fringe_expansion i hz).constant h

theorem edge_expansion (i : Index) :
    Expansion (fun m => (coeff i m 0:ℂ)) (fun z => weight i * normalized i z) := by
  intro z hz
  dsimp only
  rw [← fringe_zero i hz]
  exact (fringe_summable i 0 hz).hasSum

theorem primary (i : Index) : (coeff i 0 0 : ℝ) = weight i := by
  have he := (normalized_axis i).const_mul (weight i:ℂ)
  rw [mul_one] at he
  apply ofReal_injective
  rw [ofReal_natCast]
  exact tendsto_nhds_unique (edge_expansion i).constant he

theorem fringe_eq (i : Index) (n : ℕ) (hz : 0 < z.im) :
    fringe i z n = normalized i z * coeff i n 0 := by
  have h := ((edge_expansion i).mul (normalized i z)).congr
    (G := fun t => weight i * normalized i z * normalized i t) (by intros;ring)
  exact congrFun ((fringe_expansion i hz).unique h) n

theorem row_expansion (i : Index) (n : ℕ) :
    Expansion (fun m => (coeff i m n:ℂ)) (fun z => normalized i z * coeff i n 0) := by
  intro z hz
  dsimp only
  rw [← fringe_eq i n hz]
  exact (fringe_summable i n hz).hasSum

theorem rank_one (i : Index) (m n : ℕ) :
    coeff i 0 0 * coeff i m n = coeff i m 0 * coeff i n 0 := by
  have h := ((edge_expansion i).mul (coeff i n 0:ℂ)).congr
    (G := fun z => weight i * (normalized i z * coeff i n 0)) (by intros;ring)
  have he := congrFun (((row_expansion i n).mul (weight i:ℂ)).unique h) m
  rw [← primary i,ofReal_natCast,mul_comm (coeff i n 0:ℂ)] at he
  exact_mod_cast he

theorem primary_eq (i : Index) : coeff i 0 0 = if first i then 2 else 1 := by
  have h := primary i
  unfold weight at h
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    exact_mod_cast h
  rw [ite_eq_right hi] at h
  exact_mod_cast h

theorem primary_pos (i : Index) : 0 < coeff i 0 0 := by
  rw [primary_eq]
  split <;> decide

theorem primary_dvd (i : Index) (n : ℕ) : coeff i 0 0 ∣ coeff i n 0 := by
  have h : coeff i 0 0 ∣ coeff i n 0 * coeff i n 0 := ⟨_,(rank_one i n n).symm⟩
  rw [primary_eq] at h ⊢
  split
  · rename_i hi
    rw [ite_eq_left hi,Nat.prime_two.dvd_mul] at h
    exact h.elim id id
  exact one_dvd _

def descendant (i : Index) (m : ℕ) := coeff i m 0 / coeff i 0 0

theorem edge (i : Index) (n : ℕ) : coeff i n 0 = coeff i 0 0 * descendant i n :=
  (Nat.mul_div_cancel' (primary_dvd _ _)).symm

theorem descendant_zero (i : Index) : descendant i 0 = 1 := Nat.div_self (primary_pos i)

theorem multiplicity_formula (i : Index) (m n : ℕ) :
    coeff i m n = coeff i 0 0 * descendant i m * descendant i n := by
  apply Nat.eq_of_mul_eq_mul_left (primary_pos i)
  rw [rank_one,edge i m,edge i n]
  ring

theorem character_expansion (i : Index) :
    Expansion (fun n => (descendant i n:ℂ)) (normalized i) := by
  intro z hz
  have hi : (weight i:ℂ) ≠ 0 := ofReal_ne_zero.mpr (weight_pos i).ne'
  have h := ((edge_expansion i) z hz).div_const (weight i:ℂ)
  rw [mul_div_cancel_left₀ _ hi] at h
  refine h.congr_fun fun n => ?_
  dsimp only
  rw [edge i n,Nat.cast_mul,← ofReal_natCast (coeff i 0 0),primary,mul_assoc,
    mul_div_cancel_left₀ _ hi]

end Quench.Potts.Three.Modular
end
