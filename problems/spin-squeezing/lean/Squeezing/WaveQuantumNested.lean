module

public import Squeezing.WaveQuantumSupport

@[expose] public section

/-!
# Uniform bounds for iterated commutators of a local interaction
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

variable {bs : List Bool} {k : ℕ}

theorem Form.iterate (h : Form R D bs.length n c A) (hd : 0 ≤ D)
    (hp : 1 ≤ amplitude R*(amplitude R*D)) (hk : n+bs.length ≤ k) :
    Form R D 0 (n+bs.length) (c*(k*(amplitude R*D))^bs.length)
      (nested (bs.map letter) A) := by
  induction bs generalizing n c A with
  | nil => simpa [nested] using h
  | cons b bs ih =>
    rw [List.length_cons] at hk h
    simp only [List.map_cons,List.length_cons,nested]
    have hh := ih (h.difference hd hp b) (by omega)
    apply hh.grow (by omega)
    have ha := mul_nonneg (amplitude_nonneg R) hd
    rw [pow_succ' _ bs.length,←mul_assoc c,show c*(k*(amplitude R*D)) = k*c*(amplitude R*D)
      by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show (n:ℝ) ≤ k by exact_mod_cast (show n ≤ k by omega)) h.positive) ha)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) _)

theorem rate_lower (hR : 0 < R) (m : ℕ) :
    1 ≤ amplitude R*(amplitude R*rate R m) := by
  rw [←mul_assoc,←sq,amplitude_sq hR,rate]
  field_simp
  nlinarith only [sq_nonneg (m:ℝ),(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

def factor (R : ℝ) (m : ℕ) := 128*(m+1:ℝ)^3/Real.sqrt R

theorem factor_nonneg (hR : 0 < R) (m : ℕ) : 0 ≤ factor R m := by
  unfold factor
  positivity

theorem rate_factor (hR : 0 < R) (m : ℕ) :
    (↑(8+m):ℝ)*(amplitude R*rate R m) ≤ factor R m := by
  rw [factor,amplitude,rate]
  push_cast
  have ht := Real.sqrt_pos.mpr hR
  calc
    _ = 16*(8+(m:ℝ))*(m+1:ℝ)^2/Real.sqrt R := by
      field_simp
      rw [Real.sq_sqrt hR.le]
      ring
    _ ≤ _ := by
      rw [pow_succ _ 2,←mul_assoc]
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m),sq_nonneg (m:ℝ),
        pow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) 3]

def edge (R : ℝ) := ⌊R+R/4⌋₊ + 1

theorem edge_gt (R : ℝ) : R+R/4 < (edge R:ℝ) := by
  simp only [edge,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem edge_le (hR : 8 ≤ R) : (edge R:ℝ) ≤ 2*R := by
  simp only [edge,Nat.cast_add,Nat.cast_one]
  linarith only [hR,Nat.floor_le (show 0 ≤ R+R/4 by linarith)]

/-- All choices of creation and annihilation operators have the same
bound. Absolute constants and the support threshold are explicit. -/
theorem Supported.nested_bound (h : Supported (edge R) A)
    (g : Form R (rate R bs.length) bs.length n c A)
    (hR : 8 ≤ R) (hm : (bs.length:ℝ) ≤ R/4) (hn : n ≤ 8)
    (v : ℕ → E) (hl : edge R+bs.length ≤ l) :
    mass l (nested (bs.map letter) A v) ≤ c*factor R bs.length^bs.length*mass l v := by
  have hr : 0 < R := by linarith
  have hd := rate_nonneg hr bs.length
  have hh := g.iterate hd (rate_lower hr bs.length) (Nat.add_le_add_right hn bs.length)
  refine ((h.iterate bs).estimate hh hr ?_ v l).trans ?_
  · push_cast
    have hc : (n:ℝ) ≤ 8 := by exact_mod_cast hn
    linarith only [edge_le hR,hm,hc,hR]
  have hp := factor_nonneg hr bs.length
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (amplitude_nonneg _) hd))
    (rate_factor hr _) _) g.positive) (mass_mono hl v) (mass_nonneg _ _)
    (mul_nonneg g.positive (pow_nonneg hp _))

end Squeezing.WaveQuantum
