module

public import Quench.Three.Characters.ThetaAngles
public import Quench.Three.Characters.ThetaResidue

/-!
# Separation of the cosine transform into the two sine factors
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

theorem cosine_pair (k m n : ℕ) {x y : ℝ} (hx : ((m:ℝ)+n)*π/60 = x)
    (hy : ((n:ℝ)-m)*π/60 = y) :
    wave (m*k) - wave (n*k) = 2 * (Real.sin (k*x):ℂ) * (Real.sin (k*y):ℂ) := by
  rw [wave,wave,← ofReal_sub,Real.cos_sub_cos]
  have h₁ : (((m*k:ℕ):ℝ)*π/30+((n*k:ℕ):ℝ)*π/30)/2 = k*x := by rw [← hx];push_cast;ring
  have h₂ : (((m*k:ℕ):ℝ)*π/30-((n*k:ℕ):ℝ)*π/30)/2 = -(k*y) := by rw [← hy];push_cast;ring
  rw [h₁,h₂,Real.sin_neg]
  push_cast
  ring

theorem cosine_flip (k : ℕ) {m : ℕ} (hm : m ≤ 30) :
    wave ((30-m)*k) = (Real.cos (k*π):ℂ) * wave (m*k) := by
  have h : (((30-m)*k:ℕ):ℝ)*π/30 = k*π-((m*k:ℕ):ℝ)*π/30 := by
    rw [Nat.cast_mul,Nat.cast_sub hm]
    push_cast
    ring
  rw [wave,wave,h,Real.cos_sub,Real.sin_nat_mul_pi,zero_mul,add_zero,ofReal_mul]

theorem cosine_four (k : ℕ) {m n : ℕ} (hm : m ≤ 30) (hn : n ≤ 30) {x : ℝ}
    (hx : ((m:ℝ)+n)*π/60 = x) (hy : ((n:ℝ)-m)*π/60 = π/6) :
    wave (m*k) - wave (n*k) + wave ((30-n)*k) - wave ((30-m)*k) =
      ((sixths k:ℤ):ℂ) * (2 * (Real.sin (k*x):ℂ)) := by
  rw [cosine_flip k hn,cosine_flip k hm,
    show ((sixths k:ℤ):ℂ) = ((sixths k:ℝ):ℂ) by simp,sixths_value,
    show (k:ℝ)*π/6 = k*(π/6) by ring,ofReal_mul,ofReal_sub,ofReal_one]
  linear_combination (1 - (Real.cos (k*π):ℂ)) * cosine_pair k m n hx hy

theorem factorization (i : Index) (k : ℕ) :
    (combine i fun m => wave (m*k)) =
      (Real.sqrt 15:ℂ) * value (vertical (first i) k • horizontal (second i) k) := by
  have h : ((halves k:ℤ):ℂ) = (Real.sin (k*π/2):ℂ) := by
    rw [← halves_value,ofReal_intCast]
  rw [map_zsmul,zsmul_eq_mul,mul_left_comm,horizontal,fifths_value]
  fin_cases i <;> norm_num [combine,vertical,first,second,h,-ofReal_sin]
  · have ht := cosine_four k (m := 1) (n := 11) (by decide) (by decide) (x := π/5)
      (by push_cast;ring) (by push_cast;ring)
    rw [show (k:ℝ)*(π/5) = k*π/5 by ring,one_mul] at ht
    exact ht
  · have ht := cosine_four k (m := 7) (n := 17) (by decide) (by decide) (x := 2*π/5)
      (by push_cast;ring) (by push_cast;ring)
    rw [show (k:ℝ)*(2*π/5) = 2*k*π/5 by ring] at ht
    exact ht
  · have ht := cosine_pair k 3 27 (x := π/2) (y := 2*π/5)
      (by push_cast;ring) (by push_cast;ring)
    rw [show (k:ℝ)*(π/2) = k*π/2 by ring,show (k:ℝ)*(2*π/5) = 2*k*π/5 by ring] at ht
    rw [ht]
    ring
  have ht := cosine_pair k 9 21 (x := π/2) (y := π/5)
    (by push_cast;ring) (by push_cast;ring)
  rw [show (k:ℝ)*(π/2) = k*π/2 by ring,show (k:ℝ)*(π/5) = k*π/5 by ring] at ht
  rw [ht]
  ring

end Quench.Potts.Three.Modular
end
