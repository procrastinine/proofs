module

public import Quench.Three.Characters.ThetaCharacters

/-!
# The sine factors of the sixty-point cosine sums
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

/-- After the square root in Poisson summation is cancelled, only
two real numbers occur. This map represents their integral combinations. -/
def value : (ℤ × ℤ) →+ ℂ where
  toFun p := p.1 * scale + p.2 * (scale * gold)
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,Int.cast_add];ring

def fifths (k : ℕ) : ℤ × ℤ :=
  ![(0,0),(1,0),(0,1),(0,1),(1,0),(0,0),(-1,0),(0,-1),(0,-1),(-1,0)]
    (Fin.ofNat 10 k)

def sixths (k : ℕ) : ℤ :=
  ![0,1,0,2,0,1,0,-1,0,-2,0,-1] (Fin.ofNat 12 k)

def halves (k : ℕ) : ℤ := ![0,1,0,-1] (Fin.ofNat 4 k)

def horizontal (b : Bool) (k : ℕ) : ℤ × ℤ := fifths (if b then 2*k else k)

def vertical (b : Bool) (k : ℕ) : ℤ := if b then halves k else sixths k

theorem sin_reduce (k d : ℕ) (hd : 0 < d) :
    Real.sin (k*π/d) = Real.sin ((k%(2*d):ℕ)*π/d) := by
  have h : (k:ℝ) = (k%(2*d):ℕ) + 2*(d:ℝ)*(k/(2*d):ℕ) := by
    exact_mod_cast (Nat.mod_add_div k (2*d)).symm
  rw [← Real.sin_add_nat_mul_two_pi (((k%(2*d):ℕ):ℝ)*π/d) (k/(2*d))]
  congr 1
  conv => lhs;rw [h]
  field_simp

theorem fifths_value (k : ℕ) :
    (Real.sqrt 15:ℂ) * value (fifths k) = 2 * (Real.sin (k*π/5):ℂ) := by
  have h₀ : (Real.sqrt 15:ℂ) * scale = 2 * (Real.sin (π/5) : ℂ) := by
    rw [scale,sinFive,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (show Real.sqrt 15 ≠ 0 by positivity))]
  have h₁ : (Real.sqrt 15:ℂ) * (scale * gold) = 2 * (Real.sin (2*π/5) : ℂ) := by
    rw [scale_gold,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (show Real.sqrt 15 ≠ 0 by positivity))]
  have h₃ : Real.sin (3*π/5) = Real.sin (2*π/5) := by
    rw [show 3*π/5 = π-2*π/5 by ring,Real.sin_pi_sub]
  have h₄ : Real.sin (4*π/5) = Real.sin (π/5) := by
    rw [show 4*π/5 = π-π/5 by ring,Real.sin_pi_sub]
  rw [show Real.sin (k*π/5) = Real.sin ((k%10:ℕ)*π/5) from sin_reduce k 5 (by decide)]
  generalize hk : k%10 = r
  have hr : r < 10 := hk ▸ Nat.mod_lt k (by decide)
  unfold fifths
  rw [show Fin.ofNat 10 k = ⟨r,hr⟩ from Fin.ext hk]
  interval_cases r <;> norm_num [value,h₀,h₁,h₃,h₄,mul_assoc,
    show 5*π/5 = π by ring,show 6*π/5 = π/5+π by ring,show 7*π/5 = 2*π/5+π by ring,
    show 8*π/5 = 3*π/5+π by ring,show 9*π/5 = 4*π/5+π by ring,Real.sin_add_pi]

theorem halves_value (k : ℕ) : (halves k:ℝ) = Real.sin (k*π/2) := by
  rw [show Real.sin (k*π/2) = Real.sin ((k%4:ℕ)*π/2) from sin_reduce k 2 (by decide)]
  generalize hk : k%4 = r
  have hr : r < 4 := hk ▸ Nat.mod_lt k (by decide)
  unfold halves
  rw [show Fin.ofNat 4 k = ⟨r,hr⟩ from Fin.ext hk]
  interval_cases r <;> norm_num [show 2*π/2 = π by ring,show 3*π/2 = π/2+π by ring,Real.sin_add_pi]

theorem sixths_value (k : ℕ) :
    (sixths k:ℝ) = (1-Real.cos (k*π))*Real.sin (k*π/6) := by
  have he : (-1:ℝ)^k = (-1:ℝ)^(k%12) := by
    conv => lhs;rw [← Nat.mod_add_div k 12,pow_add,pow_mul]
    norm_num
  rw [Real.cos_nat_mul_pi,he,
    show Real.sin (k*π/6) = Real.sin ((k%12:ℕ)*π/6) from sin_reduce k 6 (by decide)]
  generalize hk : k%12 = r
  have hr : r < 12 := hk ▸ Nat.mod_lt k (by decide)
  unfold sixths
  rw [show Fin.ofNat 12 k = ⟨r,hr⟩ from Fin.ext hk]
  have h₅ : Real.sin (5*π/6) = 1/2 := by
    rw [show 5*π/6 = π-π/6 by ring,Real.sin_pi_sub,Real.sin_pi_div_six]
  interval_cases r <;> norm_num [h₅,show 3*π/6 = π/2 by ring,show 7*π/6 = π/6+π by ring,
    show 9*π/6 = π/2+π by ring,show 11*π/6 = 5*π/6+π by ring,
    Real.sin_add_pi,Real.sin_pi_div_six]

end Quench.Potts.Three.Modular
end
