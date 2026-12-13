module

public import Squeezing.ProductEnergyCut
public import Squeezing.GraphEnergyMeanReduction
public import Squeezing.GraphEnergyCoercive

@[expose] public section

/-!
# Centered binary product laws and their exponential moments

A coordinate may have either bias and may vanish identically.
This is useful when a random subset selects only some of the spins.
-/

noncomputable section
namespace Squeezing.SharpPressure

open GraphEnergy GraphEnergy.MeanField Exchange Finset ProductEnergy

variable {N : ℕ} {p : Fin N → ℝ} {x : Fin N → Bool → ℝ}

structure Coin (p : Fin N → ℝ) (x : Fin N → Bool → ℝ) : Prop where
  bias : ∀ i, p i ∈ Set.Icc (0:ℝ) 1
  bound : ∀ i b, |x i b| ≤ 1
  centered : ∀ i, ∑ b, coin (p i) b * x i b = 0

def value (x : Fin N → Bool → ℝ) (b : Config N) (i : Fin N) := x i (b i)

def mgf (p : Fin N → ℝ) (x : Fin N → Bool → ℝ) (T : Mat N) :=
  ∑ b, massCoin p b * Real.exp (quad T (value x b))

theorem exp_chord {x : ℝ} (hx : |x| ≤ 1) (u : ℝ) :
    Real.exp (u*x) ≤ Real.cosh u + x * Real.sinh u := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hh := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ (-u))
    (by linarith : 0 ≤ (1+x)/2) (by linarith : 0 ≤ (1-x)/2) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1+x)/2*u+(1-x)/2*(-u) = u*x by ring] at hh
  rw [Real.cosh_eq,Real.sinh_eq]
  linarith only [hh]

namespace Coin

variable (h : Coin p x)
include h

theorem mass (b : Config N) : 0 ≤ massCoin p b :=
  prod_nonneg fun i _ => coin_nonneg (h.bias i) _

theorem scalar (i : Fin N) (u : ℝ) :
    ∑ b, coin (p i) b * Real.exp (u*x i b) ≤ Real.exp (u^2/2) := by
  apply le_trans _ (Real.cosh_le_exp_half_sq u)
  have hh := sum_le_sum (s:=univ) fun b _ => mul_le_mul_of_nonneg_left
    (exp_chord (h.bound i b) u) (coin_nonneg (h.bias i) b)
  have ht : (∑ b, coin (p i) b) = 1 := by simp [coin]
  simp_rw [mul_add,←mul_assoc (coin _ _) (x _ _),sum_add_distrib,←sum_mul,
    h.centered,ht,one_mul,zero_mul,add_zero] at hh
  exact hh

theorem linear (u : Fin N → ℝ) :
    ∑ b, massCoin p b * Real.exp (∑ i, u i * value x b i) ≤
      Real.exp (∑ i, u i^2/2) := by
  have he := prod_le_prod₀ (s:=univ) (fun i _ => sum_nonneg (s:=univ) fun b _ =>
    mul_nonneg (coin_nonneg (h.bias i) b) (Real.exp_pos (u i*x i b)).le)
    (fun i _ => h.scalar i (u i))
  rw [Fintype.prod_sum (fun i b => coin (p i) b * Real.exp (u i*x i b))] at he
  simpa only [prod_mul_distrib,←Real.exp_sum,massCoin,value] using he

theorem square (b : Config N) : (∑ i, (value x b i)^2) ≤ (N:ℝ) := by
  have hh (i : Fin N) : (value x b i)^2 ≤ 1 := by
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h.bound i _)
  simpa using sum_le_sum (s:=univ) fun i _ => hh i

end Coin

variable {T : Mat N}

theorem quad_scale (T : Mat N) (r : ℝ) (v : Fin N → ℝ) : quad (r • T) v = r*quad T v := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem quad_dot (T : Mat N) (v : Fin N → ℝ) : quad T v = v ⬝ᵥ (T.mulVec v) := by
  simp only [quad,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quad_square (hs : T.IsSymm) (v : Fin N → ℝ) :
    quad (T^2) v = ∑ i, (T.mulVec v i)^2 := by
  have he := Matrix.vecMul_transpose T v
  rw [hs] at he
  rw [quad_dot,sq,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,he]
  simp only [dotProduct,sq]

end Squeezing.SharpPressure
