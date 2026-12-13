module

public import Squeezing.QuarticThermalAdjustedEnergy
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Stability of the Gibbs weights

For a curvature reduction $u$ the new energy is the affine interpolation
between the reference potential and the shifted quartic potential.
Convexity of the exponential and its tangent line bound the change of
Boltzmann weight by a constant times $u$, uniformly in the charge.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

theorem interpolate_exp {x y u : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) (h : -16 ≤ y-x)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |Real.exp ((1-u)*x+u*y)-Real.exp x| ≤ 16*u := by
  have hx' := Real.exp_le_one_iff.mpr hx
  have hy' := Real.exp_le_one_iff.mpr hy
  have hu' := hu.1
  rw [abs_le]
  constructor
  · have h₁ : Real.exp x * (u*(y-x)+1) ≤ Real.exp ((1-u)*x+u*y) := by
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos x).le).trans
      rw [←Real.exp_add]
      exact le_of_eq (by congr 1; ring)
    have h₂ : -16 ≤ Real.exp x*(y-x) := by
      linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos x).le,hx']
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hu']
  · have hc := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr hu.2)
      hu' (sub_add_cancel _ _)
    simp only [smul_eq_mul] at hc
    linarith only [hc,mul_le_mul_of_nonneg_left hy' hu',hu',
      mul_nonneg hu' (Real.exp_pos x).le]

variable {N : ℕ} {K U : Op N}

theorem potential_weight {β u : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 64)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (e m : ℝ) :
    |Real.exp (-β*(e+potential N (1-u) m+u/4)) -
      Real.exp (-β*(e+potential N 1 m))| ≤ 16*Real.exp (-β*e)*u := by
  let x := -β*potential N 1 m
  let y := -β*(potential N 0 m + 1/4)
  have hx : x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.1)
    (by unfold potential; positivity)
  have hy : y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.1)
    (by unfold potential; positivity)
  have hd : -16 ≤ y-x := by
    have hp : 0 ≤ β*(m^2/N) := mul_nonneg hβ.1 (by positivity)
    unfold x y potential
    simp only [one_mul,zero_mul,zero_div]
    linarith only [hβ.2,hp]
  have he : -β*(e+potential N (1-u) m+u/4) = -β*e + ((1-u)*x + u*y) := by
    unfold x y potential
    ring
  rw [he,mul_add (-β) e,Real.exp_add (-β*e),Real.exp_add (-β*e),←mul_sub,abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (interpolate_exp hx hy hd hu)
    (Real.exp_pos _).le).trans_eq (by ring)

namespace Levels

variable (s : Levels K U)

def tilted (β : ℝ) (i : Fin (2^N)) := Real.exp (-β*s.adjustedEnergy i)

theorem weight_change (h : Modulation K U) {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 64)
    (i : Fin (2^N)) :
    |s.tilted β i - s.quadratic β i| ≤ 16*s.isotropic β i*s.b i :=
  potential_weight hβ (h.range s i) _ _

theorem quadratic_le {β : ℝ} (hβ : 0 ≤ β) (i : Fin (2^N)) :
    s.quadratic β i ≤ s.isotropic β i := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (by unfold potential; positivity))
    (neg_nonpos.mpr hβ)

theorem energy_change (h : Modulation K U) (hN : 0 < N) (i : Fin (2^N)) :
    |s.adjustedEnergy i - (s.E i + potential N 1 (s.m i))| ≤ (N:ℝ)*s.b i := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : s.adjustedEnergy i - (s.E i + potential N 1 (s.m i)) =
      (1/4 - s.m i^2/N)*s.b i := by
    unfold adjustedEnergy potential
    ring
  have hx : s.m i^2/N ≤ (N:ℝ)/4 := by
    rw [div_le_iff₀ hn]
    have hz := pow_le_pow_left₀ (abs_nonneg _) (s.charge_cap i) 2
    rw [sq_abs] at hz
    linarith only [hz]
  rw [he,abs_mul,abs_of_nonneg (h.range s i).1]
  apply mul_le_mul_of_nonneg_right _ (h.range s i).1
  exact abs_le.mpr ⟨by linarith,by linarith [div_nonneg (sq_nonneg (s.m i)) hn.le]⟩

end Levels
end Squeezing.QuarticThermal
