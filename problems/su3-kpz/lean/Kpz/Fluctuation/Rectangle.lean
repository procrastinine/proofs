import Kpz.Fluctuation.Generators

/-!
# Forgetting the incoming spin in a rectangular row

At width s and rapidity u the squared distance after n sites is at
most twice the physical dimension times the square of the row
denominator divided by n. This gives a uniform bound on the scale
where width and rapidity grow as the square root of the length.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile Kpz.Profile.Optical Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule

variable {a s m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  (R : RectangleModule α d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

def coefficient (a s : ℕ) (u : ℝ) : ℂ :=
  (Real.sqrt (rowDenom a s u) : ℂ)⁻¹ * Complex.I

include ha₁ in
lemma coefficient_square (s : ℕ) (u : ℝ) :
    ‖coefficient a s u‖^2 = 1 / rowDenom a s u := by
  have hp : 0 < rowDenom a s u := positive_denom ha₁ u s
  rw [coefficient,norm_mul,Complex.norm_I,mul_one,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt hp.le,one_div]

def equilibrium (a s : ℕ) (u : ℝ) (i j : Fin d) : ℂ :=
  let b : ℂ := if i = j then 1 else 0
  (Real.sqrt (rowDenom a s u) : ℂ)⁻¹*u*b +
    coefficient a s u*(ntr (eu j i)*((a:ℂ)*s) - ((s:ℂ)-a)/2*b)

lemma rectangular_entry (u : ℝ) (i j : Fin d) :
    ent (R.realGate S hS ha.le ha₁ u).R i j =
      equilibrium a s u i j • 1 + coefficient a s u • generators R j i := by
  let t : ℂ := (Real.sqrt (rowDenom a s u) : ℂ)⁻¹
  let z := coefficient a s u
  let c := ntr (eu j i) * ((a:ℂ)*s)
  let b : ℂ := if i = j then 1 else 0
  have hq : generators R j i = R.X i j - c • 1 := by
    rw [generators,map_sub,map_smul,eu,R.action_unit,R.action_one ha.le,smul_smul]; rfl
  have hb : (1 : Matrix (Fin d) (Fin d) (Mat α)) i j = b • (1 : Mat α) := by
    unfold b
    rw [Matrix.one_apply]
    split <;> simp
  rw [hq,R.realGate_R,R.rof]
  change t • (spectralFactor R.centered (u : ℂ) 0 i j) = _
  rw [spectralFactor,zero_add,RectangleModule.centered,Matrix.add_apply,Matrix.smul_apply,
    Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply,hb]
  change _ = (t*u*b + z*(c - ((s:ℂ)-a)/2*b)) • (1 : Mat α) + z • _
  rw [show z = t*Complex.I from rfl]
  module

theorem rectangular_row (u : ℝ) :
    Carries (R.realGate S hS ha.le ha₁ u) (generators R) (coefficient a s u) where
  charges i j := by
    rw [coefficient_square ha₁,← Complex.ofReal_one,← Complex.ofReal_sub]
    exact charge_unit R hS ha₁ ha u i j
  entries i j := ⟨_,rectangular_entry R hS ha₁ ha u i j⟩

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
  (f g : Mat α →ₐ[ℂ] Mat β) (hf : ∀ A, (f A)ᴴ = f Aᴴ) (hg : ∀ A, (g A)ᴴ = g Aᴴ)

theorem rectangular_forget (u : ℝ) (n : ℕ) :
    (n:ℝ)*discrepancy f g hf hg (R.realGate S hS ha.le ha₁ u) (generators R) n ≤
      2*d*rowDenom a s u^2 := by
  have hp : 0 < rowDenom a s u := positive_denom ha₁ u s
  have h := (rectangular_row R hS ha₁ ha u).forget f g hf hg n
  rw [show 4 = 2*2 from rfl,pow_mul,coefficient_square ha₁,div_pow,one_pow,
    ← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  exact h

end Kpz.Fluctuation
