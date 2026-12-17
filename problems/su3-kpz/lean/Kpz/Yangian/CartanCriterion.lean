import Kpz.Yangian.TorusScale
import Kpz.Yangian.Obstruction

/-!
# A Cartan criterion independent of the choice of scale

The criterion involves just the one-site representation. It can
therefore be obtained from either a two-site equation or a bulk
ordered-pair test, before constructing a rational bond.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J]

def CommutingRoots (V : Rep G (Fin d)) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (R : RootBasis V I J), R.Commuting

lemma commuting_of_test {h : Two d} {σ : ℝ} {y : Fin N → ℝ}
    (ht : Test V h σ (V.act y)) (hi : Invariant V h) (hh : hᴴ = h)
    (hV : V.cT ≠ 0) (hy : y ≠ 0) (hσ : σ ≠ 0) : CommutingRoots V :=
  fun R => R.commuting_root_operators hi hh hV hy hσ ht

namespace Rescale

variable {t : ℝ} (ht : t ≠ 0)

lemma root_operator (R : RootBasis V I J) (u : I → ℝ) :
    (basis R ht).K ((basis R ht).values u) = (t:ℂ)^3 • R.K (R.values u) := by
  simp only [RootBrackets.K,RootBrackets.weighted,RootBrackets.block,value,RootBrackets.F,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t * R.values u i : ℝ) : ℂ) • (((t:ℂ) • R.E i)ᴴ * ((t:ℂ) • R.E i)) = _
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,
    Complex.ofReal_mul]
  module

def undo (R : RootBasis (representation V ht) I J) : RootBasis V I J :=
  let T := basis R (inv_ne_zero ht)
  { T with
    cartan := fun a => by
      have h := T.cartan a
      rwa [image,image] at h
    root := fun i => by
      have h := T.root i
      rwa [image,image] at h
    dual_basis := by
      have h := T.dual_basis
      rw [coupled,coupled,smul_smul,Complex.ofReal_inv,← mul_pow,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht),one_pow,one_smul] at h
      exact h }

end Rescale

theorem CommutingRoots.rescale (h : CommutingRoots V) {t : ℝ} (ht : t ≠ 0) :
    CommutingRoots (Rescale.representation V ht) := by
  intro I J _ _ R u v
  have he := h (Rescale.undo ht R) u v
  let T := Rescale.basis R (inv_ne_zero ht)
  change T.K (T.values u) * T.K (T.values v) = T.K (T.values v) * T.K (T.values u) at he
  dsimp only [T] at he
  rw [Rescale.root_operator,Rescale.root_operator,smul_mul_assoc,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm] at he
  have hn : (((t⁻¹:ℝ):ℂ)^3) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero ht))
  exact smul_right_injective _ hn (smul_right_injective _ hn he)

end Kpz.Yangian.RootConstruction
