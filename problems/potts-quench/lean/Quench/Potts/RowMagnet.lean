module

public import Quench.Potts.RowEvolution
public import Quench.Potts.RowBasis
public import Quench.FK.Gap

/-!
# The uniform spin as a probe on a common row eigenbasis

We take the bilinear pairing with a complex colour function. If its
value gains a factor ζ under the colour permutation then the probe
detects charge ζ. A spatially uniform sum selects zero momentum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  [Nonempty C] {s : Equiv.Perm J}

namespace Vacuum

variable (Ω : Vacuum s C)

omit [Nonempty C] in
theorem relabel_action (e : Equiv.Perm C) (a : J → C) :
    (relabel J e *ᵥ Ω.x) (e ∘ a) = Ω.x a := by
  have he (b : J → C) : e ∘ b = e ∘ a ↔ b = a := by
    simp [funext_iff]
  simp [Matrix.mulVec, dotProduct, relabel, he, ite_mul]

theorem colour_invariant (e : Equiv.Perm C) (a : J → C) : Ω.x (e ∘ a) = Ω.x a := by
  have hm := Ω.commuting (relabel_commute s e 1).symm
  have hp : 0 < ∑ b, Ω.x b := sum_pos (fun _ _ => Ω.pos _) univ_nonempty
  have hs : (∑ b, (relabel J e *ᵥ Ω.x) b) = ∑ b, Ω.x b := by
    rw [← Equiv.sum_comp ((Equiv.refl J).arrowCongr e)]
    exact sum_congr rfl fun b _ => Ω.relabel_action e b
  rw [hm] at hs
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hs
  have h1 := (mul_right_cancel₀ hp.ne' (hs.trans (one_mul _).symm))
  rw [h1, one_smul] at hm
  exact (congrFun hm (e ∘ a)).symm.trans (Ω.relabel_action e a)

theorem translation_invariant (a : J → C) : Ω.x (a ∘ s) = Ω.x a := by
  simpa [Matrix.mulVec, dotProduct, shift, ite_mul] using congrFun Ω.shift_invariant a

def uniformSpin (f : C → ℂ) (a : J → C) := (∑ i, f (a i)) * (Ω.x a : ℂ)

theorem uniformSpin_re (f : C → ℂ) (a : J → C) :
    (Ω.uniformSpin f a).re =
      (FK.Network.Ground.ofVacuum Ω).magnet (fun c => (f c).re) a := by
  simp [uniformSpin, FK.Network.Ground.magnet, FK.Network.Ground.ofVacuum, FK.magnetization,
    Matrix.mulVec_diagonal, Complex.re_sum]

theorem uniformSpin_relabel (e : Equiv.Perm C) (f : C → ℂ) {ζ : ℂ}
    (hf : ∀ c, f (e c) = ζ * f c) :
    Ω.uniformSpin f ᵥ* (relabel J e).map Complex.ofReal = ζ • Ω.uniformSpin f := by
  funext a
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, relabel, Matrix.of_apply,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
  unfold uniformSpin
  simp only [Function.comp_apply, hf, Ω.colour_invariant, ← mul_sum, mul_assoc]

theorem uniformSpin_shift (f : C → ℂ) :
    Ω.uniformSpin f ᵥ* (shift s.symm).map Complex.ofReal = Ω.uniformSpin f := by
  funext a
  have he (b : J → C) : b ∘ s.symm = a ↔ a ∘ s = b := by
    constructor
    · rintro rfl
      funext i
      simp
    rintro h
    subst b
    funext i
    simp
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, shift, he,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, ite_true]
  unfold uniformSpin
  simp only [Function.comp_apply, Ω.translation_invariant, Equiv.sum_comp s (fun i => f (a i))]

end Vacuum

namespace RowLine

variable (L : RowLine C s) (Ω : Vacuum s C) {f : C → ℂ}

theorem spin_momentum (h : Ω.uniformSpin f ⬝ᵥ L.v ≠ 0) : L.momentum = 0 := by
  have he := Matrix.dotProduct_mulVec (Ω.uniformSpin f) ((shift s.symm).map Complex.ofReal) L.v
  rw [Ω.uniformSpin_shift, L.physical_shift_eigen, dotProduct_smul, smul_eq_mul] at he
  rw [momentum, mul_right_cancel₀ h (he.trans (one_mul _).symm), Complex.arg_one]

theorem spin_charge (e : Equiv.Perm C) {ζ : ℂ} (hf : ∀ c, f (e c) = ζ * f c)
    (h : Ω.uniformSpin f ⬝ᵥ L.v ≠ 0)
    (he : (relabel J e).map Complex.ofReal *ᵥ L.v =
      L.value ((relabel J e).map Complex.ofReal) • L.v) :
    L.value ((relabel J e).map Complex.ofReal) = ζ := by
  have ha := Matrix.dotProduct_mulVec (Ω.uniformSpin f) ((relabel J e).map Complex.ofReal) L.v
  rw [Ω.uniformSpin_relabel e f hf, he, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul] at ha
  exact mul_right_cancel₀ h ha

end RowLine

end Quench.Potts
