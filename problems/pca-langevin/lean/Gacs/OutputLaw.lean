import Gacs.KrausFlow

/-!
# Nonnegative readout from a rank-one input
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace Gacs.Readout

variable {X A J : Type*} [Fintype X] [DecidableEq X]

/-- A density for a classical finite probability law, represented with the same
complex coefficients as the full matrix. -/
structure Law (v : Vec X) : Prop where
  real : ∀ x, (v x).im = 0
  nonneg : ∀ x, 0 ≤ (v x).re
  total : ∑ x, v x = 1

omit [DecidableEq X] in
theorem Law.entry {v : Vec X} (h : Law v) (x : X) : v x = ↑(v x).re :=
  Complex.ext rfl ((h.real x).trans (Complex.ofReal_im _).symm)

omit [DecidableEq X] in
theorem Law.norm_eq {v : Vec X} (h : Law v) (x : X) : ‖v x‖ = (v x).re := by
  conv => lhs; rw [h.entry x]
  exact Complex.norm_of_nonneg (h.nonneg x)

omit [DecidableEq X] in
theorem Law.sum_norm {v : Vec X} (h : Law v) : ∑ x, ‖v x‖ = 1 := by
  simp_rw [h.norm_eq]
  rw [← Complex.re_sum,h.total,Complex.one_re]

omit [DecidableEq X] [Fintype X] in
theorem pointwise_of_test (q : A → Vec X) (v : Vec X) (x : X)
    (hc : ∀ f : Vec X →ₗ[ℝ] ℝ, Test q f → 0 ≤ f v)
    (hq : ∀ a, (q a x).im = 0 ∧ 0 ≤ (q a x).re) :
    (v x).im = 0 ∧ 0 ≤ (v x).re := by
  let R : Vec X →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.proj x)
  let I : Vec X →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.proj x)
  have hi (a : A) : I (q a) = 0 := (hq a).1
  refine ⟨le_antisymm ?_ (hc I (fun a => (hi a).ge)),hc R fun a => (hq a).2⟩
  have he := hc (-I) (fun a => by simp [hi])
  exact neg_nonneg.mp he

theorem master_nonneg [Fintype J] (L : Op X) (B : J → Op X) (c : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    let v := evolution (master L B - c • LinearMap.id) (atom (x,x)) t (y,y)
    v.im = 0 ∧ 0 ≤ v.re := by
  have he : atom (x,x) = projector (atom x) := (outer_atom x x).symm
  rw [he]
  apply pointwise_of_test projector _ _ (fun f hf => positive_master L B ht f hf (atom x))
  intro a
  simp [projector, outer, Complex.mul_conj, Complex.normSq_nonneg]

theorem op_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {L R : Vec X →ₗ[ℂ] V} (h : ∀ i, L (atom i) = R (atom i)) : L = R := by
  apply LinearMap.ext
  intro u
  rw [← atom_decomp u,map_sum,map_sum]
  simp only [map_smul,h]

theorem constant_mean (L : Op X) (f : Vec X →ₗ[ℂ] ℂ)
    (h : ∀ i, f (L (atom i)) = 0) (v : Vec X) (t : ℝ) :
    f (evolution L v t) = f v := by
  have hf : f.comp L = 0 := op_ext h
  let R := (f.restrictScalars ℝ).toContinuousLinearMap
  let z := fun t => R (evolution L v t)
  have hz (t : ℝ) : HasDerivAt z 0 t := by
    have ha := (hasDerivAt_const t R).clm_apply (evolves L v t)
    rw [zero_apply, zero_add] at ha
    have hb : R (L (evolution L v t)) = 0 :=
      DFunLike.congr_fun hf (evolution L v t)
    rw [hb] at ha
    exact ha
  have eq := is_const_of_deriv_eq_zero (f := z) (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) t 0
  unfold z at eq
  rw [evolution_zero] at eq
  exact eq

end Gacs.Readout
