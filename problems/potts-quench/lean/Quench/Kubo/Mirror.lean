module

public import Quench.Kubo.Ring

/-!
# Reflection in the detector site

Reversing the cyclic order preserves the bond sum and permutes
the single-site recolourings. Real and complex matrix exponentials
respect the same permutation of the spin configurations.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

theorem reindex_trace {I K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]
    (e : Equiv.Perm I) (M : Matrix I I K) :
    trace (reindexAlgEquiv K K e M) = trace M := by
  exact Equiv.sum_comp e.symm (fun i => M i i)

theorem reindex_exp {I K : Type*} [Fintype I] [DecidableEq I] [RCLike K]
    (e : Equiv.Perm I) (M : Matrix I I K) :
    reindexAlgEquiv K K e (NormedSpace.exp M) = NormedSpace.exp (reindexAlgEquiv K K e M) := by
  let +nondep : NormedAlgebra ℚ (Matrix I I K) := NormedAlgebra.restrictScalars ℚ K _
  exact NormedSpace.map_exp (reindexAlgEquiv K K e) (reindexAlgEquiv K K e).toLinearEquiv.continuous_of_finiteDimensional _

theorem reindex_complex {I : Type*} [Fintype I] [DecidableEq I]
    (e : Equiv.Perm I) (M : Matrix I I ℝ) :
    reindexAlgEquiv ℂ ℂ e (M.map Complex.ofReal) =
      (reindexAlgEquiv ℝ ℝ e M).map Complex.ofReal := by rfl

variable [NeZero n]

def mirror (C : Type*) (n : ℕ) [NeZero n] : Equiv.Perm (Fin n → C) :=
  (Equiv.neg (Fin n)).arrowCongr (Equiv.refl C)

omit [Nonempty C] [Fintype C] in
theorem mirror_recolour (a b : X) (i : Fin n) :
    recolour i ((mirror C n).symm b) ((mirror C n).symm a) = recolour (-i) b a := by
  unfold recolour
  refine Finset.prod_equiv (Equiv.neg (Fin n)) ?_ (fun _ _ => rfl)
  intro j
  simp

omit [Nonempty C] in
theorem mirror_site (f : C → ℝ) (i : Fin n) :
    reindexAlgEquiv ℝ ℝ (mirror C n) (Twist.site i f) = Twist.site (-i) f := by
  ext x y
  change (Twist.site i f) ((mirror C n).symm x) ((mirror C n).symm y) = _
  rw [Twist.site,Twist.site,diagonal_apply,diagonal_apply]
  simp only [Equiv.apply_eq_iff_eq]
  rfl

omit [Nonempty C] in
theorem mirror_H (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) [NeZero n] :
    reindexAlgEquiv ℝ ℝ (mirror C n) (H (finRotate n)) = H (finRotate n) := by
  ext b a
  change H (finRotate n) ((mirror C n).symm b) ((mirror C n).symm a) = _
  simp only [H,sum_sub_distrib,mirror_recolour]
  congr 1
  · refine Fintype.sum_equiv ((finRotate n).trans (Equiv.neg (Fin n))) _ _ fun i => ?_
    have h : finRotate n (-finRotate n i) = -i := by
      rw [finRotate_apply,finRotate_apply]; abel
    change (2 - q C * δ (a (-i)) (a (-finRotate n i))) * _ =
      (2 - q C * δ (a (-finRotate n i)) (a (finRotate n (-finRotate n i)))) * _
    rw [δ_symm (a (-i)),h]
    simp [δ]
  exact Equiv.sum_comp (Equiv.neg (Fin n)) (fun i => recolour i b a)

omit [Nonempty C] in
theorem mirror_evolve (t : ℝ) :
    reindexAlgEquiv ℂ ℂ (mirror C n) (unitary C n t) = unitary C n t := by
  rw [unitary,reindex_exp,map_smul,reindex_complex,mirror_H]

end Quench.Potts.Kubo
end
