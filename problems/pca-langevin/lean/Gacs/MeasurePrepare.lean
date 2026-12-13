import Gacs.SiteCircuit

/-!
# A stochastic representation and arbitrary reference systems

We work over the reals, as for the real vector spaces of Hermitian
matrices. Reconstruction uses two systems of coordinates. The input
effects are measurements and the output vectors are prepared states.
Their duals need not be positive. A joint initial state is allowed if
measuring the input gives a positive conditional vector on the reference.
-/

open Finset TensorProduct

noncomputable section

namespace Gacs.LocalWeights

structure Frame (I U : Type*) [Fintype I] [AddCommGroup U] [Module ℝ U] where
  read : I → U →ₗ[ℝ] ℝ
  write : I → U
  mass : U →ₗ[ℝ] ℝ
  unit : ∀ i, mass (write i) = 1
  recover : ∀ x, ∑ i, read i x • write i = x

namespace Frame

variable {I J U V R : Type*} [Fintype I] [Fintype J]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup R] [Module ℝ R] (M : Frame I U) (Q : Frame J V)
  (Φ : U →ₗ[ℝ] V)

theorem sum_coords (x : U) : ∑ i, M.read i x = M.mass x := by
  have h := congrArg M.mass (M.recover x)
  simpa [map_sum, M.unit] using h

def entry (i : I) (j : J) := Q.read j (Φ (M.write i))

theorem unit_column (tp : ∀ u, Q.mass (Φ u) = M.mass u) (i : I) :
    ∑ j, entry M Q Φ i j = 1 := by
  simp only [entry, Q.sum_coords, tp, M.unit]

theorem reconstruct (x : U) :
    Φ x = ∑ i, ∑ j, entry M Q Φ i j • (M.read i x • Q.write j) := by
  calc
    _ = Φ (∑ i, M.read i x • M.write i) := congrArg Φ (M.recover x).symm
    _ = _ := by
      rw [map_sum]
      refine sum_congr rfl ?_
      intro i _
      rw [map_smul]
      calc
        _ = M.read i x • (∑ j, entry M Q Φ i j • Q.write j) :=
          congrArg (M.read i x • ·) (Q.recover (Φ (M.write i))).symm
        _ = _ := by
          rw [Finset.smul_sum]
          exact sum_congr rfl fun j _ => smul_comm _ _ _

/-- An unnormalized conditional state on the untouched reference. -/
def conditional (i : I) : U ⊗[ℝ] R →ₗ[ℝ] R :=
  (TensorProduct.lid ℝ R).toLinearMap.comp
    (TensorProduct.map (M.read i) (LinearMap.id : R →ₗ[ℝ] R))

theorem joint (z : U ⊗[ℝ] R) :
    TensorProduct.map Φ (LinearMap.id : R →ₗ[ℝ] R) z =
      ∑ i, ∑ j, entry M Q Φ i j • (Q.write j ⊗ₜ[ℝ] M.conditional i z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, reconstruct M Q Φ x]
    simp only [sum_tmul, ← smul_tmul', conditional, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply, lid_tmul, tmul_smul]
  | add x y hx hy =>
    simp only [map_add, hx, hy, tmul_add, smul_add, sum_add_distrib]

variable {X E W Evt : Type*} [DecidableEq X] [Fintype X] [Fintype Evt]
  [AddCommGroup W] [Module ℝ W]

/-- Each internal branch is evaluated by a signed product circuit.
An impossible classical choice may have coefficient zero. -/
structure Branches (X E W Evt : Type*) [DecidableEq X] [Fintype X] [Fintype Evt]
    [AddCommGroup W] [Module ℝ W] where
  marks : I → J → Evt → Footprints ℕ X
  a : I → J → Evt → ℕ → ℝ
  n : I → J → Evt → ℕ
  circuit : ∀ i j e, ArrayCircuit (marks i j e) (a i j e) E W
  last : ∀ i j e, (circuit i j e).Read (n i j e)
  factor : I → J → Evt → ℝ
  nonneg : ∀ i j e, 0 ≤ factor i j e
  value : ∀ i j, entry M Q Φ i j =
    ∑ e, factor i j e * (last i j e).globalRead ((circuit i j e).run (n i j e))

namespace Branches

variable {M Q Φ} (b : Branches M Q Φ X E W Evt)

include b in
theorem nonnegative (i : I) (j : J) : 0 ≤ entry M Q Φ i j := by
  rw [b.value]
  exact sum_nonneg fun e _ => mul_nonneg (b.nonneg i j e) (b.last i j e).positive.le

include b in
theorem stochastic (tp : ∀ u, Q.mass (Φ u) = M.mass u) (i : I) :
    (∀ j, 0 ≤ entry M Q Φ i j) ∧ ∑ j, entry M Q Φ i j = 1 :=
  ⟨b.nonnegative i, unit_column M Q Φ tp i⟩

include b in
/-- Take `S` to be the separable cone, or the finer cone requiring
products on the individual output spins as well. Its only required
generators are the prepared states times positive reference states. -/
theorem separable (C : PointedCone ℝ R) (S : PointedCone ℝ (V ⊗[ℝ] R))
    (prepared : ∀ j r, r ∈ C → Q.write j ⊗ₜ[ℝ] r ∈ S)
    (z : U ⊗[ℝ] R) (measured : ∀ i, M.conditional i z ∈ C) :
    TensorProduct.map Φ (LinearMap.id : R →ₗ[ℝ] R) z ∈ S := by
  rw [joint M Q Φ z]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ =>
    S.smul_mem (b.nonnegative i j) (prepared j _ (measured i))

end Branches
end Frame
end Gacs.LocalWeights
