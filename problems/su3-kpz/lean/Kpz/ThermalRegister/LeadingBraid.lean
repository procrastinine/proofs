import Kpz.ThermalRegister.PoleOrder

/-!
# Triangularity and reversal of a local vertex

The crossing identity gives a polynomial family of matrix equations
on each pair of register sectors. Comparison at the distinguished
rapidity gives a zero block or the exact ratio of two adjoint blocks.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Filter Topology

variable {A B} {J : Type} [Fintype J]
  {S : PairSpectrum A (contra A) J} {d : ℕ}

variable {R : ℝ → PairM α β} (r : LiftGate R)

/-- Use the physical normalization at t=0 throughout the path. -/
def crossPath (G : LieAlg N) (u t : ℝ) :=
  (r.denom.eval (u:ℂ))⁻¹ • pt (r.num (u + Complex.I * G.Cadj/4 * t))

theorem crossPath_zero (G : LieAlg N) (u : ℝ) : crossPath r G u 0 = pt (R u) := by
  rw [crossPath, Complex.ofReal_zero, mul_zero, add_zero, r.clears, map_smul,
    inv_smul_smul₀ (r.safe _)]

theorem crossPath_continuous (G : LieAlg N) (u : ℝ) :
    Continuous (crossPath r G u) := by
  have h := polyContinuous (r.poly.map pt)
  have ht : Continuous (fun t : ℝ => (u:ℂ) + Complex.I * G.Cadj/4 * t) := by fun_prop
  exact (continuous_const (y := (r.denom.eval (u:ℂ))⁻¹)).smul (h.comp ht)

namespace Leading

variable (L : Leading S d) [Nonempty α] [Nonempty β]
  (hr : ∀ u, GateAt A B u (R u))

include hr r

theorem cross_identity (u t : ℝ) (a b : β) (i j : J) :
    let Y := crossPath r G u t
    let z := L.z (Complex.I * G.Cadj/4 * t + Complex.I * G.Cadj/4)
    z j • (S.P j * physical a b (emb13 (R (-u)) * emb23 Y) * S.P i) =
      z i • (S.P j * physical a b (emb23 Y * emb13 (R (-u))) * S.P i) := by
  have h := crossing_at r hr L.poly_op (fun x => S.gate_iff.mpr (L.ratio x))
    (Complex.I * G.Cadj/4 * t) u
  have ht := braid_smul h 1 1 (r.denom.eval (u:ℂ))⁻¹
  rw [one_smul, one_smul] at ht
  have he := braid_entry ht a b
  have hh := congrArg (fun X : PairM α α => S.P j * X * S.P i) he
  rw [← mul_assoc (S.P j), S.op_left, smul_mul_assoc, smul_mul_assoc,
    ← mul_assoc (S.P j) _ (S.op _), mul_assoc _ (S.op _) (S.P i), S.op_right,
    mul_smul_comm] at hh
  exact hh

theorem crossing_blocks (u : ℝ) (a b : β) (i j : J) :
    let F := physical a b (emb13 (R (-u)) * emb23 (pt (R u)))
    let T := physical a b (emb23 (pt (R u)) * emb13 (R (-u)))
    (L.grade i < L.grade j → S.P j * F * S.P i = 0) ∧
    (L.grade i = L.grade j → (L.D j:ℂ) • (S.P j * F * S.P i) =
      (L.D i:ℂ) • (S.P j * T * S.P i)) := by
  let Y (t : ℝ) := crossPath r G u t
  have ht : Continuous (fun t => emb23 (ι:=α) (Y t)) :=
    (emb23Hom α α β).toLinearMap.continuous_of_finiteDimensional.comp (crossPath_continuous r G u)
  have hp := (physical (α:=α) a b).continuous_of_finiteDimensional
  have hf : Continuous (fun t => S.P j *
      physical a b (emb13 (R (-u)) * emb23 (Y t)) * S.P i) :=
    (continuous_const.mul (hp.comp (continuous_const.mul ht))).mul continuous_const
  have hg : Continuous (fun t => S.P j *
      physical a b (emb23 (Y t) * emb13 (R (-u))) * S.P i) :=
    (continuous_const.mul (hp.comp (ht.mul continuous_const))).mul continuous_const
  have he := L.compare (i:=i) (j:=j)
    (f:=fun t => S.P j * physical a b (emb13 (R (-u)) * emb23 (Y t)) * S.P i)
    (g:=fun t => S.P j * physical a b (emb23 (Y t) * emb13 (R (-u))) * S.P i)
    hf hg (fun t => L.cross_identity r hr u t a b i j)
  simpa only [Y, crossPath_zero] using he

end Leading

end Kpz.ThermalRegister
