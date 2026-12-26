import Kpz.ThermalRegister.HitScale
import Kpz.ThermalRegister.SpinJump

/-!
# A tracial absorption criterion from two moments

The site alone fixes a uniform jump factor for every gate
intertwining the total action. The bounded sector Casimirs follow
from the register Casimir. At all sufficiently large widths the
only remaining tests are on drift and variance.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {s q B : ℝ}

/-- Uniform in the rapidity factor q. For q=1 this is precisely
the tracial supersolution needed by the two thermal sweeps. -/
theorem moment_hit_both {R' : Gate α d} (hr : Rotates R A S.V) (hr' : Rotates R' A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (hB : 1 ≤ B) (hs : 1 ≤ s) (hq : 0 < q) (hq' : q ≤ 1)
    (hlarge : factor B (jumpFactor S) * B ≤ s)
    (hsize : 1+4*(N*A.cT) ≤ B*s^2)
    (hm : ∀ i, i ≠ 0 → MomentBound (chain (A:=A) Sec R) e s q B i)
    (hm' : ∀ i, i ≠ 0 → MomentBound (chain (A:=A) Sec R') e s q B i) :
    AbsorbsBoth (A:=A) Sec R R' (time B (jumpFactor S)*s^2*Real.log (2*s) / q) := by
  have hL : 1 ≤ jumpFactor S := le_trans (by norm_num) (jumpFactor_lower S)
  have hf := (factor_bounds hB hL).2.2
  have hmax i : 1 + e i ≤ B*s^2 :=
    le_trans (add_le_add le_rfl (eigen_upper hc i)) hsize
  obtain ⟨hM,hu⟩ := time_bounds hB hL hs hq hq'
  apply absorbs_both (D:=q/(factor B (jumpFactor S)*s^2)) (by positivity) hM hL (eigen_zero hc)
    (eigen_nonneg hc) (fun i => hu _ (eigen_nonneg hc i) (hmax i)) (jump hr hc) (jump hr' hc)
  · exact fun i hi => (hm i hi).decrease hB hL hs hlarge hq (eigen_nonneg hc i) (hmax i)
  exact fun i hi => (hm' i hi).decrease hB hL hs hlarge hq (eigen_nonneg hc i) (hmax i)

theorem moment_hit (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (hB : 1 ≤ B) (hs : 1 ≤ s) (hq : 0 < q) (hq' : q ≤ 1)
    (hlarge : factor B (jumpFactor S) * B ≤ s)
    (hsize : 1+4*(N*A.cT) ≤ B*s^2)
    (hm : ∀ i, i ≠ 0 → MomentBound (chain (A:=A) Sec R) e s q B i) :
    Absorbs (A:=A) Sec R (time B (jumpFactor S)*s^2*Real.log (2*s) / q) :=
  (moment_hit_both hr hr hc hB hs hq hq' hlarge hsize hm hm).left

def rapidity (s u : ℝ) := ((1+(u/s)^2)^2)⁻¹

lemma rapidity_bounds (s u : ℝ) : 0 < rapidity s u ∧ rapidity s u ≤ 1 := by
  unfold rapidity
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))⟩

theorem rapidity_hit (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (hB : 1 ≤ B) (hs : 1 ≤ s) (u : ℝ)
    (hlarge : factor B (jumpFactor S) * B ≤ s)
    (hsize : 1+4*(N*A.cT) ≤ B*s^2)
    (hm : ∀ i, i ≠ 0 → MomentBound (chain (A:=A) Sec R) e s (rapidity s u) B i) :
    Absorbs (A:=A) Sec R (time B (jumpFactor S)*s^2*(1+(u/s)^2)^2*Real.log (2*s)) := by
  have h := moment_hit hr hc hB hs (rapidity_bounds s u).1 (rapidity_bounds s u).2
    hlarge hsize hm
  rwa [rapidity,div_inv_eq_mul,mul_right_comm _ (Real.log _)] at h

end Casimir

end Kpz.ThermalRegister
