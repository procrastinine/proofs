import Kpz.ThermalPressure.OriginGate
import Kpz.ThermalPressure.KernelRectangle
import Kpz.Profile.ScatterModuleUnique
import Kpz.YangianRange.RowInterior

/-!
# Registers of the shape of the site

The gate of a pair of rectangular spins acts on each highest vector by a phase which depends only
on its weight. A unitary equivalence of two registers therefore takes the gate of one of them to
the gate of the other. All registers of one rectangular shape are equivalent, so the row of a
register of the shape of the site has the same finite sweeps as the gate of two sites. At zero
rapidity this gate exchanges the register and the site.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.LaxFamily Kpz.Profile.Scatter
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.ThermalPressure.Origin
open Kpz.ThermalPressure.Kernel Kpz.ThermalDefect Kpz.Profile.Cut Kpz.Profile Kpz.Yangian
open Kpz.ThermalDefect.Slots.Rectangular Kpz.ThermalDefect.Slots Kpz.ThermalState.Fusion
open Sectors

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)

section Gates

variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
  [Nonempty κ] [Fintype σ] [DecidableEq σ] [Nonempty σ] {a s b m : ℕ}
  (R : RectangleModule ι d a s) (R' : RectangleModule κ d a s) (D : RectangleModule σ d b m)
  (ha : a ≤ d) (hb : b ≤ d)

/-- The gate of two rectangles acts on a highest vector by the phase of its weight. -/
lemma gate_highest (z : ℂ) {x : ι × σ → ℂ} {μ : Fin d → ℂ} (hx : x ≠ 0)
    (h : Extremal (diagonalAction R.X D.X) x μ) :
    spectralGate (spectrum R D hS ha hb) (chart R D hS ha hb) z *ᵥ x =
      rawComplex (chart R D hS ha hb) z ⟨μ,x,hx,h⟩ • x := by
  let j : Index R D := ⟨μ,x,hx,h⟩
  change (∑ k : Index R D, rawComplex (chart R D hS ha hb) z k •
    P (diagonalAction R.X D.X) k.val) *ᵥ x = _
  rw [sum_mulVec,sum_eq_single j]
  · rw [smul_mulVec]
    exact congrArg _ (fixes h)
  · intro k _ hk
    rw [smul_mulVec,kills (diagonalAction_star R.herm D.herm) h (fun e => hk (Subtype.ext e.symm)),
      smul_zero]
  · simp

lemma gate_commute (z : ℂ) (i j : Fin d) :
    Commute (spectralGate (spectrum R D hS ha hb) (chart R D hS ha hb) z)
      (diagonalAction R.X D.X i j) := by
  change Commute (∑ k : Index R D, rawComplex (chart R D hS ha hb) z k •
    P (diagonalAction R.X D.X) k.val) _
  exact Commute.sum_left _ _ _ fun k _ => (comm (diagonalAction_bracket R.bracket D.bracket)
    (diagonalAction_star R.herm D.herm) _ i j).smul_left _

variable {R R'} {Ψ : Matrix ι κ ℂ}

omit [NeZero d] [Nonempty ι] [Nonempty κ] [Nonempty σ] in
lemma action_transfer (hI : ∀ i j, R.X i j * Ψ = Ψ * R'.X i j) (i j : Fin d) :
    diagonalAction R.X D.X i j * (Ψ ⊗ₖ (1 : Matrix σ σ ℂ)) =
      (Ψ ⊗ₖ (1 : Matrix σ σ ℂ)) * diagonalAction R'.X D.X i j := by
  rw [diagonalAction_apply,diagonalAction_apply,auxHom_apply,auxHom_apply,siteHom_apply,
    siteHom_apply,Matrix.add_mul,Matrix.mul_add]
  simp only [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,hI]

omit [NeZero d] [Nonempty ι] [Nonempty κ] [Nonempty σ] in
lemma action_transfer_star (hI : ∀ i j, R.X i j * Ψ = Ψ * R'.X i j) (i j : Fin d) :
    diagonalAction R'.X D.X i j * (Ψ ⊗ₖ (1 : Matrix σ σ ℂ))ᴴ =
      (Ψ ⊗ₖ (1 : Matrix σ σ ℂ))ᴴ * diagonalAction R.X D.X i j := by
  have h := congrArg conjTranspose (action_transfer D hI j i)
  have h₁ : (diagonalAction R.X D.X j i)ᴴ = diagonalAction R.X D.X i j :=
    congrArg (fun M => M i j) (diagonalAction_star R.herm D.herm)
  have h₂ : (diagonalAction R'.X D.X j i)ᴴ = diagonalAction R'.X D.X i j :=
    congrArg (fun M => M i j) (diagonalAction_star R'.herm D.herm)
  rw [conjTranspose_mul,conjTranspose_mul,h₁,h₂] at h
  exact h.symm

/-- A unitary equivalence of two registers relates their gates. -/
theorem gate_transfer (hΨ' : Ψ * Ψᴴ = 1)
    (hI : ∀ i j, R.X i j * Ψ = Ψ * R'.X i j) (z : ℂ) :
    spectralGate (spectrum R D hS ha hb) (chart R D hS ha hb) z =
      (Ψ ⊗ₖ (1 : Matrix σ σ ℂ)) *
        spectralGate (spectrum R' D hS ha hb) (chart R' D hS ha hb) z *
          (Ψ ⊗ₖ (1 : Matrix σ σ ℂ))ᴴ := by
  have hΦ' := kron_one_unit' (β := σ) hΨ'
  set Φ := Ψ ⊗ₖ (1 : Matrix σ σ ℂ)
  set A := spectralGate (spectrum R' D hS ha hb) (chart R' D hS ha hb) z
  refine sub_eq_zero.mp (Sectors.test (diagonalAction_bracket R.bracket D.bracket)
    (diagonalAction_star R.herm D.herm) (fun i j => ?_) fun x hx μ h => ?_)
  · refine (gate_commute hS R D ha hb z i j).sub_left ?_
    change Φ * A * Φᴴ * _ = _ * (Φ * A * Φᴴ)
    rw [Matrix.mul_assoc,← action_transfer_star D hI,← Matrix.mul_assoc,Matrix.mul_assoc Φ A,
      (gate_commute hS R' D ha hb z i j).eq,← Matrix.mul_assoc Φ,← action_transfer D hI]
    simp only [Matrix.mul_assoc]
    rfl
  · have hy : Φᴴ *ᵥ x ≠ 0 := by
      intro h₀
      apply hx
      rw [← one_mulVec x,← hΦ',← mulVec_mulVec,h₀,mulVec_zero]
    have h' : Extremal (diagonalAction R'.X D.X) (Φᴴ *ᵥ x) μ := by
      constructor
      · intro i
        rw [mulVec_mulVec,action_transfer_star D hI,← mulVec_mulVec,h.diag,mulVec_smul]
      · intro i j hij
        rw [mulVec_mulVec,action_transfer_star D hI,← mulVec_mulVec,h.kill i j hij,mulVec_zero]
    rw [sub_mulVec,gate_highest hS R D ha hb z hx h,← mulVec_mulVec,← mulVec_mulVec,
      gate_highest hS R' D ha hb z hy h',mulVec_smul,mulVec_mulVec,hΦ',one_mulVec]
    exact sub_self _

end Gates

section Row

variable {p : ℕ} [NeZero p] {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d (site.1.val+1) (site.2+1))

/-- **The row of the shape of the site.** If the register and the site are rectangles of the same
shape, then a sweep of the row is a sweep of the gate of two sites. At zero rapidity this gate
exchanges the register and the site. -/
theorem row_sweep (u : ℝ) {r : ℕ} (Y : Matrix (Cfg p r) (Cfg p r) ℂ) :
    (rowGate (rectangleRow hS (i := site) D R) u).TcU Y =
      (Range.Row.physicalGate (square D hS (rank_bound site)) u).TcU Y := by
  obtain ⟨Ψ,hΨ,hΨ',hI⟩ := R.equivalent D
  have h := gate_transfer hS D (rank_bound site) (rank_bound site) hΨ' hI u
  rw [Gate.TcU_eq_TcOf,Gate.TcU_eq_TcOf]
  change TcOf (α := ι) (spectralGate (spectrum R D hS (rank_bound site) (rank_bound site))
    (chart R D hS (rank_bound site) (rank_bound site)) u) Y = _
  rw [h,TcOf_transfer hΨ hΨ']
  exact congrArg (fun X => TcOf X Y) (square_gate D hS (rank_bound site) u).symm

end Row

end Kpz.ThermalPressure.Origin
