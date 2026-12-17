import Kpz.ThermalRegister.CurrentResidual
import Kpz.ThermalCurrent.BlockResponse

/-!
# Transfer from matrix estimates to the stationary Hilbert space

Rescaling by the square root of the register dimension cancels
the change from normalized to ordinary Hilbert--Schmidt norm.
All estimates below use constants independent of this dimension.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d₀ d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d₀)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀} {F : P.Register d u}
    {Q ρ : Mat α} {L : Law} {z : ℂ}

variable [Nonempty α] {S : Scale (Z η β)}
    (hQ : Q ∈ P.isotype)
    (H : F.Equilibrium η β (law η β S) ρ)
    (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h₀ u)


def enlarged {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {T : X →ₗ[ℂ] X} {w d D : ℝ} (R : Renewal T w d) (hw : 0 ≤ w) (hd : d ≤ D) :
    Renewal T w D where
  p := R.p
  E := R.E
  A := R.A
  nonneg := R.nonneg
  prob := R.prob
  average := R.average
  stationary := R.stationary
  schwarz := R.schwarz
  defect x := (R.defect x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd hw) (mul_nonneg (R.nonneg _) (sub_nonneg.mpr (R.schwarz x 1))))

variable (hz : ‖z‖ ≤ 1)

include hN hv hr hz H in
theorem phase_transition : ∃ T : P.Space ρ →ₗ[ℂ] P.Space ρ,
    Nonempty (Renewal (H := ↥(P.Space ρ)) T (u^2) (Quadratic.cost V (law η β S))) ∧
    ∀ x, H.read (T x) = F.series η β (law η β S) z (H.read x) := by
  let B := H.renewal hN hv hr
  have hlin : ∀ n, IsLinearMap ℂ (B.E n) := fun n => H.linear (n-1)
  have hu : 0 < u^2 := sq_pos_of_pos (by linarith [hr.large,width_pos s P.pos])
  have hd := Quadratic.cost_pos hv (law η β S)
  exact ⟨_,⟨B.phase hu hd hz hlin⟩,H.read_series hN hv hr hz⟩

lemma read_bound (x : P.Space ρ) :
    ‖x‖ ≤ 2 * Real.sqrt (Fintype.card α) * ‖H.read x‖ := by
  have he : P.realize H.bounds ⟨H.read x,H.read_mem x⟩ = x := by
    apply H.read_inj
    exact H.read_repr _
  simpa only [he] using (lift_bound H ⟨H.read x,H.read_mem x⟩)

lemma weighted_scaled (x : P.Space ρ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : ‖H.read x‖ ≤ b) :
    ‖((a / Real.sqrt (Fintype.card α):ℝ):ℂ) • x‖ ≤ 2*a*b := by
  have hm : 0 < Real.sqrt (Fintype.card α) := by positivity
  rw [norm_smul,Complex.norm_of_nonneg (div_nonneg ha hm.le)]
  refine (mul_le_mul_of_nonneg_left ((read_bound H x).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))) (div_nonneg ha hm.le)).trans_eq ?_
  field_simp

def tested (f : Mat α →L[ℂ] ℂ) (a : ℝ) : P.Space ρ →L[ℂ] ℂ :=
  ((a * Real.sqrt (Fintype.card α):ℝ):ℂ) • f.comp H.read.toContinuousLinearMap

lemma tested_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f : Mat α →L[ℂ] ℂ}
    (hf : ∀ X, ‖f X‖ ≤ b * normalizedHS X) : ‖tested H f a‖ ≤ 2*a*b := by
  have hm : 0 < Real.sqrt (Fintype.card α) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖((a * Real.sqrt (Fintype.card α):ℝ):ℂ) • f (H.read x)‖ ≤ _
  rw [norm_smul,Complex.norm_of_nonneg (mul_nonneg ha hm.le)]
  refine (mul_le_mul_of_nonneg_left ((hf _).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (read_hs H x) hm.le) hb))
    (mul_nonneg ha hm.le)).trans_eq ?_
  field_simp

lemma tested_apply (f : Mat α →L[ℂ] ℂ) (a b : ℝ) (x : P.Space ρ) :
    tested H f a (((b / Real.sqrt (Fintype.card α):ℝ):ℂ) • x) =
      ((a*b:ℝ):ℂ) * f (H.read x) := by
  have hm : (Real.sqrt (Fintype.card α):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [map_smul]
  change _ • (((a * Real.sqrt (Fintype.card α):ℝ):ℂ) • f (H.read x)) = _
  simp only [smul_eq_mul,Complex.ofReal_div,Complex.ofReal_mul]
  field_simp

end Kpz.ThermalRegister.Response
