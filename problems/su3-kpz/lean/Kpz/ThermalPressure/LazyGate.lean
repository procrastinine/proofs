import Kpz.ThermalPressure.LazyReal

/-!
# An explicit tracial adjoint gap on arbitrary cells
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {R : Gate α d} {T : Train η R}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)
open Kpz.ThermalVertex Kpz.Yangian.Cells

variable {m N : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)} {U z u : ℝ}


omit [Nonempty α] in
lemma adjoint_gap_scalar (hA : SingleSpin A) (hU : 0 ≤ U)
    (hc : ∀ b, Quadratic.singleton R (A.T b) = (z:ℂ) • A.T b)
    (hz : 1 ≤ 2 * U^2 * (1-z)) : AdjointGap R A.T U := by
  intro F he Q hQ
  obtain ⟨c,hc'⟩ := spin_image (A:=A) (F:=F) hA (fun i => LinearMap.ext (he i))
  have hQ' : Quadratic.singleton R (F Q) = (z:ℂ) • F Q := by
    rw [eigenspace_span hc' hQ,map_smul,eigenspace_span hc hQ,smul_comm]
  apply le_of_sq_le_sq _ (mul_nonneg hU (normalizedHS_nonneg _))
  rw [mul_pow,energy_singleton hQ']
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (normalizedHS (F Q)))]

lemma adjoint_gap_cell_scalar (m : ℕ) [NeZero m] (hA : SingleSpin A) (hU : 0 ≤ U)
    (hc : ∀ b, Quadratic.singleton R (A.T b) = (z:ℂ) • A.T b)
    (hz : 1 ≤ 2 * U^2 * (1-|z|)) : AdjointGap (cellGate R m) A.T U := by
  have hs : |z| ≤ 1 := by
    by_contra! h₀
    linarith only [hz,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg U) (sub_nonpos.mpr h₀.le)]
  apply adjoint_gap_scalar (z:=z^m) hA hU
  · intro b
    rw [singleton_power,Complex.ofReal_pow]
    clear ‹NeZero m›
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hc,smul_smul,pow_succ]
  have hpow : z^m ≤ |z| := by
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_of_le_one (abs_nonneg _) hs (NeZero.ne _)
  exact hz.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) (by positivity))

/-- The return factor uses the conserved total spin. In particular no
assumption on spin multiplicities at the physical site is needed. -/
theorem adjoint_gap_cell (m : ℕ) [NeZero m] (hN : 0 < N)
    (hA : SingleSpin A) (ha : 0 < A.cT) (hv : 0 < V.cT)
    (he : GateAt A V u R.R) (hU : 0 ≤ U)
    (hdef : u^2 + ‖pairX A V‖^2 ≤ U^2 * G.Cadj * V.cT)
    (hret : A.cT + V.cT ≤ 4 * U^2 * A.cT) :
    AdjointGap (cellGate R m) A.T U := by
  let b : Fin N := ⟨0,hN⟩
  have hr : Rotates R A V := he.total
  obtain ⟨z,hz⟩ := spin_channel hA ha b hr
  apply adjoint_gap_cell_scalar (z:=z) m hA hU hz
  rcases le_total 0 z with hp|hp
  · rw [abs_of_nonneg hp]
    have hb := hz b
    rw [singleton_formula,auxHom_apply] at hb
    have ht : ms (adM (siteR V b) R.R) = 2 * A.cT * (1-z) := by
      rw [← transferred hr]
      exact aux_change (z:=z) b hb
    have hh := (defect_bounds he b (le_refl ‖pairX A V‖)).2.trans
      (mul_le_mul_of_nonneg_right hdef (ms_nonneg _))
    rw [ht] at hh
    have : 0 < G.Cadj := G.Cadj_pos
    apply le_of_mul_le_mul_left _ (show 0 < G.Cadj*A.cT*V.cT by positivity)
    linarith only [hh]
  · rw [abs_of_nonpos hp]
    have ht := spin_retention hr b ha (hz b)
    have hpr : 0 ≤ 1+z :=
      nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*A.cT).trans ht) (by positivity)
    apply le_of_mul_le_mul_left _ ha
    linarith only [ht.trans (mul_le_mul_of_nonneg_right hret hpr)]

end HalfLine

end Kpz.ThermalPressure

