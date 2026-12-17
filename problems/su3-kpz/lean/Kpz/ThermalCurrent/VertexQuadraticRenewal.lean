import Kpz.ThermalCurrent.VertexQuadraticIncoming

/-!
# Renewal on the entire weighted adjoint space

The stationary physical block law and the singleton estimate now give
a norm bound for the inverse at every point of the closed disk.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable {p : ℕ} [NeZero p] {η : Bond p} {β u : ℝ}

variable [Nonempty α] {P} {L : Law} {z : ℂ}
    {W : P.Register p u} (H : W.Equilibrium η β L ρ)

def cost (V : Rep G (Fin d)) (L : Law) := 768 / (L.w 0 * V.cT * G.Cadj)

lemma cost_pos (hv : 0 < V.cT) (L : Law) : 0 < cost V L := by
  unfold cost
  exact div_pos (by norm_num) (mul_pos (mul_pos (L.wpos _) hv) G.Cadj_pos)

namespace Register.Equilibrium

theorem summable (x : P.Space ρ) :
    Summable (fun n : ℕ => (L.physicalWeight n:ℂ) • H.E (n-1) x) := by
  refine Summable.of_norm_bounded
    (L.physical_mass.summable.mul_right
      (‖(weighted ρ).toContinuousLinearMap‖ * ‖((P.realize H.bounds).symm x).val‖)) ?_
  intro n
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (L.physical_nonneg n)]
  exact mul_le_mul_of_nonneg_left (H.cost _ _) (L.physical_nonneg _)

def propagator : Module.End ℂ (P.Space ρ) where
  toFun x := ∑' n, (L.physicalWeight n:ℂ) • H.E (n-1) x
  map_add' x y := by
    simp only [map_add,smul_add]
    exact (H.summable x).tsum_add (H.summable y)
  map_smul' c x := by
    simp only [map_smul,RingHom.id_apply]
    rw [← ((H.summable x).hasSum.const_smul c).tsum_eq]
    exact tsum_congr fun n => smul_comm _ _ _

def renewal (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h u) :
    Renewal (H:=(P.Space ρ)) H.propagator (u^2) (Quadratic.cost V L) where
  p := L.physicalWeight
  E n := H.E (n-1)
  A x n := H.fee x (n-1)
  nonneg := L.physical_nonneg
  prob := L.physical_mass
  average x := (H.summable x).hasSum
  stationary := H.stationarity
  schwarz x n := H.square _ x
  defect x := by
    change 2 * ‖x‖^2 ≤ (768 / (L.w 0 * V.cT * G.Cadj)) * u^2 *
      (L.w 0 * (H.fee x 0 - ‖H.E 0 x‖^2))
    have h := H.loss hN hv hr x
    have hp := L.wpos 0
    have hc := G.Cadj_pos
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h hp.le]

omit [Nonempty α] in
lemma linear (j : ℕ) : IsLinearMap ℂ (H.E j) :=
  ⟨fun x y => map_add _ x y,fun c x => map_smul _ c x⟩

variable (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h u)
include hN hv hr

theorem weighted_resolvent (hz : ‖z‖ ≤ 1) (y : P.Space ρ) :
    ∃! x : P.Space ρ,
      x - (∑' n : ℕ, (L.physicalWeight n:ℂ) • z^n • H.E (n-1) x) = y ∧
        ‖x‖ ≤ Quadratic.cost V L * u^2 * ‖y‖ := by
  let R := H.renewal hN hv hr
  have hd := cost_pos hv L
  have hw : 0 < u^2 := sq_pos_of_pos (by linarith [hr.large,width_pos s P.pos])
  have he : ∀ n, IsLinearMap ℂ (R.E n) := fun _ => H.linear _
  exact (R.phase hw hd hz he).resolvent hw hd y

theorem weighted_series (hz : ‖z‖ ≤ 1) (x : P.Space ρ) :
    Summable (fun n : ℕ => (L.physicalWeight n:ℂ) • z^n • H.E (n-1) x) := by
  have hw : 0 < u^2 := sq_pos_of_pos (by linarith [hr.large,width_pos s P.pos])
  exact (H.renewal hN hv hr).phase_series hw (cost_pos hv L) hz x

end Register.Equilibrium
end Quadratic
end Kpz.ThermalCurrent
