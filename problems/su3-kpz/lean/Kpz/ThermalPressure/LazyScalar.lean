import Kpz.ThermalPressure.LazyGap
import Kpz.ThermalCurrent.VertexQuadraticCell
import Kpz.ThermalVertex.Return

/-!
# The tracial estimate on a spin of multiplicity one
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

omit [Fintype α] [DecidableEq α] [Nonempty α] in
lemma eigenspace_span {X : Fin N → Mat α} {Y : Mat α} {F : Module.End ℂ (Mat α)} {c : ℂ}
    (h : ∀ i, F (X i) = c • X i) (hy : Y ∈ Submodule.span ℂ (Set.range X)) :
    F Y = c • Y := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => rw [map_zero,smul_zero]
  | add y z _ _ ey ez => rw [map_add,ey,ez,smul_add]
  | smul a y _ ey => rw [map_smul,ey,smul_comm]

omit [Nonempty α] [NeZero d] in
lemma singleton_formula (R : Gate α d) (X : Mat α) :
    Quadratic.singleton R X = trR (R.Rᴴ * auxHom α (Fin d) X * R.R) := by
  rw [Quadratic.singleton,channel,LinearMap.comp_apply,contract_eq,map_one,one_mul,vcj_apply]
  rfl

open Kpz.ThermalCurrent.Quadratic.Mixing Block.Segment

theorem singleton_power (R : Gate α d) (m : ℕ) [NeZero m] (X : Mat α) :
    Quadratic.singleton (cellGate R m) X = (Quadratic.singleton R ^ m) X := by
  rw [Quadratic.singleton_cell]
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    clear ‹NeZero (k+1)›
    induction k with
    | zero => rw [mixed_one,pow_one]
    | succ k ih =>
      rw [Nat.add_comm (k+1) 1, ← join_mixed,transfer_join,mixed_one,ih,pow_add _ 1 (k+1),pow_one]
      rfl

omit [Nonempty α] in
lemma energy_singleton {X : Mat α} (h : Quadratic.singleton R X = (z:ℂ) • X) :
    normalizedHS (defect R X)^2 = 2 * normalizedHS X^2 * (1-z) := by
  have hs : R.Rᴴᴴ * R.Rᴴ = 1 := by rw [conjTranspose_conjTranspose,R.unit_right]
  have ha : defect R X = R.Rᴴ * adM (auxHom α (Fin d) X) R.R := by
    rw [defect,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc R.Rᴴ R.R,R.unit_left,one_mul,
      Matrix.mul_assoc]
  have hb : ms (auxHom α (Fin d) X) = ms X := by
    rw [ms,auxHom_apply,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      one_mul,ntr_kronecker,ntr_one,mul_one]
    rfl
  rw [singleton_formula] at h
  rw [normalizedHS_sq,normalizedHS_sq]
  change ms (defect R X) = 2 * ms X * (1-z)
  rw [ha,ms_left hs,ms_change R.unit_left,hb,← trace_right,
    conjTranspose_auxHom,auxHom_apply,trR_kron_mul]
  rw [h,mul_smul_comm,ntr_smul,Complex.re_ofReal_mul,ms]
  ring

end HalfLine

end Kpz.ThermalPressure

