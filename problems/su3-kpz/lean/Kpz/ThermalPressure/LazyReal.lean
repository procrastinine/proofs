import Kpz.ThermalPressure.LazyScalar

/-!
# The size of the tracial adjoint eigenvalue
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
theorem spin_image (hA : SingleSpin A) {F : Module.End ℂ (Mat α)} (h : ThermalCurrent.Covariant A F) :
    ∃ z : ℂ, ∀ b, F (A.T b) = z • A.T b := by
  obtain ⟨z,hz⟩ := hA _ h
  refine ⟨z,fun b => ?_⟩
  simpa only [Rep.act_single] using hz (Pi.single b 1)

omit [Nonempty α] [NeZero d] in
theorem spin_channel (hA : SingleSpin A) (ha : 0 < A.cT) (b : Fin N)
    (h : Rotates R A V) :
    ∃ z : ℝ, ∀ i, Quadratic.singleton R (A.T i) = (z:ℂ) • A.T i := by
  obtain ⟨z,hz⟩ := spin_image (F:=Quadratic.singleton R) hA
    (channel_covariant (A:=A) (D:=V.T) (1 : One d) R.unit_left h (fun _ => Commute.one_left _))
  have hn : A.T b ≠ 0 := by
    intro e
    have he := A.trace_orth b b
    rw [e,Matrix.mul_zero,ntr_zero,ite_eq_left rfl] at he
    exact Complex.ofReal_ne_zero.mpr ha.ne' he.symm
  have hr : (z.re:ℂ) = z := by
    apply spin_real (A.herm b) hn
    rw [← hz, singleton_formula, ← trR_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_auxHom,A.herm,Matrix.mul_assoc]
  exact ⟨z.re,by rw [hr]; exact hz⟩

theorem spin_retention (h : Rotates R A V) (b : Fin N) (ha : 0 < A.cT)
    (hz : Quadratic.singleton R (A.T b) = (z:ℂ) • A.T b) :
    2 * A.cT ≤ (A.cT + V.cT) * (1+z) := by
  let D := siteL A b (κ:=Fin d)
  let P := siteR V b (ι:=α)
  have hh : Dᴴ = D := by simp only [D,siteL,conjTranspose_kronecker,conjTranspose_one,A.herm]
  have he : ms D = A.cT := by
    rw [ms,hh]
    simp only [D,siteL,← mul_kronecker_mul,ntr_kronecker,ntr_one,mul_one,
      A.trace_orth,ite_true,Complex.ofReal_re]
  have hp : ntr (Dᴴ * P) = 0 := by
    simp only [D,P,siteL,siteR,conjTranspose_kronecker,conjTranspose_one,A.herm,
      ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,ntr_kronecker,A.ntr_T,zero_mul]
  have hq : ntr (Pᴴ * D) = 0 := by rw [← conjTranspose_conjTranspose (Pᴴ * D), ntr_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,hp,star_zero]
  have hn := ms_overlap R.R (D+P) D R.unit_left (h b)
  rw [ms_return R.unit_left,conjTranspose_add,Matrix.add_mul,ntr_add,hq,add_zero,
    ms_add_orth hp,he] at hn
  rw [singleton_formula,auxHom_apply] at hz
  have hz' := aux_change (A:=A) b (R:=R) (z:=z) hz
  have ht : (ntr (Dᴴ * D)).re = A.cT := he
  rw [ht,hz',site_ms] at hn
  apply le_of_mul_le_mul_left _ (show 0 < 2*A.cT by positivity)
  linarith

end HalfLine

end Kpz.ThermalPressure

