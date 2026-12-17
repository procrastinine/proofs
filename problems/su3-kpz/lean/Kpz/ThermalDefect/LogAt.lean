import Kpz.ThermalDefect.LogarithmicTrace
import Kpz.ThermalDefect.WeightedPair

/-!
# Logarithmic derivatives before fixing a phase

We keep the scalar term separate. A common term drops out when
three gates are compared in the same register calculus.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}


variable {E B : Type} [Fintype E] [DecidableEq E] {p : ℝ}

variable {P R : ℂ → Mat ι} {D H : Mat ι} {x y z a b : ℂ}

structure LogAt (P : ℂ → Mat ι) (z : ℂ) (D : Mat ι) (a : ℂ) : Prop where
  unit : IsUnit (P z)
  derivative : HasDerivAt P (P z * D + a • P z) z

namespace LogAt

lemma of_unit (hu : IsUnit (P z)) (h : DifferentiableAt ℂ P z) :
    LogAt P z (Ring.inverse (P z) * deriv P z) 0 :=
  ⟨hu,by rw [← Matrix.mul_assoc,Ring.mul_inverse_cancel _ hu,Matrix.one_mul,zero_smul,add_zero]
         exact h.hasDerivAt⟩

lemma congr (h : LogAt P z D a) (he : R =ᶠ[𝓝 z] P) : LogAt R z D a := by
  refine ⟨by rw [he.eq_of_nhds]; exact h.unit, ?_⟩
  rw [he.eq_of_nhds]
  exact he.hasDerivAt_iff.mpr h.derivative

lemma shift (h : LogAt P (z+x) D a) :
    LogAt (fun w => P (w+x)) z D a := by
  refine ⟨h.unit, ?_⟩
  have h' := h.derivative.scomp z ((hasDerivAt_id' z).add_const x)
  rw [one_smul] at h'
  exact h'

lemma map (h : LogAt P z D a) (L : Mat ι →ₐ[ℂ] Mat κ) :
    LogAt (fun w => L (P w)) z (L D) a := by
  refine ⟨h.unit.map L, ?_⟩
  have he := L.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z h.derivative
  change HasDerivAt _ (L _) _ at he
  rw [map_add,map_mul,map_smul] at he
  exact he

lemma product (h : LogAt P z D a) (g : LogAt R z H b) :
    LogAt (fun w => P w * R w) z
      (H + Ring.inverse (R z) * D * R z) (a+b) := by
  refine ⟨h.unit.mul g.unit, ?_⟩
  have he := h.derivative.mul g.derivative
  apply he.congr_deriv
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc, add_smul]
  rw [Matrix.mul_assoc (P z) (R z) (Ring.inverse _),Ring.mul_inverse_cancel _ g.unit,
    Matrix.mul_one]
  abel

lemma smul {f : ℂ → ℂ} (h : LogAt P z D a) (hf : DifferentiableAt ℂ f z)
    (hu : f z ≠ 0) :
    LogAt (fun w => f w • P w) z D (logDeriv f z + a) := by
  constructor
  · have he := ((isUnit_iff_ne_zero.mpr hu).map (algebraMap ℂ (Mat ι))).mul h.unit
    rwa [Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul] at he
  · apply (hf.hasDerivAt.smul h.derivative).congr_deriv
    rw [logDeriv_apply,add_smul,smul_smul,div_mul_cancel₀ _ hu,smul_add,Matrix.smul_mul]
    rw [smul_comm a (f z)]
    abel

lemma rate {w : ℂ} {t : ℝ} (h : LogAt P (w-t) D a)
    {F : ℝ → Mat ι} (e : F t = D + (a-b) • 1) :
    HasRateAt (displaced P w) F b t := by
  have hh : HasDerivAt (fun v : ℝ => w-(v:ℂ)) (-1:ℂ) t :=
    (show HasDerivAt Complex.ofReal 1 t from Complex.ofRealCLM.hasDerivAt).const_sub _
  refine ⟨h.unit, ?_⟩
  apply (h.derivative.scomp t hh).congr_deriv
  rw [e,displaced,neg_smul,one_smul,Matrix.mul_add,Matrix.mul_smul, Matrix.mul_one,sub_smul]
  abel

end LogAt

end Kpz.ThermalDefect
