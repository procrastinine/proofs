import Kpz.ThermalRegister.CurrentQuadratic
import Kpz.ThermalRegister.CurrentBlock
import Kpz.ThermalRegister.CanonicalAdjoint

/-!
# The register trace of two linear entries

For a reducible register the generators still have a scalar trace form
by simplicity. This determines the full physical matrix obtained by
contracting the first commutator against another generator.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalCurrent.Quadratic

variable {s : ℕ} {h u t C : ℝ} (P : Quadratic V α s h)

open Kpz.ThermalRegister.Casimir (adjointT adjointT_apply adjointT_irred)

lemma trace_form :
    ∃ z : ℂ, ∀ a b, ntr (P.T a * P.T b) = if a = b then z else 0 := by
  let Z : One N := Matrix.of fun a b => ntr (P.T a * P.T b)
  have h (a : Fin N) : Z * adjointT G a = adjointT G a * Z := by
    ext i j
    have he := ntr_ad (P.T a) (P.T i) (P.T j)
    rw [P.bracket,P.bracket] at he
    simp only [ntr_sum,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,ntr_smul,
      Finset.mul_sum] at he
    have he' := congrArg Neg.neg he
    rw [neg_neg] at he'
    simp only [Z,Matrix.mul_apply,of_apply,adjointT_apply,G.f_anti23 a _ i,
      Complex.ofReal_neg,mul_neg,neg_mul,Finset.sum_neg_distrib]
    refine Eq.trans ?_ (he'.symm.trans ?_)
    · exact sum_congr rfl fun k _ => by ring
    · congr 1
      exact sum_congr rfl fun k _ => by ring
  obtain ⟨z,hz⟩ := adjointT_irred G Z h
  refine ⟨z,fun a b => ?_⟩
  have e := congrFun (congrFun hz a) b
  simpa only [Z,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    mul_ite, mul_one,mul_zero] using e

def component (X : One d) (p : Fin d × Fin d) : ℂ := X p.1 p.2

lemma reconstruction (i : Fin n) (X Y : One d) :
    (∑ p : Index d, (component X p.1 * component Y p.2) • physical i p) =
    loc i (X*Y) := by
  have h (D : One d) : loc i D =
      ∑ p : Fin d × Fin d, component D p • loc i (eu p.1 p.2) := by
    conv_lhs => rw [matrix_eq_sum_eu D]
    rw [Fintype.sum_prod_type]
    simp only [component,loc_sum,loc_smul]
  rw [← loc_mul_loc, h X,h Y,Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,physical]
  exact Finset.sum_comm

lemma collapse (i : Fin n) (X Y : One d) (z : ℂ) :
    (∑ p : Index d, (component X p.1 * component Y p.2 * z) • physical i p) =
    z • loc i (X*Y) := by
  rw [← reconstruction,Finset.smul_sum]
  exact sum_congr rfl fun p _ => by rw [smul_smul,mul_comm z]

lemma comm_entry (i j : Fin d) (Z : Mat α) :
    adM (entry i j P.W) Z = ∑ a, V.T a i j • adM (P.T a) Z := by
  have hc (X : Mat α) (z : ℂ) : adM (X + z • 1) Z = adM X Z := by
    simp only [ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, add_sub_add_right_eq_sub]
  rw [W,shift,map_add,map_smul,entry_one,smul_smul,hc]
  simp only [Quadratic.coupling,map_sum,entry_kron,ad_sum_left,ad_smul_left]

lemma quadratic_entry (p : Index d) :
    quadratic P.W p =
      ∑ a, ∑ b, (component (V.T a) p.1 * component (V.T b) p.2) • adM (P.T a) (P.T b) := by
  rw [quadratic,map_neg,ad_skew,neg_neg,comm_entry]
  refine sum_congr rfl fun a _ => ?_
  rw [ad_skew,comm_entry]
  simp only [← Finset.sum_neg_distrib,Finset.smul_sum,smul_neg,smul_smul,component]
  exact sum_congr rfl fun b _ => by rw [ad_skew,smul_neg,neg_neg]

lemma sum_f (a : Fin N) :
    ∑ b, ∑ c, (G.f b c a:ℂ) • (V.T b * V.T c) =
      (Complex.I * G.Cadj / 2) • V.T a := by
  have he := V.sum_f_comm a
  simp only [smul_sub,Finset.sum_sub_distrib] at he
  have h : (∑ b, ∑ c, (G.f b c a:ℂ) • (V.T c * V.T b)) =
      -∑ b, ∑ c, (G.f b c a:ℂ) • (V.T b * V.T c) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun c _ => by rw [G.f_anti b c,Complex.ofReal_neg,neg_smul]
  rw [h] at he
  linear_combination (norm := module) (1/2:ℂ) • he

variable {P} {z : ℂ}
  (hz : ∀ a b, ntr (P.T a * P.T b) = if a = b then z else 0)
include hz

lemma trace_bracket (a b c : Fin N) :
    ntr (adM (P.T a) (P.T b) * P.T c) = Complex.I * (G.f a b c:ℂ) * z := by
  rw [P.bracket]
  simp only [Matrix.smul_mul,Finset.sum_mul,ntr_smul,ntr_sum,hz,mul_ite,mul_zero,
    Finset.sum_ite_eq',mem_univ,ite_true,mul_assoc]

lemma quadratic_trace (i : Fin n) (c : Fin N) :
    (∑ p : Index d, ntr (quadratic P.W p * P.T c) • physical i p) =
      (-(G.Cadj:ℂ) * z / 2) • loc i (V.T c) := by
  simp only [quadratic_entry,Finset.sum_mul,Matrix.smul_mul,ntr_sum,ntr_smul,trace_bracket hz,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  have aux (a : Fin N) :
      (∑ p : Index d, ∑ b, (component (V.T a) p.1 * component (V.T b) p.2 *
        (Complex.I * (G.f a b c:ℂ) * z)) • physical i p) =
      ∑ b, (Complex.I * (G.f a b c:ℂ) * z) • loc i (V.T a * V.T b) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => collapse _ _ _ _
  simp_rw [aux]
  have he := congrArg (fun X => (Complex.I*z) • loc i X) (sum_f (V:=V) c)
  simp only [loc_sum,loc_smul,Finset.smul_sum,smul_smul] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring_nf
  · congr 1
    linear_combination (G.Cadj:ℂ)*z/2 * Complex.I_mul_I

end Kpz.ThermalRegister.Response

