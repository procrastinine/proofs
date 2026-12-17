import Kpz.ThermalRegister.CurrentEstimates

/-!
# One-site marginals and two-site spin covariances

Spin invariance and irreducibility of the physical representation
make a one-site marginal tracial. Simplicity implies isotropic
spin covariances at every pair of sites. These facts require
neither independence nor reflection of the state.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}


lemma trace_unit (X : One d) (i j : Fin d) :
    Matrix.trace (X * eu i j) = X j i := by
  simp [eu,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,single_apply,ite_and]

lemma tracial_marginal (hw : SpinInvariant V W) (i : Fin n) (X Y : One d) :
    ntr (W * loc i (X*Y)) = ntr (W * loc i (Y*X)) := by
  let D : One d := Matrix.of (fun a b => ntr (W * loc i (eu b a)))
  have hd (Z : One d) : ntr (W * loc i Z) = Matrix.trace (D*Z) := by
    rw [matrix_eq_sum_eu Z]
    simp only [loc_sum,loc_smul,Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
      Matrix.trace_smul,smul_eq_mul,trace_unit,ntr_sum,ntr_smul]
    rfl
  have hc (a : Fin N) : D * V.T a = V.T a * D := by
    ext x y
    have ha := hw.loc_ad i a (eu y x)
    rw [hd,ad_apply,Matrix.mul_sub,Matrix.trace_sub,sub_eq_zero,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm _ (V.T a),
      ← Matrix.mul_assoc,trace_unit,trace_unit] at ha
    exact ha
  obtain ⟨z,hz⟩ := V.irred D hc
  rw [hd,hd,hz,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.one_mul,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_mul_comm]

def correlation (W : Obs d n) (q : One d) (i j : Fin n) :=
  ntr (W * (loc i q * loc j q))

lemma correlation_symm (W : Obs d n) (q : One d) (i j : Fin n) :
    correlation W q i j = correlation W q j i := by
  by_cases h : i = j
  · rw [h]
  · rw [correlation,correlation,loc_comm h]

lemma correlation_sum (W : Obs d n) (q : One d) :
    ∑ i : Fin n, ∑ j : Fin n, correlation W q i j =
      ntr (W * (sumSpin q n * sumSpin q n)) := by
  simp only [sumSpin,correlation,Finset.sum_mul,Finset.mul_sum,ntr_sum]
  exact Finset.sum_comm

lemma correlation_ad (hw : SpinInvariant V W) (i j : Fin n) (a : Fin N) (X Y : One d) :
    ntr (W * (loc i (adM (V.T a) X) * loc j Y)) =
      -ntr (W * (loc i X * loc j (adM (V.T a) Y))) := by
  have he := ntr_ad (sumSpin (V.T a) n) W (loc i X * loc j Y)
  rw [ad_eq_zero (hw a).symm.eq,Matrix.zero_mul,ntr_zero,ad_mul,sumSpin,total_ad,
    total_ad,Matrix.mul_add,ntr_add] at he
  exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp he.symm)

open Kpz.ThermalRegister.Casimir (adjointT adjointT_apply adjointT_irred)

lemma isotropic (hw : SpinInvariant V W) (i j : Fin n) (c a b : Fin N) :
    ntr (W * (loc i (V.T a) * loc j (V.T b))) =
      if a = b then correlation W (V.T c) i j else 0 := by
  let Z : One N := Matrix.of fun a b => ntr (W * (loc i (V.T a) * loc j (V.T b)))
  have h (a : Fin N) : Z * adjointT G a = adjointT G a * Z := by
    ext x y
    have he := correlation_ad hw i j a (V.T x) (V.T y)
    rw [ad_apply,ad_apply,V.comm,V.comm] at he
    simp only [loc_sum,loc_smul,ntr_sum,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
      Matrix.mul_smul,ntr_smul,Finset.mul_sum] at he
    have he' := congrArg Neg.neg he
    rw [neg_neg] at he'
    simp only [Z,Matrix.mul_apply,of_apply,adjointT_apply,G.f_anti23 a _ x,
      Complex.ofReal_neg,mul_neg,neg_mul,Finset.sum_neg_distrib]
    refine Eq.trans ?_ (he'.symm.trans ?_)
    · exact sum_congr rfl fun k _ => by ring
    · congr 1
      exact sum_congr rfl fun k _ => by ring
  obtain ⟨z,hz⟩ := adjointT_irred G Z h
  change Z a b = if a=b then Z c c else 0
  rw [hz]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,ite_true,mul_one,mul_zero]

end Kpz.ThermalRegister.Response

