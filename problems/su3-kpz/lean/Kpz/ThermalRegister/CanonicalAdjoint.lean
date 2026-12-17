import Kpz.ThermalRegister.SpinGrading

/-!
# The adjoint module

A faithful physical representation identifies the matrices of the
adjoint action with commutators. In these coordinates simplicity gives
the scalar commutant, and the trace form is the adjoint Casimir.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}

def adjointT (G : LieAlg N) (a : Fin N) := adH G (Pi.single a 1)

lemma adjointT_apply (G : LieAlg N) (a i j : Fin N) :
    adjointT G a i j = Complex.I * (G.f a j i : ℂ) := by
  simp [adjointT, adH, Pi.single_apply, apply_ite Complex.ofReal,ite_mul]

lemma adjointT_lc (V : Rep G (Fin n)) (a : Fin N) (v : Fin N → ℂ) :
    V.lc (adjointT G a *ᵥ v) = adM (V.T a) (V.lc v) := by
  rw [adjointT,← V.comm_act_lc,V.act_single_smul,Complex.ofReal_one,one_smul,ad_apply]

lemma adjointT_comm (hV : V.cT ≠ 0) (a b : Fin N) :
    adjointT G a * adjointT G b - adjointT G b * adjointT G a =
    Complex.I • ∑ i, (G.f a b i:ℂ) • adjointT G i := by
  refine Matrix.ext_iff_mulVec.2 fun v => V.lc_injective hV ?_
  simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec, sum_mulVec, map_sub,
    map_smul,map_sum,adjointT_lc]
  rw [← ad_bracket,ad_apply (V.T a) (V.T b),V.comm]
  simp only [ad_smul_left,ad_sum_left]

lemma adjointT_irred (G : LieAlg N) (M : One N)
    (hM : ∀ b, M * adjointT G b = adjointT G b * M) :
    ∃ z : ℂ, M = z • 1 := by
  have hθ (θ : Fin N → ℝ) : Commute (adH G θ) M := by
    have he : adH G θ = ∑ b, (θ b:ℂ) • adjointT G b := by
      ext i j
      simp only [adH,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        adjointT_apply,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    change adH G θ * M = M * adH G θ
    simp only [he,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,hM]
  have hγ (γ : FreeGroup (Fin N → ℝ)) : Commute (adGrp G γ) M := by
    induction γ with
    | one => rw [map_one]; exact Commute.one_left _
    | of θ => rw [adGrp_of]; exact Kpz.Singlet.commute_expI (hθ θ) 1
    | inv_of θ ih =>
      rw [adGrp_inv]
      exact comm_conjTranspose_of_unitary (adGrp_unitary _) ih
    | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
  exact adGrp_fixed (𝔤 := G) fun γ => by
    rw [(hγ γ).eq, Matrix.mul_assoc, adGrp_unitary, Matrix.mul_one]

lemma adjointT_trace (G : LieAlg N) (a b : Fin N) :
    ntr (adjointT G a * adjointT G b) =
    if a = b then ((G.Cadj / N:ℝ) : ℂ) else 0 := by
  have ht : trace ((adjointT G a)ᴴ * adjointT G b) =
      ((if a=b then G.Cadj else 0:ℝ):ℂ) := by
    rw [← G.casimir,Complex.ofReal_sum]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
      adjointT_apply,star_mul',Complex.star_def,Complex.conj_I,Complex.conj_ofReal,
      Complex.ofReal_sum,Complex.ofReal_mul]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    rw [G.f_anti a c,G.f_anti b c,Complex.ofReal_neg,Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
  rw [show (adjointT G a)ᴴ = adjointT G a from adH_herm _ _] at ht
  rw [ntr,Fintype.card_fin,ht]
  split <;> simp [div_eq_mul_inv,mul_comm]

def adjointRep (S : Setting N d) : Rep S.𝔤 (Fin N) where
  T := adjointT S.𝔤
  herm _ := adH_herm _ _
  comm := adjointT_comm S.cV_pos.ne'
  irred := adjointT_irred S.𝔤
  cT := S.𝔤.Cadj / N
  trace_orth := adjointT_trace S.𝔤

lemma adjointRep_isAdjoint (S : Setting N d) : IsAdjoint (adjointRep S) :=
  adjointT_apply S.𝔤

end Kpz.ThermalRegister.Casimir
