import Kpz.ThermalRegister.RootDirection

/-!
# First moments on the highest line

The rank-one projection on a highest vector has zero expectation
against all root operators. The Cartan terms of the coupling
therefore determine every spin expectation.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

lemma column_projector (hx : X ≠ 0) :
    ∃ P : One n, Pᴴ=P ∧ P*P=P ∧ trace P = 1 ∧
    ∀ (M : One n) (c : ℂ), M*X = c • X → M*P = c • P := by
  let z := trace (Xᴴ * X)
  have hz : z ≠ 0 := mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hx
  have hh : star z = z := by
    rw [show z = trace (Xᴴ * X) from rfl,← Matrix.trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose]
  have he : Xᴴ * X = z • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    simp [z,Matrix.trace]
  refine ⟨z⁻¹ • (X*Xᴴ),?_,?_,?_,?_⟩
  · rw [conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,star_inv₀,hh]
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ X,
      he,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,inv_smul_smul₀ hz]
  · rw [Matrix.trace_smul,Matrix.trace_mul_comm,smul_eq_mul]
    exact inv_mul_cancel₀ hz
  intro M c h
  rw [Matrix.mul_smul,← Matrix.mul_assoc,h,Matrix.smul_mul,smul_comm]

lemma column_means (hV : V.cT ≠ 0) (hx : V.act x = R.linearH ω)
    {P : One n} (hh : Pᴴ=P) (ht : trace P = 1)
    (hp : ∀ j, R.E j * P = 0)
    (hc : ∀ a, R.H a * P = ((s * ω a:ℝ):ℂ) • P) (a : Fin N) :
    trace (V.T a * P) = ((s*x a:ℝ):ℂ) := by
  have hz (i : J) : trace (R.F i * P) = 0 := by
    have he := congrArg Matrix.conjTranspose (hp i)
    rw [conjTranspose_mul,hh,conjTranspose_zero] at he
    rw [Matrix.trace_mul_comm,RootBrackets.F,he,Matrix.trace_zero]
  have he := congrArg (fun M => trace (M * P)) (R.lie_expansion (spin_mem V a))
  simp only [Matrix.smul_mul,Matrix.add_mul,Finset.sum_mul,Matrix.trace_add,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul,hc,ht,hp,hz,Matrix.trace_zero,mul_zero,mul_one,
    add_zero,Finset.sum_const_zero,Complex.ofReal_mul] at he
  have he' := V.ntr_T_lc a (fun b => (x b:ℂ))
  rw [← V.act_eq_lc,hx,ntr_mul_comm,RootBasis.linearH,Finset.sum_mul] at he'
  simp only [smul_mul_assoc,ntr_sum,ntr_smul] at he'
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hV)
  rw [he,Complex.ofReal_mul,show (V.cT:ℂ) * (s*x a) = s * (x a * (V.cT:ℂ)) by ring,
    ← he',Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {A : Rep S.𝔤 (Fin n)} {U : RootBasis A L J}

theorem highest_line (hA : A.cT ≠ 0) (hx : A.act x = U.linearH ω)
    (h : U.HighestColumn (s • ω) X) : ∃ H, WeightLine A s x H := by
  obtain ⟨H,hh,hi,ht,he⟩ := column_projector h.nonzero
  have hp (j : J) : U.E j * H = 0 := by
    simpa only [zero_smul] using he (U.E j) 0 (by rw [h.raised,zero_smul])
  have hc (a : L) : U.H a * H = ((s * ω a:ℝ):ℂ) • H := he _ _ (h.cartan a)
  refine ⟨H,hh,hi,ht,fun a => ?_⟩
  rw [ip,pairing,hh,Matrix.trace_mul_comm,Matrix.mul_assoc,hi,
    column_means hA hx hh ht hp hc,Complex.ofReal_re]

end Kpz.ThermalRegister.Casimir
