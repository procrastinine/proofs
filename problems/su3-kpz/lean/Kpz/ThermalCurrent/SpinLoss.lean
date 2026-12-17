import Kpz.ThermalCurrent.VertexNorm

/-!
# Exact loss of the spin component

For an invariant physical input the normalized spin autocorrelation is
real and lies between minus one and one. Its defect from one is exactly
the mean square of the spin transferred by the sweep divided by twice
the register variance.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

variable (R : Gate α d) (Q : Matrix α α ℂ)

/-- The correlation is a complex linear functional of the physical state. -/
def transmission (l : ℕ) : Obs d l →ₗ[ℂ] ℂ where
  toFun ρ := ntr (Q * contract ρ (registerSweep R Q l)) / ntr (Q*Q)
  map_add' _ _ := by
    rw [map_add, LinearMap.add_apply, Matrix.mul_add, ntr_add, add_div]
  map_smul' _ _ := by
    rw [map_smul, RingHom.id_apply, LinearMap.smul_apply, mul_smul_comm, ntr_smul,
      smul_eq_mul, mul_div_assoc]

variable {R Q} {ρ : Obs d n} {v : Fin N → ℝ}

theorem transmission_eq {z : ℂ} (hv : ntr (Q*Q) ≠ 0)
    (hz : contract ρ (registerSweep R Q n) = z • Q) :
    transmission R Q n ρ = z := by
  change ntr (Q * contract ρ (registerSweep R Q n)) / _ = z
  rw [hz, mul_smul_comm, ntr_smul, mul_div_cancel_right₀ _ hv]

theorem Rotates.transmit (h : Rotates R A V) (S : LaxData.Sectors A.T)
    (ha : A.cT ≠ 0) (hp : Block.SpinInvariant V ρ)
    (hv : ntr (A.act v * A.act v) ≠ 0) :
    contract ρ (registerSweep R (A.act v) n) =
      transmission R (A.act v) n ρ • A.act v := by
  obtain ⟨z,hz⟩ := h.spin S ha hp
  rw [transmission_eq hv (hz v), hz]

theorem transmission_real (hq : Qᴴ = Q) (hp : ρᴴ = ρ) :
    ((transmission R Q n ρ).re : ℂ) = transmission R Q n ρ := by
  suffices h : star (transmission R Q n ρ) = transmission R Q n ρ by
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im h
      rw [Complex.star_def, Complex.conj_im] at hi
      rw [Complex.ofReal_im]
      linarith
  change star (ntr (Q * contract ρ (registerSweep R Q n)) / ntr (Q*Q)) = _
  rw [star_div₀, ← ntr_conjTranspose, ← ntr_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, ← contract_star, ← register_star, hp, hq, ntr_mul_comm]
  rfl

theorem transmission_square {z w : ℝ} (hq : Qᴴ = Q) (hn : ntr ρ = 1)
    (hv : ntr (Q*Q) = (w:ℂ))
    (hi : ntr (contract ρ (registerSweep R (Q*Q) n)) = ntr (Q*Q))
    (hz : contract ρ (registerSweep R Q n) = (z:ℂ) • Q) (t : ℝ) :
    square (registerSweep R Q n - (t:ℂ) • auxHom α _ Q) ρ =
      (1 - 2*t*z + t^2) * w := by
  rw [square, average_apply, ← contract_ntr, conjTranspose_sub, ← register_star,
    conjTranspose_smul, conjTranspose_auxHom, hq, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← register_mul,
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← map_mul,
    map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    contract_right, contract_left, contract_aux, hn, one_smul, hz,
    smul_mul_assoc, mul_smul_comm, ntr_sub, ntr_sub, ntr_sub, hi]
  simp only [ntr_smul, hv, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re]
  ring

variable [Nonempty α] [NeZero d]

/-- Exact defect and a bound independent of all register dimensions. -/
theorem Rotates.loss (h : Rotates R A V) (S : LaxData.Sectors A.T) (ha : A.cT ≠ 0)
    (hi : Block.SpinInvariant V ρ) (hp : 0 ≤ ρ) (hn : ntr ρ = 1)
    {w : ℝ} (hw : 0 < w) (hv : ntr (A.act v * A.act v) = (w:ℂ)) :
    ‖transmission R (A.act v) n ρ‖ ≤ 1 ∧
    2 * w * ‖1 - transmission R (A.act v) n ρ‖ =
      square (registerSweep R (A.act v) n - auxHom α _ (A.act v)) ρ ∧
    2 * w * ‖1 - transmission R (A.act v) n ρ‖ ≤ (n * vertexCost R (A.act v)) ^ 2 := by
  let z := (transmission R (A.act v) n ρ).re
  have hz : (z:ℂ) = transmission R (A.act v) n ρ :=
    transmission_real (A.act_herm _) (IsSelfAdjoint.of_nonneg hp)
  have ht := h.transmit S ha hi (hv ▸ Complex.ofReal_ne_zero.mpr hw.ne' :
    ntr (A.act v * A.act v) ≠ 0)
  rw [← hz] at ht
  have hs := transmission_square (A.act_herm v) hn hv (h.trace S hi hn _) ht
  have hh (t : ℝ) : 0 ≤ 1 - 2*t*z + t^2 :=
    nonneg_of_mul_nonneg_left ((hs t) ▸ square_nonneg _ ρ hp) hw
  have h₁ : z ≤ 1 := by linarith [hh 1]
  have h₂ : -1 ≤ z := by linarith [hh (-1)]
  have hd : 2 * w * ‖1 - transmission R (A.act v) n ρ‖ =
      square (registerSweep R (A.act v) n - auxHom α _ (A.act v)) ρ := by
    have ht' := hs 1
    rw [Complex.ofReal_one, one_smul] at ht'
    rw [ht', ← hz, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁)]
    ring
  refine ⟨?_,hd,hd.le.trans ((square_le _ ρ hp hn).trans ?_)⟩
  · rw [← hz, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨h₂,h₁⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) (sweep_cost R (A.act v) n) 2

end Kpz.ThermalCurrent
