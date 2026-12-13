module

public import Squeezing.ProtectedChain
public import Squeezing.Conjecture
public import Squeezing.SpinBath

@[expose] public section


/-! Normalization of the actual product input and global-phase invariance of
readout moments. -/
noncomputable section
namespace Squeezing.ChainPhase
open ChainOperators Exchange GuardHilbert
open scoped BigOperators InnerProductSpace

theorem plusX_product (N : ℕ) : Conjecture.IsProduct (plusX N) := by
  let a : ℝ := (Real.sqrt 2)⁻¹
  have hasq : a^2 = 1/2 := by
    dsimp [a]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  refine ⟨fun _ _ => (a:ℂ), ?_, ?_⟩
  · intro i
    simp only [Complex.normSq_ofReal]
    nlinarith
  · intro x
    have hcard : Fintype.card (Config N) = 2^N := by simp [Config]
    change (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹ : ℝ):ℂ) = ∏ _i : Fin N, (a:ℂ)
    rw [hcard]
    have hpow (n : ℕ) : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
    simp [a,hpow]

theorem z_sum {N : ℕ} (x : Config N) :
    (∑ i, z x i) = (SpinBath.bathCharge x:ℂ)/2 := by
  unfold SpinBath.bathCharge
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  cases hb : x i <;> simp [z,hb]

def phase (n : ℕ) (μ : ℝ) : ℂ := Complex.exp ((μ:ℂ)*Complex.I*(n+2:ℕ)/4)

theorem phase_norm (n : ℕ) (μ : ℝ) : ‖phase n μ‖=1 := by
  simp [phase,Complex.norm_exp, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]

theorem expval_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (v : E) (c : ℂ) (hc : ‖c‖ = 1) :
    expval A (c • v) = expval A v := by
  have hsq : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc]; norm_num
  have h : star c * c = 1 := by
    change (starRingEnd ℂ) c * c = _
    rw [← Complex.normSq_eq_conj_mul_self, hsq]; simp
  dsimp [expval]
  rw [map_smul, inner_smul_left (𝕜:=ℂ), inner_smul_right (𝕜:=ℂ), ←mul_assoc]
  change (star c * c * _).re = _
  rw [h,one_mul]

theorem variance_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (v : E) (c : ℂ) (hc : ‖c‖=1) :
    variance A (c • v) = variance A v := by
  simp only [variance,expval_phase _ _ _ hc]

end Squeezing.ChainPhase
