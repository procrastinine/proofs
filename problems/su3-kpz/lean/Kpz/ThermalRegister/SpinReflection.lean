import Kpz.ThermalRegister.SpinBlocks

/-!
# Reflection of the off-diagonal site spins

At zero rapidity, adjacent tensor summands have opposite phases. Every
off-diagonal site spin changes sign under the gate. The diagonal part
of the input mixed gradient vanishes, so the error in reflecting the
gradient consists of commutators with the spectral projections.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {I : Type} [Fintype I] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)

theorem spectral_mixed (u : ℝ) :
    Commute (spectralGate h u).R (Xof A) := by
  apply Commute.smul_left
  change P.op (z u) * pairX A S.V = pairX A S.V * P.op (z u)
  simp only [PairSpectrum.op,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,
    P.eig,P.eig_left]

include h in
lemma label_norm (u : ℝ) (i : I) : ‖z u i‖ = 1 := by
  have hh := congrArg norm (h.unit u i)
  rw [norm_mul,norm_star,norm_one] at hh
  nlinarith [norm_nonneg (z u i)]

lemma site_edge (P : PairSpectrum A S.V I) (i j : I) (hij : i ≠ j) (b : Fin N)
    (hb : P.P i * siteR S.V b * P.P j ≠ 0) : P.graph.Adj i j := by
  refine ⟨hij,b,fun h₀ => hb ?_⟩
  have h₁ : P.P i * (siteL A b + siteR S.V b) * P.P j = 0 := by
    rw [(P.inv i b).eq,Matrix.mul_assoc,P.orth i j hij,Matrix.mul_zero]
  rw [pairY,mul_sub,sub_mul] at h₀
  rw [mul_add,add_mul,sub_eq_zero.mp h₀,← two_smul ℂ] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left (by norm_num)

theorem spectral_push (u : ℝ) (Y : PairM α (Fin d)) :
    push (spectralGate h u) Y = P.op (z u) * Y * (P.op (z u))ᴴ := by
  simp only [push_apply,spectralGate,conjTranspose_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul,Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

lemma moved_block (u : ℝ) (b : Fin N) (i j : I) :
    P.P i * moved (spectralGate h u) S.V b * P.P j =
      (z u i * star (z u j)) • (P.P i * siteR S.V b * P.P j) := by
  rw [moved,spectral_push,P.op_star,← Matrix.mul_assoc,← Matrix.mul_assoc,P.op_left,
    Matrix.mul_assoc _ (P.op _),P.op_right,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    smul_smul]

theorem reflected_site (b : Fin N) (j : I) :
    (moved (spectralGate h 0) S.V b + siteR S.V b) * P.P j =
      (2:ℂ) • (P.P j * siteR S.V b * P.P j) := by
  have he (i : I) :
      P.P i * ((moved (spectralGate h 0) S.V b + siteR S.V b) * P.P j) =
        P.P i * ((2:ℂ) • (P.P j * siteR S.V b * P.P j)) := by
    rw [← Matrix.mul_assoc,mul_add,add_mul,moved_block h,mul_smul_comm,
      ← Matrix.mul_assoc,← Matrix.mul_assoc]
    by_cases hij : i = j
    · subst i
      rw [P.idem,mul_comm (z 0 j),h.unit,one_smul,two_smul]
    rw [P.orth _ _ hij,Matrix.zero_mul,Matrix.zero_mul,smul_zero]
    by_cases hb : P.P i * siteR S.V b * P.P j = 0
    · rw [hb,smul_zero,add_zero]
    have ha := site_edge P i j hij b hb
    rw [h.step ha,phase_zero (sub_ne_zero.mpr (h.gaps ha)),neg_one_mul,neg_mul,
      mul_comm (z 0 j),h.unit,neg_one_smul,neg_add_cancel]
  have hh := sum_congr (s₁:=univ) (s₂:=univ) rfl fun i _ => he i
  simpa only [← Finset.sum_mul,P.complete,Matrix.one_mul] using hh

theorem reflected_column (Y : Matrix α α ℂ) (j : I) :
    (rotatedGradient (spectralGate h 0) A Y + adM (Xof A) (auxHom α _ Y)) * P.P j =
      (-2:ℂ) • (∑ b, adM (P.P j) (current A Y b) * siteR S.V b * P.P j) := by
  have hz : P.P j * adM (Xof A) (auxHom α _ Y) * P.P j = 0 := by
    change P.P j * adM (pairX A S.V) _ * P.P j = _
    rw [x_block,sub_self,Complex.ofReal_zero,zero_smul]
  rw [← current_gradient,rotatedGradient,← sum_add_distrib,Finset.sum_mul]
  simp_rw [← Matrix.mul_add,Matrix.mul_assoc _ (_+_),reflected_site h,mul_smul_comm]
  rw [← Finset.smul_sum]
  simp only [ad_apply,sub_mul,sum_sub_distrib,Matrix.mul_assoc,← Finset.mul_sum]
  rw [← current_gradient,Matrix.mul_assoc,Finset.sum_mul] at hz
  simp only [Matrix.mul_assoc] at hz
  rw [hz,zero_sub,neg_smul,smul_neg,neg_neg]

end Casimir

end Kpz.ThermalRegister
