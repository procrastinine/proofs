import Kpz.ThermalRegister.SpinAngle
import Kpz.ThermalRegister.SpinBlocks

/-!
# Rotation of the mixed gradient

A gate multiplies each off-diagonal block of a site spin by the ratio of
two phases. The diagonal blocks of the mixed gradient vanish, and the
blocks which are not joined by an edge are commutators with the spectral
projections. The rotated gradient is therefore controlled by the phases
of the edges, at every real rapidity.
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

include h in
lemma label_ratio (u : ℝ) {i j : I} (hij : P.graph.Adj i j) :
    z u i * star (z u j) = phase (P.x i-P.x j) u := by
  rw [h.step hij u,mul_assoc,mul_comm (z u j),h.unit,mul_one]

/-- The error in rotating the gradient consists of commutators with the gate. -/
def rotationTail (A : Rep S.𝔤 α) (Z : PairM α (Fin d)) (Y : Matrix α α ℂ) :=
  ∑ b, adM (current A Y b) Z * siteR S.V b

theorem rotated_split (u : ℝ) (Y : Matrix α α ℂ) :
    rotatedGradient (spectralGate h u) A Y =
      P.op (z u) * adM (Xof A) (auxHom α _ Y) * (P.op (z u))ᴴ +
        rotationTail A (P.op (z u)) Y * (P.op (z u))ᴴ := by
  rw [← current_gradient,rotatedGradient,rotationTail,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [moved,spectral_push,ad_apply]
  simp only [Matrix.sub_mul,Matrix.mul_assoc]
  abel

/-- Blocks which are not joined by an edge see the gradient only through commutators
with the spectral projections. -/
lemma gradient_block (P : PairSpectrum A S.V I) (Y : Matrix α α ℂ) {i j : I} (hij : i ≠ j)
    (he : ¬P.graph.Adj i j) :
    P.P i * adM (Xof A) (auxHom α _ Y) * P.P j =
      (∑ b, adM (P.P i) (current A Y b) * siteR S.V b) * P.P j := by
  rw [← current_gradient,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  have hz : P.P i * siteR S.V b * P.P j = 0 := by
    by_contra hb
    exact he (site_edge P i j hij b hb)
  rw [ad_apply,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc (current A Y b),
    Matrix.mul_assoc (current A Y b),hz,Matrix.mul_zero,sub_zero]
  simp only [Matrix.mul_assoc]

lemma gradient_diagonal (P : PairSpectrum A S.V I) (Y : Matrix α α ℂ) (j : I) :
    P.P j * adM (Xof A) (auxHom α _ Y) * P.P j = 0 := by
  change P.P j * adM (pairX A S.V) _ * P.P j = _
  rw [x_block,sub_self,Complex.ofReal_zero,zero_smul]

lemma ip_double_blocks (P : PairSpectrum A S.V I) (F G : PairM α (Fin d)) :
    ip F G = ∑ i, ∑ j, ip (P.P i * F * P.P j) (P.P i * G * P.P j) := by
  have hb (i j : I) : ip (P.P i * F * P.P j) (P.P i * G * P.P j) = ip F (P.P i * G * P.P j) := by
    rw [ip_right,P.herm,Matrix.mul_assoc _ (P.P j),P.idem,ip_left,P.herm,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,P.idem]
  simp_rw [hb,← ip_sum']
  simp only [← Finset.mul_sum,← Finset.sum_mul,P.complete,Matrix.mul_one,Matrix.one_mul]

/-- The rotated gradient is diagonal in the spectral blocks. -/
theorem rotated_diagonal (P : PairSpectrum A S.V I) (w : I → ℂ) (G : PairM α (Fin d)) :
    ip (P.op w * G * (P.op w)ᴴ) G =
      ∑ i, ∑ j, (w i * star (w j)).re * hn (P.P i * G * P.P j)^2 := by
  rw [ip_double_blocks P]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hb : P.P i * (P.op w * G * (P.op w)ᴴ) * P.P j =
      (w i * star (w j)) • (P.P i * G * P.P j) := by
    rw [P.op_star,← Matrix.mul_assoc,← Matrix.mul_assoc,P.op_left,
      Matrix.mul_assoc _ (P.op _),P.op_right,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      smul_smul]
  rw [hb,ip_comm,ip_complex]

end Casimir

end Kpz.ThermalRegister
