import Kpz.ThermalRegister.SpinPolynomial

/-!
# Comparison of the register derivative with the adjoint model

Both errors in this comparison, the reordering of generators and
the spectral approximation, are controlled after one commutator.
The model at a real rapidity combines the interaction and its square.
The constants below are independent of the register width.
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

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

lemma hn_kron (Y : Matrix α α ℂ) (D : Matrix ι ι ℂ) :
    hn (Y ⊗ₖ D)^2 = hn Y^2 * hn D^2 := by
  have h := congrArg Complex.im (pairing_swap Y Y)
  rw [Complex.star_def,Complex.conj_im,pairing] at h
  rw [hn_sq,hn_sq,hn_sq,conjTranspose_kronecker,← mul_kronecker_mul,
    Matrix.trace_kronecker,Complex.mul_re,show (trace (Yᴴ * Y)).im = 0 by linarith,
    zero_mul,sub_zero]

def orderCost (S : Setting N d) (b : Fin N) := N * ∑ t, hn (orderTerm S b t)^2

lemma orderCost_nonneg (S : Setting N d) (b : Fin N) : 0 ≤ orderCost S b :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma order_estimate (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) (hy : A.cas Y = (c:ℂ) • Y)
    (b : Fin N) :
    hn (adM (orderError A b) (auxHom α _ Y))^2 ≤ orderCost S b * (c*hn Y^2) := by
  rw [order_comm]
  apply (hn_sum_square _).trans
  rw [orderCost,Fintype.card_fin,mul_assoc,Finset.sum_mul,← sum_inner A Y hy]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (Nat.cast_nonneg _)
  rw [hn_kron,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun j => hn (adM (A.T j) Y)^2) (fun _ _ => sq_nonneg _) (mem_univ _))
    (sq_nonneg _)

def squareDerivative (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (Y : Matrix α α ℂ) :=
  adM (pairX A B * pairX A B) (auxHom α _ Y)

/-- The derivative of the quadratic approximation. At zero rapidity it is twice the
derivative of the square. -/
def angleDerivative (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (s u : ℝ) (Y : Matrix α α ℂ) :=
  ((2*angle s u:ℝ):ℂ) • squareDerivative A B Y -
    (((4*u*angle s u:ℝ):ℂ)*Complex.I) • adM (pairX A B) (auxHom α _ Y)

omit [Nonempty α] [NeZero d] in
lemma expand_angle (a z : ℂ) (F G : PairM α (Fin N)) (b : Fin N) :
    expand S (a • F - z • G) b = a • expand S F b - z • expand S G b := by
  simp only [expand,blkM_sub,blkM_smul,sub_kron,smul_kronecker,sum_sub_distrib,Finset.smul_sum]

lemma derivative_decomposition (hb : IsAdjoint B) (R : Gate α d) (s u : ℝ) (b : Fin N)
    (Y : Matrix α α ℂ) :
    ((s^2:ℝ):ℂ) • change R S.V Y b + expand S (angleDerivative A B s u Y) b =
      adM (remainder A R s u b) (auxHom α _ Y) -
        ((2*angle s u:ℝ):ℂ) • adM (orderError A b) (auxHom α _ Y) := by
  have ht : adM (siteR S.V b) (auxHom α _ Y) = 0 :=
    sub_eq_zero.mpr (aux_site_comm _ _).symm
  rw [remainder,physical_polynomial hb,physical_linear hb,angleDerivative,expand_angle,
    squareDerivative,← expand_ad,← expand_ad,change]
  simp only [ad_apply,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_sub] at ht ⊢
  rw [sub_eq_zero.mp ht]
  abel

def derivativeCost (S : Setting N d) (C L : ℝ) :=
  ∑ b, (2304 * L^4*C^2*(N*S.V.cT)*S.V.cT + 8 * orderCost S b)

lemma derivativeCost_nonneg (S : Setting N d) (C L : ℝ) : 0 ≤ derivativeCost S C L := by
  have hv := S.cV_pos
  exact sum_nonneg fun b _ => add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (orderCost_nonneg _ _))

variable {I : Type} [Fintype I] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)
  {C s L : ℝ} (hs : C ≤ s) (hc : 0 ≤ C)
  (hgap : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C)
  {r : ℝ} (hr : 1 ≤ r) (hsep : GradientBound P (s/(2*r)))
  (hcard : (Fintype.card I:ℝ)^4*r^2 ≤ L^4)

include hs hc hgap hr hsep hcard

theorem derivative_comparison (hs₀ : 0 < s) (u : ℝ) (hb : IsAdjoint B) (Y : Matrix α α ℂ)
    (hy : A.cas Y = (c:ℂ) • Y) (h₀ : 0 ≤ c) :
    ∑ b, hn (((s^2:ℝ):ℂ) • change (spectralGate h u) S.V Y b +
        expand S (angleDerivative A B s u Y) b)^2 ≤
      derivativeCost S C L * (c*(d*hn Y^2)) := by
  rw [derivativeCost,Finset.sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [derivative_decomposition hb]
  apply (hn_sub _ _).trans
  have ha : ‖((2*angle s u:ℝ):ℂ)‖^2 ≤ 4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    nlinarith [angle_nonneg s u,angle_le_one s u]
  rw [hn_smul,mul_pow]
  have ha' := mul_le_mul_of_nonneg_right ha
    (sq_nonneg (hn (adM (orderError A b) (auxHom α (Fin d) Y))))
  have he := residual_derivative h u hs₀ hs hc hgap hr hsep Y b
  rw [pair_gradient A Y hy] at he
  have hv := S.cV_pos
  have ho := order_estimate A Y hy b
  have h₁ : hn (adM (orderError A b) (auxHom α _ Y))^2 ≤ orderCost S b * (c * (d*hn Y^2)) := by
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
    exact ho.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg _) hd) h₀) (orderCost_nonneg S b))
  have h₂ := he.trans (show 1152*((Fintype.card I:ℝ)^4*r^2)*C^2*(N*S.V.cT)*(S.V.cT*c*(d*hn Y^2)) ≤
      1152*L^4*C^2*(N*S.V.cT)*(S.V.cT*c*(d*hn Y^2)) by gcongr)
  linarith

end Casimir

end Kpz.ThermalRegister
