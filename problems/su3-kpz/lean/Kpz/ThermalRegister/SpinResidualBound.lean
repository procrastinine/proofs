import Kpz.ThermalRegister.SpinRemainder

/-!
# The derivative of the residual site spin

The incoming register observable commutes with the physical generators,
so only derivatives of the spectral projections occur. Each such
derivative costs the inverse of the gradient scale.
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

lemma hn_sum_square {J : Type} [Fintype J] (U : J → Matrix ι ι ℂ) :
    hn (∑ j, U j)^2 ≤ (Fintype.card J:ℝ)*∑ j, hn (U j)^2 := by
  unfold hn
  rw [map_sum]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa only [card_univ] using
      sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => ‖hsEquiv (U j)‖))

lemma hn_sum_uniform {J : Type} [Fintype J] (U : J → Matrix ι ι ℂ)
    {C : ℝ} (hu : ∀ j, hn (U j)^2 ≤ C) :
    hn (∑ j, U j)^2 ≤ (Fintype.card J:ℝ)^2*C := by
  refine (hn_sum_square U).trans ?_
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum (s:=univ) (fun j _ => hu j)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])) (by positivity)

lemma hn_add_square (X Y : Matrix ι ι ℂ) :
    hn (X+Y)^2 ≤ 2 * hn X^2 + 2 * hn Y^2 := by
  simpa only [sub_neg_eq_add,hn_neg] using hn_sub X (-Y)

lemma site_left (b : Fin N) (Y : PairM α (Fin d)) :
    hn (siteR S.V b * Y)^2 ≤ N*S.V.cT*hn Y^2 :=
  (single_le_sum (s:=univ) (f:=fun a => hn (siteR S.V a * Y)^2)
    (fun _ _ => sq_nonneg _) (mem_univ b)).trans_eq
      (left_sum (right_herm S) (site_square S) _)

lemma site_right (b : Fin N) (Y : PairM α (Fin d)) :
    hn (Y * siteR S.V b)^2 ≤ N*S.V.cT*hn Y^2 :=
  (single_le_sum (s:=univ) (f:=fun a => hn (Y * siteR S.V a)^2)
    (fun _ _ => sq_nonneg _) (mem_univ b)).trans_eq
      (right_sum (right_herm S) (site_square S) _)

lemma block_derivative (P : PairSpectrum A S.V I) (Y : Matrix α α ℂ) (i j : I) (b : Fin N) :
    hn (adM (auxHom α _ Y) (P.P i * siteR S.V b * P.P j))^2 ≤
      4*(N*S.V.cT)*(∑ k, hn (adM (P.P k) (auxHom α _ Y))^2) := by
  have hz : adM (auxHom α (Fin d) Y) (siteR S.V b) = 0 :=
    sub_eq_zero.mpr (aux_site_comm _ _)
  have he (k : I) : hn (adM (auxHom α (Fin d) Y) (P.P k))^2 ≤
      ∑ k, hn (adM (P.P k) (auxHom α _ Y))^2 := by
    rw [ad_skew,hn_neg]
    exact single_le_sum (f:=fun k => hn (adM (P.P k) (auxHom α _ Y))^2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
  have hc : 0 ≤ N*S.V.cT := mul_nonneg (Nat.cast_nonneg _) S.cV_pos.le
  rw [ad_mul,ad_mul,hz,Matrix.mul_zero,add_zero,Matrix.mul_assoc (P.P i)]
  apply (hn_add_square _ _).trans
  have ht := (right_le P _ j).trans
    ((site_right b _).trans (mul_le_mul_of_nonneg_left (he i) hc))
  have hu := (left_le P _ i).trans
    ((site_left b _).trans (mul_le_mul_of_nonneg_left (he j) hc))
  linarith


theorem residual_derivative {C s : ℝ} (hs : C ≤ s) (hc : 0 ≤ C)
    (hgap : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C)
    {r : ℝ} (hr : 1 ≤ r) (hsep : GradientBound P (s/(2*r))) (Y : Matrix α α ℂ) (b : Fin N) :
    hn (adM (remainder A (spectralGate h 0) s b) (auxHom α _ Y))^2 ≤
      1152*((Fintype.card I:ℝ)^4*r^2)*C^2*(N*S.V.cT)*hn (adM (Xof A) (auxHom α _ Y))^2 := by
  let Z := auxHom α (Fin d) Y
  let U (i j : I) := (residualLabel P s i j:ℂ) • adM Z (P.P i * siteR S.V b * P.P j)
  let Q := ∑ k, hn (adM (P.P k) Z)^2
  have h₁ (i j : I) : hn (U i j)^2 ≤ (6*C*s)^2 * (4*(N*S.V.cT)*Q) := by
    unfold U
    rw [hn_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (residual_label hs hc hgap i j) 2)
      (block_derivative P Y i j b) (sq_nonneg _) (sq_nonneg _)
  have h₂ := hn_sum_uniform (fun i => ∑ j, U i j)
    (fun i => hn_sum_uniform (U i) (h₁ i))
  rw [ad_skew,hn_neg,residual_sum h]
  simp only [map_sum,map_smul]
  apply h₂.trans
  have h₃ : (s/(2*r))^2 * Q ≤ 2 * hn (adM (Xof A) Z)^2 :=
    hsep.projections Y
  have hr' := zero_lt_one.trans_le hr
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₃
  have hv := S.cV_pos
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 144*(Fintype.card I:ℝ)^4*C^2*(N*S.V.cT) by positivity)
  unfold Z at h₄
  convert h₄ using 1 <;> ring

end Casimir

end Kpz.ThermalRegister
