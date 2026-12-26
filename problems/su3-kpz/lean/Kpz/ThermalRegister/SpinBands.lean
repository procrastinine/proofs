import Kpz.ThermalRegister.SpinDerivative

/-!
# Three bands of the adjoint spectrum

When the two outer bands separately have constant split Casimir,
squaring it is Lipschitz across the spectrum with constant
s plus twice the band radius. A transition from one outer band to
the other has a uniform strict gain.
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

variable {β I : Type} [Fintype β] [DecidableEq β] [Fintype I]
  {B : Rep S.𝔤 β} (P : PairSpectrum A B I)

def band (g : I → ℤ) (j : ℤ) : PairM α β :=
  P.op (fun i => if g i = j then 1 else 0)

lemma band_star (g : I → ℤ) (j : ℤ) : (band P g j)ᴴ = band P g j := by
  simp only [band,P.op_star,apply_ite star,star_one,star_zero]

lemma band_idem (g : I → ℤ) (j : ℤ) : band P g j * band P g j = band P g j := by
  rw [band,P.op_mul]
  apply congrArg P.op
  funext i
  split_ifs <;> simp

lemma band_left (g : I → ℤ) (j : ℤ) (i : I) :
    P.P i * band P g j = if g i = j then P.P i else 0 := by
  simp only [band,P.op_left,ite_smul,one_smul,zero_smul]

lemma band_right (g : I → ℤ) (j : ℤ) (i : I) :
    band P g j * P.P i = if g i = j then P.P i else 0 := by
  simp only [band,P.op_right,ite_smul,one_smul,zero_smul]

lemma band_norm (g : I → ℤ) (l r : ℤ) (U : PairM α β) :
    hn (band P g l * U * band P g r)^2 =
      ∑ i, ∑ j, if g i = l ∧ g j = r then hn (P.P i * U * P.P j)^2 else 0 := by
  rw [← sum_blocks P]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,band_left,Matrix.mul_assoc _ (band P g r),
    band_right]
  by_cases hi : g i = l <;> by_cases hj : g j = r <;> simp [hi,hj,hn]

lemma square_block (Y : PairM α β) (i j : I) :
    P.P i * adM (pairX A B * pairX A B) Y * P.P j =
      (((P.x i)^2-(P.x j)^2:ℝ):ℂ) • (P.P i * Y * P.P j) := by
  have hl : P.P i * (pairX A B * pairX A B) = (((P.x i)^2:ℝ):ℂ) • P.P i := by
    rw [← Matrix.mul_assoc,P.eig_left,smul_mul_assoc,P.eig_left,smul_smul,
      Complex.ofReal_pow,sq]
  have hr : pairX A B * pairX A B * P.P j = (((P.x j)^2:ℝ):ℂ) • P.P j := by
    rw [Matrix.mul_assoc,P.eig,mul_smul_comm,P.eig,smul_smul,Complex.ofReal_pow,sq]
  rw [ad_apply,sandwich_comm hl hr,Complex.ofReal_sub]

lemma square_energy (Y : PairM α β) :
    hn (adM (pairX A B * pairX A B) Y)^2 =
      ∑ i, ∑ j, ((P.x i)^2-(P.x j)^2)^2 * hn (P.P i * Y * P.P j)^2 := by
  rw [← sum_blocks P]
  simp only [square_block,hn_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

/-- The interaction and its square contribute independently to the energy when their
coefficients differ by a factor `i`. -/
lemma mixed_energy (P : PairSpectrum A B I) (a b : ℝ) (Y : PairM α β) :
    hn ((a:ℂ) • adM (pairX A B * pairX A B) Y - ((b:ℂ)*Complex.I) • adM (pairX A B) Y)^2 =
      a^2 * hn (adM (pairX A B * pairX A B) Y)^2 + b^2 * hn (adM (pairX A B) Y)^2 := by
  rw [square_energy P,x_energy P,← sum_blocks P]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hc : ‖(a:ℂ)*(((P.x i)^2-(P.x j)^2:ℝ):ℂ) - (b:ℂ)*Complex.I*((P.x i-P.x j:ℝ):ℂ)‖^2 =
      a^2*((P.x i)^2-(P.x j)^2)^2 + b^2*(P.x i-P.x j)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [← Complex.ofReal_mul,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  rw [mul_sub,sub_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,square_block,
    x_block,smul_smul,smul_smul,← sub_smul,hn_smul,mul_pow,hc]
  ring

variable {s D : ℝ} (g : I → ℤ)
  (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1)
  (h₁ : ∀ i j, g i = g j → g i ≠ 0 → P.x i = P.x j)
  (h₂ : ∀ j, |P.x j - (g j:ℝ)*s| ≤ D)
  (hd : 0 ≤ D) (hs : 4*D ≤ s)

include hd hs h₀ h₁ h₂

lemma band_square (i j : I) :
    ((P.x i)^2-(P.x j)^2)^2 + (if g i = 1 ∧ g j = -1 then s^4 else 0) ≤
      (s+2*D)^2 * (P.x i - P.x j)^2 := by
  have hx := abs_le.mp (h₂ i)
  have hy := abs_le.mp (h₂ j)
  rw [sq_sub_sq,mul_pow]
  by_cases hij : g i = 1 ∧ g j = -1
  · rw [ite_eq_left hij]
    rw [hij.1,Int.cast_one] at hx
    rw [hij.2,Int.cast_neg,Int.cast_one] at hy
    have ht : (P.x i + P.x j)^2 ≤ (2*D)^2 := by
      rw [← sq_abs (P.x i+P.x j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    have hv : s^2 ≤ (P.x i-P.x j)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hw : s^2 + (2*D)^2 ≤ (s+2*D)^2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_right (add_le_add_left ht (s^2)) (sq_nonneg (P.x i-P.x j))
    have hc := mul_le_mul_of_nonneg_right hw (sq_nonneg (P.x i-P.x j))
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg s)]
  rw [ite_eq_right hij,add_zero]
  by_cases he : P.x i = P.x j
  · simp [he]
  have h₃ : -1 ≤ g i+g j ∧ g i+g j ≤ 1 := by
    have ha := h₀ i
    have hb := h₀ j
    have hc : g i ≠ g j ∨ g i = 0 := or_iff_not_imp_left.mpr
      fun hh => by_contra fun h => he (h₁ i j (not_not.mp hh) h)
    omega
  have h₄ : (-1:ℝ) ≤ (g i:ℝ)+g j ∧ (g i:ℝ)+g j ≤ 1 := by exact_mod_cast h₃
  have hh : |P.x i+P.x j| ≤ s+2*D := by
    have ha := mul_le_mul_of_nonneg_right h₄.1 (show 0 ≤ s by linarith)
    have hb := mul_le_mul_of_nonneg_right h₄.2 (show 0 ≤ s by linarith)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← sq_abs (P.x i + P.x j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh _) (sq_nonneg _)


theorem band_comparison (Y : PairM α β) :
    hn (adM (pairX A B * pairX A B) Y)^2 +
      s^4 * hn (band P g 1 * Y * band P g (-1))^2 ≤
      (s+2*D)^2 * hn (adM (pairX A B) Y)^2 := by
  rw [square_energy P,band_norm,x_energy P]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have ht := mul_le_mul_of_nonneg_right (band_square P g h₀ h₁ h₂ hd hs i j)
    (sq_nonneg (hn (P.P i * Y * P.P j)))
  simp only [add_mul,mul_assoc,ite_mul,mul_ite,mul_zero,zero_mul] at ht ⊢
  exact ht

end Casimir

end Kpz.ThermalRegister
