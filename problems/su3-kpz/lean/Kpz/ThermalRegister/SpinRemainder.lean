import Kpz.ThermalRegister.SpinLoss

/-!
# A controlled polynomial approximation to the site spin

After multiplication by the squared width, the leading term in the
difference between outgoing and incoming site spins is a double
commutator. The residual has a finite block expression whose coefficients
grow at most linearly in the width.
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

def physicalSquare (A : Rep S.𝔤 α) (b : Fin N) :=
  adM (Xof A) (adM (Xof A) (siteR S.V b))

def remainder (A : Rep S.𝔤 α) (R : Gate α d) (s : ℝ) (b : Fin N) :=
  ((s^2:ℝ):ℂ) • (moved R S.V b - siteR S.V b) + (2:ℂ) • physicalSquare A b

open scoped Classical in
def residualLabel (P : PairSpectrum A S.V I) (s : ℝ) (i j : I) : ℝ :=
  if P.graph.Adj i j then 2*((P.x i-P.x j)^2 - s^2) else 0

lemma physical_block (P : PairSpectrum A S.V I) (i j : I) (b : Fin N) :
    P.P i * physicalSquare A b * P.P j =
      (((P.x i-P.x j)^2:ℝ):ℂ) • (P.P i * siteR S.V b * P.P j) := by
  change P.P i * adM (pairX A S.V) (adM (pairX A S.V) (siteR S.V b)) * P.P j = _
  rw [x_block,x_block,smul_smul,Complex.ofReal_pow,sq]

lemma residual_block (s : ℝ) (b : Fin N) (i j : I) :
    P.P i * remainder A (spectralGate h 0) s b * P.P j =
      (residualLabel P s i j : ℂ) • (P.P i * siteR S.V b * P.P j) := by
  classical
  simp only [remainder,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,
    physical_block,residualLabel]
  by_cases hij : i = j
  · subst i
    rw [moved_block,mul_comm (z 0 j),h.unit,one_smul,sub_self,smul_zero,zero_add,
      sub_self,zero_pow two_ne_zero,Complex.ofReal_zero,zero_smul,smul_zero,
      ite_eq_right (P.graph.loopless.irrefl _),Complex.ofReal_zero,zero_smul]
  rw [moved_off h b i j hij]
  by_cases hb : P.P i * siteR S.V b * P.P j = 0
  · simp [hb]
  rw [ite_eq_left (site_edge P i j hij b hb)]
  push_cast
  module

theorem residual_sum (s : ℝ) (b : Fin N) :
    remainder A (spectralGate h 0) s b =
      ∑ i, ∑ j, (residualLabel P s i j : ℂ) • (P.P i * siteR S.V b * P.P j) := by
  simp_rw [← residual_block h]
  simp only [← Finset.mul_sum,← Finset.sum_mul,P.complete,Matrix.mul_one,Matrix.one_mul]

theorem residual_label {C s : ℝ} (hs : C ≤ s) (hc : 0 ≤ C)
    (hgap : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C)
    (i j : I) : |residualLabel P s i j| ≤ 6*C*s := by
  classical
  have hs₀ := hc.trans hs
  unfold residualLabel
  split_ifs with he
  · have ha := hgap he
    rw [← sq_abs (P.x i-P.x j),sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg
      (add_nonneg (abs_nonneg _) hs₀)]
    have ht : |P.x i-P.x j| + s ≤ 3*s := by linarith [(le_abs_self _).trans ha]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ht ha (abs_nonneg _) (by positivity))
      (abs_nonneg _)).trans_eq ?_
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  rw [abs_zero]
  positivity

end Casimir

end Kpz.ThermalRegister
