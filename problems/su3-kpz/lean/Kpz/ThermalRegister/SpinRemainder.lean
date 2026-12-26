import Kpz.ThermalRegister.SpinLoss

/-!
# A controlled polynomial approximation to the site spin

After multiplication by the squared width, the leading terms in the
difference between outgoing and incoming site spins are a double
commutator and, away from zero rapidity, a single commutator with the
split Casimir. The residual has a finite block expression whose coefficients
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

/-- The moved spin minus its quadratic approximation in the split Casimir. -/
def remainder (A : Rep S.𝔤 α) (R : Gate α d) (s u : ℝ) (b : Fin N) :=
  ((s^2:ℝ):ℂ) • (moved R S.V b - siteR S.V b) + ((2*angle s u:ℝ):ℂ) • physicalSquare A b -
    (((4*u*angle s u:ℝ):ℂ)*Complex.I) • adM (Xof A) (siteR S.V b)

open scoped Classical in
def residualLabel (P : PairSpectrum A S.V I) (s u : ℝ) (i j : I) : ℂ :=
  if P.graph.Adj i j then phaseDefect s u (P.x i-P.x j) else 0

lemma physical_block (P : PairSpectrum A S.V I) (i j : I) (b : Fin N) :
    P.P i * physicalSquare A b * P.P j =
      (((P.x i-P.x j)^2:ℝ):ℂ) • (P.P i * siteR S.V b * P.P j) := by
  change P.P i * adM (pairX A S.V) (adM (pairX A S.V) (siteR S.V b)) * P.P j = _
  rw [x_block,x_block,smul_smul,Complex.ofReal_pow,sq]

lemma linear_block (P : PairSpectrum A S.V I) (i j : I) (b : Fin N) :
    P.P i * adM (Xof A) (siteR S.V b) * P.P j =
      ((P.x i-P.x j:ℝ):ℂ) • (P.P i * siteR S.V b * P.P j) :=
  x_block P _ i j

lemma residual_block {s : ℝ} (hs : 0 < s) (u : ℝ) (b : Fin N) (i j : I) :
    P.P i * remainder A (spectralGate h u) s u b * P.P j =
      residualLabel P s u i j • (P.P i * siteR S.V b * P.P j) := by
  classical
  rw [remainder,mul_sub,mul_add,sub_mul,add_mul,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,moved_shift,physical_block,linear_block,
    smul_smul,smul_smul,smul_smul,← add_smul,← sub_smul,residualLabel]
  by_cases hij : i = j
  · subst i
    rw [mul_comm (z u j),h.unit,ite_eq_right (P.graph.loopless.irrefl _)]
    simp
  by_cases hb : P.P i * siteR S.V b * P.P j = 0
  · rw [hb,smul_zero,smul_zero]
  have he := site_edge P i j hij b hb
  rw [ite_eq_left he,label_ratio h u he,phase_quadratic hs (sub_ne_zero.mpr (h.gaps he)) u]

theorem residual_sum {s : ℝ} (hs : 0 < s) (u : ℝ) (b : Fin N) :
    remainder A (spectralGate h u) s u b =
      ∑ i, ∑ j, residualLabel P s u i j • (P.P i * siteR S.V b * P.P j) := by
  simp_rw [← residual_block h hs u]
  simp only [← Finset.mul_sum,← Finset.sum_mul,P.complete,Matrix.mul_one,Matrix.one_mul]

theorem residual_label {C s : ℝ} (hs : C ≤ s) (hc : 0 ≤ C)
    (hgap : ∀ ⦃i j⦄, P.graph.Adj i j → abs (|P.x i-P.x j| - s) ≤ C)
    (u : ℝ) (i j : I) : ‖residualLabel P s u i j‖ ≤ 6*C*s := by
  classical
  have hs₀ := hc.trans hs
  unfold residualLabel
  split_ifs with he
  · have ha := hgap he
    apply (defect_bound s u _).trans
    rw [← sq_abs (P.x i-P.x j),sq_sub_sq,abs_mul,abs_of_nonneg
      (add_nonneg (abs_nonneg _) hs₀)]
    have ht : |P.x i-P.x j| + s ≤ 3*s := by linarith [(le_abs_self _).trans ha]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ht ha (abs_nonneg _) (by positivity))
      (by norm_num)).trans_eq ?_
    ring
  rw [norm_zero]
  positivity

end Casimir

end Kpz.ThermalRegister
