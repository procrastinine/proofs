module

public import Mbl.LateTime.Pauli
public import Mbl.LateTime.Uncertainty

/-!
# A site variance estimate for arbitrary Ising interactions

Only the largest change of diagonal energy under one spin flip enters
the estimate. There is no assumption on the order, range or sign of
the diagonal interactions, or on the strengths of the other transverse
fields.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Memory.Ising

variable {I : Type*} [DecidableEq I] [Fintype I]
    {H U : Matrix (Bits I) (Bits I) ℂ} {E : Bits I → ℝ} {D : Bits I → ℝ} {V : I → ℝ}
    {g L : ℝ} {i : I}

/-- The spin rotation generator without its imaginary factor. -/
def generator (i : I) := siteX i * siteZ i

/-- Effect of the diagonal energy on a spin rotation. -/
def flipTerm (D : Bits I → ℝ) (i : I) :=
  generator i * realDiag D - realDiag D * generator i

/-- An upper bound on half the cost of flipping one spin. -/
def FlipBound (D : Bits I → ℝ) (i : I) (L : ℝ) : Prop :=
  ∀ x, |D (flip i x) - D x| ≤ 2*L

lemma generator_skew (i : I) : star (generator i) = -(generator i) := by
  rw [generator, star_mul, (siteZ_hermitian i).star_eq, (siteX_hermitian i).star_eq, siteZ_siteX]

lemma flipTerm_hermitian (D : Bits I → ℝ) (i : I) : (flipTerm D i).IsHermitian := by
  change star (flipTerm D i) = _
  rw [flipTerm, star_sub, star_mul, star_mul, generator_skew, (realDiag_hermitian D).star_eq,
    Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]

theorem flipTerm_apply (D : Bits I → ℝ) (i : I) (x y : Bits I) :
    flipTerm D i x y =
      if flip i x = y then (spin i y : ℂ) * ((D y - D x : ℝ) : ℂ) else 0 := by
  rw [flipTerm, Matrix.sub_apply, realDiag, mul_diagonal, diagonal_mul, generator,
    siteZ, realDiag, mul_diagonal, siteX, of_apply]
  split
  · push_cast
    ring
  · simp

theorem flipTerm_odd (D : Bits I → ℝ) (i : I) :
    siteZ i * flipTerm D i = -(flipTerm D i * siteZ i) := by
  ext x y
  rw [siteZ, realDiag, diagonal_mul, Matrix.neg_apply, mul_diagonal, flipTerm_apply]
  by_cases h : flip i x = y
  · subst y
    rw [ite_eq_left rfl, spin_flip]
    push_cast
    ring
  · simp [h]

theorem FlipBound.norm (h : FlipBound D i L) : ‖flipTerm D i‖ ≤ 2*L := by
  have hn := (abs_nonneg _).trans (h (fun _ => false))
  refine Rows.opNorm ?_ hn (flipTerm_hermitian D i)
  intro x
  rw [sum_eq_single_of_mem (flip i x) (mem_univ _)]
  · rw [flipTerm_apply, ite_eq_left rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_spin, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact h x
  · intro y _ hy
    rw [flipTerm_apply, ite_eq_right hy.symm, norm_zero]

lemma generator_other {j : I} (h : i ≠ j) :
    Commute (generator i) (siteX j) :=
  (siteX_commute i j).mul_left (siteZ_commute_siteX h)

lemma generator_drive (i : I) :
    siteX i * generator i - generator i * siteX i = (2 : ℂ) • siteZ i := by
  rw [generator, ← Matrix.mul_assoc, Matrix.mul_assoc (siteX i) (siteZ i), siteZ_siteX,
    Matrix.mul_neg, ← Matrix.mul_assoc, siteX_sq, one_mul, sub_neg_eq_add, two_smul]

theorem field_generator (V : I → ℝ) (i : I) :
    field V * generator i - generator i * field V = ((2 * V i : ℝ) : ℂ) • siteZ i := by
  rw [field,Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, generator_drive, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm]
  · intro j _ hj
    rw [Matrix.smul_mul, Matrix.mul_smul, (generator_other hj.symm).eq, sub_self]

theorem ising_generator (D : Bits I → ℝ) (V : I → ℝ) (i : I) :
    hamiltonian D V * generator i - generator i * hamiltonian D V =
      ((2 * V i : ℝ) : ℂ) • siteZ i - flipTerm D i := by
  rw [hamiltonian, Matrix.add_mul, Matrix.mul_add, ← field_generator, flipTerm]
  abel

/-- Sharp lower bound as a function of the transverse field and the
largest longitudinal field. -/
def spinVariance (g L : ℝ) := g^2 / (g^2 + L^2)

lemma spinVariance_nonneg (g L : ℝ) : 0 ≤ spinVariance g L := by
  unfold spinVariance; positivity

theorem flip_variance (hU : U ∈ unitary (Matrix (Bits I) (Bits I) ℂ))
    (hE : coords U H = realDiag E) (hD : FlipBound D i L)
    (hc : H * generator i - generator i * H =
      ((2 * g : ℝ) : ℂ) • siteZ i - flipTerm D i) (a : Bits I) :
    spinVariance g L ≤ variance (coords U (siteZ i)) a := by
  have hh := stationary_variance hU hE (siteZ_hermitian i) (siteZ_sq i)
    (flipTerm_hermitian D i) hD.norm (flipTerm_odd D i) hc a
  rw [mul_pow, mul_pow, ← mul_add, mul_div_mul_left _ _ (by norm_num : (2:ℝ)^2 ≠ 0)] at hh
  exact hh

theorem ising_variance (hU : U ∈ unitary (Matrix (Bits I) (Bits I) ℂ))
    (hE : coords U (hamiltonian D V) = realDiag E) (hD : FlipBound D i L) (a : Bits I) :
    spinVariance (V i) L ≤ variance (coords U (siteZ i)) a :=
  flip_variance hU hE hD (ising_generator D V i) a

theorem ising_zz {j : I} {K : ℝ} (hU : U ∈ unitary (Matrix (Bits I) (Bits I) ℂ))
    (hE : coords U (hamiltonian D V) = realDiag E) (h : Nonresonant E)
    (hi : FlipBound D i L) (hj : FlipBound D j K) :
    ∃ R, HasMean (fun t => hsSq (orbit (hamiltonian D V) (siteZ i) t * siteZ j -
      siteZ j * orbit (hamiltonian D V) (siteZ i) t)) R ∧
      2 * (spinVariance (V i) L * spinVariance (V j) K) ≤ R := by
  refine ⟨_,commutator_trace hU hE h (siteZ_hermitian i) (siteZ_hermitian j),
    trace_lower_uniform hU (siteZ_hermitian i) (siteZ_hermitian j) ?_⟩
  intro a
  exact mul_le_mul (ising_variance hU hE hi a) (ising_variance hU hE hj a)
    (spinVariance_nonneg _ _) ((spinVariance_nonneg _ _).trans (ising_variance hU hE hi a))

end Mbl.LateTime
