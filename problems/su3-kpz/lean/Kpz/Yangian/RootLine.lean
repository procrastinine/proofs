import Kpz.Yangian.Highest

/-!
# A necessary eigenline for every weighted root operator

Subtract the unweighted sum of lowering-raising pairs from the
operator of the highest-root grading. What remains is the highest
pair minus a positive sum. On the line obtained by lowering a
highest vector the positive sum vanishes. Commuting with the
grading therefore forces all the other Cartan operators to
preserve this line.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {v : One d} {θ : J} {g : J → ℝ}

/-- The sum of lowering-raising pairs over roots of grade zero. -/
def zeroGrade (R : RootBasis V I J) (g : J → ℝ) : One d :=
  ∑ i, if g i = 0 then R.block i else 0

theorem Grading.reduction (hg : R.Grading θ g) :
    R.K g = (∑ i, R.block i) + (R.block θ - R.zeroGrade g) := by
  classical
  have he (i : J) : (g i : ℂ) • R.block i = R.block i +
      ((if i = θ then R.block i else 0) - if g i = 0 then R.block i else 0) := by
    by_cases hi : i = θ
    · subst i
      norm_num [hg.two,two_smul]
    rcases hg.other i hi with h | h <;> simp [hi,h]
  simp only [RootBrackets.K, RootBrackets.weighted, zeroGrade, he, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma Highest.zeroGrade_lower (hv : R.Highest v) (hg : R.Grading θ g) :
    R.zeroGrade g * (R.F θ * v) = 0 := by
  rw [zeroGrade, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [RootBrackets.block, mul_assoc, hv.grade_zero hg hi, mul_zero]
  · exact zero_mul _

lemma zeroGrade_nonneg (R : RootBasis V I J) (g : J → ℝ) (X : One d) :
    0 ≤ (ntr (Xᴴ * (R.zeroGrade g * X))).re := by
  rw [zeroGrade, Finset.sum_mul, Finset.mul_sum, ntr_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · rw [RootBrackets.block, RootBrackets.F, mul_assoc (R.E i)ᴴ, ← mul_assoc,
      ← conjTranspose_mul]
    exact re_ntr_conjTranspose_mul_self_nonneg _
  · simp [ntr]

lemma norm_im (X : One d) : (ntr (Xᴴ * X)).im = 0 := by
  have hz := ntr_conjTranspose (Xᴴ * X)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def] at hz
  exact Complex.conj_eq_iff_im.mp hz.symm

lemma zeroGrade_kernel (R : RootBasis V I J) (g : J → ℝ) {X : One d} {c : ℂ}
    (hc : 0 < c.re) (he : R.zeroGrade g * X = -(c • X)) : X = 0 := by
  by_contra hx
  have h := R.zeroGrade_nonneg g X
  rw [he,mul_neg,mul_smul_comm,← neg_smul,ntr_smul,neg_mul,Complex.neg_re,Complex.mul_re,
    norm_im,mul_zero,sub_zero] at h
  exact (not_lt_of_ge h) (neg_lt_zero.mpr (mul_pos hc (re_ntr_conjTranspose_mul_self_pos X hx)))

lemma Highest.positive (hv : R.Highest v) (hV : V.cT ≠ 0) (hu : R.F θ * v ≠ 0) :
    ∃ c : ℂ, 0 < c.re ∧ R.E θ * (R.F θ * v) = c • v := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hv.diagonal hV θ)
  refine ⟨c,?_,hc.symm⟩
  have he := re_ntr_conjTranspose_mul_self_pos _ hu
  have hf : (R.F θ)ᴴ = R.E θ := conjTranspose_conjTranspose _
  rw [conjTranspose_mul,hf,mul_assoc,← hc,mul_smul_comm,ntr_smul,Complex.mul_re,norm_im,
    mul_zero,sub_zero] at he
  exact pos_of_mul_pos_left he (re_ntr_conjTranspose_mul_self_nonneg v)

lemma Grading.commute (hg : R.Grading θ g) (hV : V.cT ≠ 0) {u : J → ℝ}
    (hk : R.K g * R.K u = R.K u * R.K g) :
    (R.block θ - R.zeroGrade g) * R.K u = R.K u * (R.block θ - R.zeroGrade g) := by
  rw [hg.reduction, add_mul, mul_add, R.commute_sum hV (fun a => R.preserves a u)] at hk
  exact add_left_cancel hk

/-- The top eigenline is preserved by any weighted root operator that
commutes with the grading operator. -/
theorem Highest.eigenline (hv : R.Highest v) (hg : R.Grading θ g) (hV : V.cT ≠ 0)
    {u : J → ℝ} (hk : R.K g * R.K u = R.K u * R.K g) :
    R.K u * (R.F θ * v) ∈ ℂ ∙ (R.F θ * v) := by
  by_cases hu : R.F θ * v = 0
  · simp [hu]
  obtain ⟨c,hc,he⟩ := hv.positive hV hu
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (hv.return_line hg hV u)
  let U := R.F θ * v
  let W := R.K u * U
  have hzU : R.zeroGrade g * U = 0 := hv.zeroGrade_lower hg
  have heU : (R.block θ - R.zeroGrade g) * U = c • U := by
    rw [sub_mul,hzU,sub_zero,RootBrackets.block,mul_assoc]
    dsimp only [U]
    rw [he,mul_smul_comm]
  have heW : (R.block θ - R.zeroGrade g) * W = c • W := by
    dsimp only [W]
    rw [← mul_assoc,hg.commute hV hk,mul_assoc,heU,mul_smul_comm]
  have heP : R.block θ * W = z • U := by
    rw [RootBrackets.block,mul_assoc]
    dsimp only [W,U]
    rw [← hz,mul_smul_comm]
  rw [sub_mul,heP] at heW
  have hh : R.zeroGrade g * W = 0 := by
    apply R.zeroGrade_kernel g hc
    conv_lhs => rw [show R.zeroGrade g * W = z • U - c • W by rw [← heW]; abel]
    rw [mul_sub,mul_smul_comm,mul_smul_comm,hzU,smul_zero,zero_sub]
  rw [hh,sub_zero] at heW
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c⁻¹ * z, ?_⟩
  change (c⁻¹ * z) • U = W
  rw [← smul_smul, heW, inv_smul_smul₀]
  intro hz'
  rw [hz'] at hc
  simp at hc

/-- For a passing bond all Cartan combinations share the line obtained
by highest-root lowering of a highest vector. -/
theorem Highest.test_line (hv : R.Highest v) {w : I → ℝ} (hg : R.Grading θ (R.values w))
    {h : Two d} (hi : Invariant V h) (hh : hᴴ = h) (hV : V.cT ≠ 0)
    {σ : ℝ} {y : Fin N → ℝ} (hy : y ≠ 0) (hσ : σ ≠ 0)
    (ht : Test V h σ (V.act y)) (u : I → ℝ) :
    R.K (R.values u) * (R.F θ * v) ∈ ℂ ∙ (R.F θ * v) :=
  hv.eigenline hg hV (R.commuting_root_operators hi hh hV hy hσ ht w u)

end Kpz.Yangian.RootBasis
