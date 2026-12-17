import Kpz.Yangian.RootCasimir

/-!
# Lowering a highest vector along the highest root

A matrix v represents a family of columns of the same highest
weight. A single vector can be put in any one column with the
others zero. After lowering v by Fθ, every weighted root operator
has an expansion in ordered pairs of lowerings and the vector
Fθ v. Acting with Eθ again returns a multiple of v.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {v : One d} {θ : J} {g : J → ℝ}

/-- A highest vector and its Cartan eigenline. -/
structure Highest (R : RootBasis V I J) (v : One d) : Prop where
  annihilated : ∀ i, R.E i * v = 0
  eigen : ∀ a, R.H a * v ∈ ℂ ∙ v

/-- A highest-root grading has one positive root of grade two.
The remaining positive roots have grades zero and one. -/
structure Grading (R : RootBasis V I J) (θ : J) (g : J → ℝ) : Prop where
  add : R.Weight g
  two : g θ = 2
  other : ∀ i, i ≠ θ → g i = 0 ∨ g i = 1

lemma no_self (R : RootBasis V I J) (i j : J) : R.N i j i = 0 := by
  by_contra he
  obtain ⟨a,ha⟩ := R.nonzero j
  have h := R.additive a i j i he
  exact ha (by linarith)

lemma Grading.bound (hg : R.Grading θ g) (i : J) : 0 ≤ g i ∧ g i ≤ 2 := by
  by_cases hi : i = θ
  · rw [hi,hg.two]
    norm_num
  rcases hg.other i hi with h | h <;> rw [h] <;> norm_num

lemma Grading.high (hg : R.Grading θ g) (i j : J) : R.N θ i j = 0 := by
  by_cases hj : j = θ
  · rw [hj,R.no_self]
  by_contra he
  have ha := hg.add θ i j he
  rcases hg.other j hj with h | h <;> linarith [(hg.bound i).1, hg.two]

lemma Grading.split (hg : R.Grading θ g) {i j : J} (hij : R.N i j θ ≠ 0) :
    g i = 1 ∧ g j = 1 := by
  have hi : i ≠ θ := fun e => hij (e ▸ hg.high j θ)
  have hj : j ≠ θ := by
    rintro rfl
    rw [R.anti, hg.high, neg_zero] at hij
    contradiction
  have he := hg.add i j θ hij
  rcases hg.other i hi with hi | hi <;> rcases hg.other j hj with hj | hj <;>
    constructor <;> linarith [hg.two]

lemma Highest.diagonal (hv : R.Highest v) (hV : V.cT ≠ 0) (i : J) :
    R.E i * (R.F i * v) ∈ ℂ ∙ v := by
  obtain ⟨z,hz⟩ := R.coroot hV i
  have he : R.E i * (R.F i * v) = adM (R.E i) (R.F i) * v := by
    rw [ad_apply, sub_mul, mul_assoc, mul_assoc, hv.annihilated, mul_zero, sub_zero]
  rw [he, hz, Finset.sum_mul]
  exact Submodule.sum_mem _ fun a _ => by
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hv.eigen a)

/-- One raising after one lowering. -/
lemma Highest.offDiagonal (hv : R.Highest v) {i j : J} (hij : i ≠ j) :
    R.E i * (R.F j * v) = -∑ k, (R.N i k j : ℂ) • (R.F k * v) := by
  have he : R.E i * (R.F j * v) = -(adM (R.F j) (R.E i) * v) := by
    rw [ad_apply, sub_mul, mul_assoc, mul_assoc, hv.annihilated, mul_zero,
      zero_sub, neg_neg]
  rw [he, RootBrackets.F, R.mixed j i hij.symm]
  simp only [Finset.sum_mul, add_mul, smul_mul_assoc, hv.annihilated, smul_zero,
    zero_add, RootBrackets.F]

lemma Highest.below (hv : R.Highest v) (hg : R.Grading θ g) {i : J} (hi : i ≠ θ) :
    R.E θ * (R.F i * v) = 0 := by
  rw [hv.offDiagonal hi.symm]
  simp only [hg.high, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, neg_zero]

lemma Highest.grade_zero (hv : R.Highest v) (hg : R.Grading θ g) {i : J} (hi : g i = 0) :
    R.E i * (R.F θ * v) = 0 := by
  have hne : i ≠ θ := fun h => by rw [h,hg.two] at hi; norm_num at hi
  have hz (j : J) : R.N i j θ = 0 := by
    by_contra h
    linarith [(hg.split h).1]
  rw [hv.offDiagonal hne]
  simp only [hz, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, neg_zero]

/-- Ordered form of the splitting formula, with each orientation
appearing once. -/
theorem Highest.splitting (hv : R.Highest v) {c : ℂ}
    (hc : R.E θ * (R.F θ * v) = c • v) (u : J → ℝ) :
    R.K u * (R.F θ * v) = ((u θ : ℂ) * c) • (R.F θ * v) -
      ∑ i, ∑ j, ((u i : ℂ) * R.N i j θ) • (R.F i * (R.F j * v)) := by
  classical
  have he (i : J) :
      (u i : ℂ) • (R.block i * (R.F θ * v)) =
        (if i = θ then ((u θ : ℂ) * c) • (R.F θ * v) else 0) -
        ∑ j, ((u i : ℂ) * R.N i j θ) • (R.F i * (R.F j * v)) := by
    rw [RootBrackets.block, mul_assoc]
    by_cases hi : i = θ
    · subst i
      simp only [hc, mul_smul_comm, smul_smul, R.no_self, Complex.ofReal_zero, mul_zero,
        zero_smul, Finset.sum_const_zero, sub_zero, ↓reduceIte]
    rw [ite_eq_right hi, hv.offDiagonal hi, mul_neg, smul_neg, zero_sub]
    simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  simp only [RootBrackets.K, RootBrackets.weighted, Finset.sum_mul, smul_mul_assoc, he,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma no_difference {i j k : J} (hij : R.N i j θ ≠ 0) (hik : R.N i k θ ≠ 0)
    (l : J) : R.N k l j = 0 := by
  obtain ⟨a,ha⟩ := R.nonzero l
  by_contra he
  apply ha
  linarith [R.additive a i j θ hij, R.additive a i k θ hik, R.additive a k l j he]

lemma Highest.two_lower (hv : R.Highest v) (hg : R.Grading θ g) (hV : V.cT ≠ 0)
    {i j : J} (hij : R.N i j θ ≠ 0) :
    R.E θ * (R.F i * (R.F j * v)) ∈ ℂ ∙ v := by
  have hi : i ≠ θ := fun he => by
    have := (hg.split hij).1
    rw [he,hg.two] at this
    norm_num at this
  have hj : j ≠ θ := fun he => by
    have := (hg.split hij).2
    rw [he,hg.two] at this
    norm_num at this
  have hm : adM (R.F i) (R.E θ) = ∑ k, (R.N i k θ : ℂ) • R.E k := by
    rw [RootBrackets.F, R.mixed i θ hi]
    simp only [hg.high, Complex.ofReal_zero, zero_smul, add_zero]
  have he : R.E θ * (R.F i * (R.F j * v)) =
      -(adM (R.F i) (R.E θ) * (R.F j * v)) := by
    rw [ad_apply, sub_mul, mul_assoc, mul_assoc, hv.below hg hj, mul_zero, zero_sub, neg_neg]
  rw [he,hm,Finset.sum_mul]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [smul_mul_assoc]
  by_cases hk : R.N i k θ = 0
  · rw [hk,Complex.ofReal_zero,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  by_cases hkj : k = j
  · rw [hkj]
    exact hv.diagonal hV j
  rw [hv.offDiagonal hkj]
  simp only [no_difference hij hk, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, neg_zero]
  exact Submodule.zero_mem _

theorem Highest.return_line (hv : R.Highest v) (hg : R.Grading θ g) (hV : V.cT ≠ 0)
    (u : J → ℝ) : R.E θ * (R.K u * (R.F θ * v)) ∈ ℂ ∙ v := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hv.diagonal hV θ)
  rw [hv.splitting hc.symm, mul_sub, mul_smul_comm]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ (hv.diagonal hV θ)
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_smul_comm]
  by_cases hij : R.N i j θ = 0
  · rw [hij, Complex.ofReal_zero, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (hv.two_lower hg hV hij)

end Kpz.Yangian.RootBasis
