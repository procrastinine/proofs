module

public import Mbl.LateTime.SectorSupport

/-!
# Which phase monomials have the same average on every coset?

The averaged character of a phase difference vanishes unless the
coefficients are constant around every cycle. For two transitions of
an observable with separated singleton sectors this leaves exactly
the zero character, just as for fully independent phases.
-/

@[expose] public section
noncomputable section

open UnitAddTorus MeasureTheory Finset Matrix

namespace Mbl.LateTime

variable {ι κ : Type*} [Fintype ι] {p : Equiv.Perm ι}

lemma character_difference_eq (p : Equiv.Perm ι) (c : ι → ℤ) (u : UnitAddTorus ι) :
    mFourier c (differences p u) = mFourier (c - c ∘ p.symm) u := by
  rw [differences, sub_eq_add_neg, character_add, sub_eq_add_neg, mFourier_add]
  congr 1
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, Function.comp_apply]
  exact Fintype.prod_equiv p _ _ fun i => by
    simp only [Equiv.symm_apply_apply, fourier_apply, neg_smul, zsmul_neg]

structure SameHaarMean (p : Equiv.Perm ι) (f : UnitAddTorus ι → ℂ) : Prop where
  continuous : Continuous f
  average : ∀ x, (∫ u, f (x + differences p u) ∂haar ι) = ∫ u, f u ∂haar ι

namespace SameHaarMean

variable {f g : UnitAddTorus ι → ℂ}

lemma integrable (hf : SameHaarMean p f) : Integrable f (haar ι) :=
  hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma shift_integrable (hf : SameHaarMean p f) (x : UnitAddTorus ι) :
    Integrable (fun u => f (x + differences p u)) (haar ι) :=
  (hf.continuous.comp (continuous_const.add (differences_continuous p))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma const (z : ℂ) : SameHaarMean p (fun _ => z) := ⟨continuous_const,fun _ => rfl⟩

lemma sub (hf : SameHaarMean p f) (hg : SameHaarMean p g) :
    SameHaarMean p (fun x => f x - g x) := by
  refine ⟨hf.continuous.sub hg.continuous, fun x => ?_⟩
  rw [integral_sub (hf.shift_integrable x) (hg.shift_integrable x),
    integral_sub hf.integrable hg.integrable, hf.average, hg.average]

lemma adjoint (hf : SameHaarMean p f) : SameHaarMean p (fun x => star (f x)) := by
  refine ⟨hf.continuous.star, fun x => ?_⟩
  simp only [Complex.star_def, integral_conj, hf.average]

lemma mul_const (hf : SameHaarMean p f) (z : ℂ) :
    SameHaarMean p (fun x => f x * z) := by
  refine ⟨hf.continuous.mul continuous_const, fun x => ?_⟩
  rw [integral_mul_const, integral_mul_const, hf.average]

lemma const_mul (hf : SameHaarMean p f) (z : ℂ) :
    SameHaarMean p (fun x => z * f x) := by
  simpa only [mul_comm _ z] using hf.mul_const z

lemma sum {α : Type*} {F : α → UnitAddTorus ι → ℂ}
    (K : Finset α) (h : ∀ i, SameHaarMean p (F i)) :
    SameHaarMean p (fun x => ∑ i ∈ K, F i x) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).continuous, fun x => ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).shift_integrable x),
    integral_finsetSum _ (fun i _ => (h i).integrable)]
  exact sum_congr rfl fun i _ => (h i).average x

lemma real (hf : SameHaarMean p f) (x : UnitAddTorus ι) :
    cosetMean p (fun u => (f u).re) x = ∫ u, (f u).re ∂haar ι := by
  change (∫ u, Complex.reCLM (f (x + differences p u)) ∂haar ι) =
    ∫ u, Complex.reCLM (f u) ∂haar ι
  rw [Complex.reCLM.integral_comp_comm (hf.shift_integrable x),
    Complex.reCLM.integral_comp_comm hf.integrable, hf.average]

lemma character (c : ι → ℤ) (h : (∀ i, c (p i) = c i) → c = 0) :
    SameHaarMean p (mFourier c) := by
  classical
  by_cases hc : c = 0
  · subst c
    rw [mFourier_zero]
    exact const 1
  have hn : c - c ∘ p.symm ≠ 0 := by
    intro he
    have hv := sub_eq_zero.mp he
    apply hc
    apply h
    intro i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using! congrFun hv (p i)
  refine ⟨(mFourier c).continuous, fun x => ?_⟩
  simp_rw [character_add, character_difference_eq, integral_const_mul, character_haar,
    ite_eq_right hn, ite_eq_right hc, mul_zero]

variable [DecidableEq ι] {s : ι → κ} {A : Matrix ι ι ℂ}

lemma two_entries (hc : ∀ c : ι → ℤ, (∀ i, c (p i) = c i) →
      ∀ i j, s i = s j → c i = c j)
    (hs : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    (ha : SeparatedSingletons s A) (i j k l : ι) :
    SameHaarMean p (fun x => star (phaseConjugate A x i j) * phaseConjugate A x k l) := by
  by_cases hij : A i j = 0
  · simp only [phaseConjugate_entry, hij, mul_zero, zero_mul, star_zero]
    exact const 0
  by_cases hkl : A k l = 0
  · simp only [phaseConjugate_entry, hkl, mul_zero, zero_mul]
    exact const 0
  have hh := character (p := p) (pairCoefficient i j l k)
    (fun h => ha.cancel hs (Or.inr (Or.inl hij)) (Or.inr (Or.inr hkl)) (hc _ h))
  have he (x) : star (phaseConjugate A x i j) * phaseConjugate A x k l =
      mFourier (pairCoefficient i j l k) x * (star (A i j) * A k l) := by
    simp only [pairCoefficient, phaseConjugate_entry, star_mul, star_star, sub_eq_add_neg,
      mFourier_add, mFourier_neg, mFourier_single, phaseValue, starRingEnd_apply]
    ring
  simp_rw [he]
  exact hh.mul_const _

end SameHaarMean

end Mbl.LateTime
