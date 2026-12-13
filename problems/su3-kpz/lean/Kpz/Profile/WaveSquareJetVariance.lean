module

public import Kpz.Profile.WaveSquareJetPairing
public import Kpz.Profile.WaveSquareVariation
public import Kpz.Profile.WaveSquareEntries

/-!
# Averaging the jet against an independent rectangle

The pointwise contraction is valid with a random matrix coefficient
independent of the fresh interval. We retain the normalized squared
length of the second loop when estimating the resulting cyclic product.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Variation

open Disk Disk.Table

variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure (Edge n)} [IsProbabilityMeasure ν]
  {D V A B : Ω → Operator n} {L : ℝ}

private lemma eighth (X : Fin 4 → ℝ) {R : ℝ} (hr : 0 ≤ R) (hu : R ≤ ‖X 3‖^2) :
    product X R ≤ ∑ i, ‖X i‖^8 := by
  obtain ⟨j,hj,hm⟩ := Finset.univ.exists_max_image (fun i => ‖X i‖) Finset.univ_nonempty
  have ha (i : Fin 4) := hm i (Finset.mem_univ i)
  have he := hu.trans (pow_le_pow_left₀ (norm_nonneg _) (ha 3) 2)
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ‖X i‖^8) (fun _ _ => by positivity) hj)
  unfold product
  rw [show ‖X j‖^8 = (‖X j‖ * ‖X j‖ * ‖X j‖)^2 * ‖X j‖^2 by ring]
  gcongr
  all_goals exact ha _

private def term (D : Ω → Operator n) (p : Edge n × Ω) :=
  ‖normalized (D p.2 * jet p.1)‖^2

variable (h : IncrementLaw ν)

include h

omit [NeZero n] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma term_measurable (hd : Rotation.Coefficients D) :
    AEStronglyMeasurable (term D) (ν.prod μ) := by
  have ht : AEStronglyMeasurable (fun p : Edge n × Ω => normalized (D p.2 * jet p.1))
      (ν.prod μ) := by
    simp only [normalized,trace,diag_apply,Matrix.mul_apply]
    refine aestronglyMeasurable_const.mul (Finset.univ.aestronglyMeasurable_fun_sum
      fun i _ => Finset.univ.aestronglyMeasurable_fun_sum fun j _ => ?_)
    exact ((hd.entry i j).comp measurable_snd).aestronglyMeasurable.mul
      (jet_moments h.ready h.size_bound j i).measurable.comp_fst
  exact ht.norm.pow _

omit [NeZero n] in
private lemma term_inner (M : Operator n) :
    Integrable (fun X => ‖normalized (M * jet X)‖^2) ν :=
  ((PolynomialMoments.constant ν (n:ℂ)⁻¹).mul (h.trace_moments M)).powers 2

private lemma term_bound (M : Operator n) :
    (n:ℝ)^2 * (∫ X, ‖normalized (M * jet X)‖^2 ∂ν) ≤ Square.direction M := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [h.variance_identity,inv_pow,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact sub_le_self _ (sq_nonneg _)

private lemma independent_bound (hd : Rotation.Coefficients D) (hL : 10^27 ≤ L)
    {X : Fin 4 → Ω → ℝ} {R : Ω → ℝ} (hh : ∀ i, High μ L (X i))
    (hr : ∀ ω, 0 ≤ R ω) (hi : Integrable R μ)
    (hu : ∀ ω, R ω ≤ ‖X 3 ω‖^2) (hm : ∫ ω, R ω ∂μ ≤ 10^4*L*log L)
    (hc : ∀ w, Square.direction (D w) ≤ product (fun i => X i w) (R w)) :
    Integrable (term D) (ν.prod μ) ∧ (∫ p, term D p ∂ν.prod μ) ≤ (scale L n)^2 := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht := term_measurable (μ:=μ) h hd
  let G := fun w => ∫ x, term D (x,w) ∂ν
  have hg (w) : 0 ≤ G w := integral_nonneg fun _ => sq_nonneg _
  have hu' (w) : (n:ℝ)^2 * G w ≤ product (fun i => X i w) (R w) :=
    (term_bound h (D w)).trans (hc w)
  have he : Integrable (term D) (ν.prod μ) := by
    have hx (i : Fin 4) := ((hh i).restrict (floor_ge_eight hL)).power (by norm_num)
    have hsum := integrable_finsetSum Finset.univ (fun i _ => (hx i).1)
    refine (integrable_prod_iff' ht).mpr ⟨.of_forall fun w => term_inner h (D w),
      hsum.mono' ht.prod_swap.norm.integral_prod_right' ?_⟩
    filter_upwards with w
    change ‖∫ x, ‖term D (x,w)‖ ∂ν‖ ≤ _
    have ht₀ (x) : 0 ≤ term D (x,w) := sq_nonneg _
    simp_rw [Real.norm_of_nonneg (ht₀ _)]
    rw [Real.norm_of_nonneg (hg w)]
    have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    exact (le_mul_of_one_le_left (hg w) (one_le_pow₀ hn)).trans
      ((hu' w).trans (eighth _ (hr w) (hu w)))
  refine ⟨he,?_⟩
  have ht' := integrated hL hh hr hi hu hm (fun w => mul_nonneg (sq_nonneg _) (hg w))
    (.of_forall hu')
  rw [integral_const_mul] at ht'
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  rw [integral_prod_symm _ he,scale,div_pow,le_div_iff₀ (by positivity),
    mul_pow,Real.sq_sqrt (mul_nonneg (zero_lt_one.trans hl).le (Real.log_pos hl).le)]
  change (∫ w, G w ∂μ) * _ ≤ _
  linarith only [ht']

theorem cyclic (hL : 10^27 ≤ L) (mv : Rotation.Coefficients V)
    (ma : Rotation.Coefficients A) (mb : Rotation.Coefficients B)
    (hv : High μ L (extreme ∘ V)) (ha : High μ L (extreme ∘ A)) (hb : High μ L (extreme ∘ B))
    (hi : Integrable (fun w => Square.direction (B w)) μ)
    (hs : (∫ w, Square.direction (B w) ∂μ) ≤ 10^4 * L * log L) :
    let F := fun p : Edge n × Ω => ‖normalized (B p.2 * (A p.2)⁻¹ * V p.2 * jet p.1 * (V p.2)⁻¹)‖^2
    Integrable F (ν.prod μ) ∧ (∫ p, F p ∂ν.prod μ) ≤ (scale L n)^2 := by
  let X : Fin 4 → Ω → ℝ := ![extreme ∘ V,extreme ∘ A,extreme ∘ V,extreme ∘ B]
  have hx (i : Fin 4) : High μ L (X i) := by fin_cases i <;> assumption
  let D := fun w => (V w)⁻¹ * B w * (A w)⁻¹ * V w
  have hd : Rotation.Coefficients D := ((mv.inv.mul mb).mul ma.inv).mul mv
  have he : (fun p : Edge n × Ω => ‖normalized
      (B p.2 * (A p.2)⁻¹ * V p.2 * jet p.1 * (V p.2)⁻¹)‖^2) = term D := by
    funext p
    simp only [term,D,normalized]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  dsimp only
  rw [he]
  exact independent_bound h hd hL hx (fun _ => direction_nonneg _) hi
    (fun _ => direction_bound _ (NeZero.pos n)) hs (fun w => direction_product _ _ _)

end Kpz.Profile.UniformColour.Certificate.Square.Variation
