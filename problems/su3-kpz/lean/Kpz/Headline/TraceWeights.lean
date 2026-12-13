module

public import Kpz.Headline.TraceCharacters

/-!
# Determining an infinite phase measure from squared chord tests

Each coordinate gives a finite measure by weighting with its squared
distance to the identity. For a conjugation invariant law every Fourier
coefficient of this finite measure is a second difference of chord costs.
The measures agree away from the all-identity configuration after the
weights are removed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace Kpz.Headline.Static.Torus

variable {ι : Type*}

def product (L : List ι) (z : Points ι) := (L.map (values z)).prod
def loss (L M : List ι) (z : Points ι) := ‖product L z-product M z‖^2

def reverse (z : Points ι) (i : ι) : UnitSpin :=
  ⟨conj (values z i),by simp [unit]⟩

lemma reverse_continuous : Continuous (reverse (ι := ι)) :=
  continuous_pi fun i => (continuous_star.comp
    (continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

lemma product_unit (L : List ι) (z : Points ι) : ‖product L z‖ = 1 := by
  induction L with
  | nil => simp [product]
  | cons i L ih =>
    change ‖values z i * product L z‖ = _
    rw [norm_mul,unit,ih,mul_one]

lemma product_continuous (L : List ι) : Continuous (product L) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih => exact (continuous_subtype_val.comp (continuous_apply i)).mul ih

lemma loss_continuous (L M : List ι) : Continuous (loss L M) :=
  ((product_continuous L).sub (product_continuous M)).norm.pow _

lemma loss_nonneg (L M : List ι) (z : Points ι) : 0 ≤ loss L M z := sq_nonneg _

lemma product_reverse (L : List ι) (z : Points ι) :
    product L (reverse z) = conj (product L z) := by
  induction L with
  | nil => simp [product]
  | cons i L ih =>
    change conj (values z i) * product L (reverse z) = conj (values z i * product L z)
    rw [map_mul,ih]

lemma loss_reverse (L M : List ι) (z : Points ι) : loss L M (reverse z) = loss L M z := by
  rw [loss,loss,product_reverse,product_reverse,← map_sub,Complex.norm_conj]

lemma loss_eq (L M : List ι) (z : Points ι) :
    loss L M z = 2-2*(word L M (values z)).re := by
  rw [loss,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,product_unit,product_unit]
  change _ = 2-2*(product L z * conj (product M z)).re
  ring

lemma loss_singleton (i : ι) (z : Points ι) : loss [i] [] z = ‖values z i - 1‖^2 := by
  simp [loss,product]

lemma second_difference (i : ι) (L M : List ι) (z : Points ι) :
    loss [i] [] z * (word L M (values z)).re =
      (loss (i::L) M z + loss L (i::M) z) / 2 - loss L M z := by
  have ha : word (i::L) M (values z) = values z i * word L M (values z) := by
    simp [word,mul_assoc]
  have hb : word L (i::M) (values z) = conj (values z i) * word L M (values z) := by
    simp only [word,List.map_cons,List.prod_cons,map_mul]
    ring
  rw [loss_eq,loss_eq,loss_eq,loss_eq,ha,hb,Complex.mul_re,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  simp only [word,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,map_one,mul_one]
  ring

variable [Countable ι] {P Q : Measure (Points ι)}

def weight (i : ι) (z : Points ι) : ℝ≥0∞ := ENNReal.ofReal (loss [i] [] z)

lemma weight_measurable (i : ι) : Measurable (weight i) :=
  (loss_continuous _ _).measurable.ennreal_ofReal

omit [Countable ι] in
lemma finite (i : ι) (hP : Integrable (loss [i] []) P) :
    IsFiniteMeasure (P.withDensity (weight i)) := by
  rw [isFiniteMeasure_withDensity_iff]
  unfold weight
  rw [← ofReal_integral_eq_lintegral_ofReal hP (.of_forall (loss_nonneg _ _))]
  exact ENNReal.ofReal_ne_top

lemma weight_real (i : ι) (L M : List ι) (hP : ∀ A B, Integrable (loss A B) P) :
    (∫ z, word L M (values z) ∂P.withDensity (weight i)).re =
      ((∫ z, loss (i::L) M z ∂P)+(∫ z, loss L (i::M) z ∂P))/2 - ∫ z, loss L M z ∂P := by
  have := finite i (hP _ _)
  have hi : Integrable (fun z : Points ι => word L M (values z)) (P.withDensity (weight i)) :=
    (BoundedContinuousFunction.mkOfCompact ⟨_,word_continuous L M⟩).integrable _
  change RCLike.re (∫ z, word L M (values z) ∂P.withDensity (weight i)) = _
  rw [← integral_re hi,integral_withDensity_eq_integral_toReal_smul (weight_measurable _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (z : Points ι) : (weight i z).toReal • RCLike.re (word L M (values z)) =
      (loss (i::L) M z + loss L (i::M) z) / 2 - loss L M z := by
    rw [weight,ENNReal.toReal_ofReal (loss_nonneg _ _ _),smul_eq_mul]
    exact second_difference _ _ _ _
  simp_rw [he]
  have hs : Integrable (fun z => (loss (i::L) M z+loss L (i::M) z)/2) P :=
    ((hP _ _).add (hP _ _)).div_const _
  rw [integral_sub hs (hP L M),integral_div,integral_add (hP _ _) (hP _ _)]

lemma weight_conj (i : ι) (L M : List ι) (hP : P.map reverse = P) :
    conj (∫ z, word L M (values z) ∂P.withDensity (weight i)) =
      ∫ z, word L M (values z) ∂P.withDensity (weight i) := by
  have he : (P.withDensity (weight i)).map reverse = P.withDensity (weight i) := by
    ext A hA
    have hm := (reverse_continuous (ι := ι)).measurable
    rw [Measure.map_apply hm hA,withDensity_apply _ (hm hA),withDensity_apply _ hA]
    conv_rhs =>
      rw [← hP,setLIntegral_map hA (weight_measurable i) hm]
    simp only [weight,loss_reverse]
  have h := integral_map reverse_continuous.measurable.aemeasurable
    (μ := P.withDensity (weight i)) (word_continuous L M).aestronglyMeasurable
  rw [he] at h
  rw [← integral_conj]
  conv_rhs => rw [h]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change conj (product L z * conj (product M z)) =
    product L (reverse z) * conj (product M (reverse z))
  rw [product_reverse,product_reverse,map_mul]

lemma remove_weight (P : Measure (Points ι)) (i : ι) :
    (P.withDensity (weight i)).withDensity (weight i)⁻¹ =
      P.restrict {z | values z i ≠ 1} := by
  have hA : MeasurableSet {z : Points ι | values z i ≠ 1} :=
    (isClosed_eq (continuous_subtype_val.comp (continuous_apply i)) continuous_const).measurableSet.compl
  rw [← withDensity_mul P (weight_measurable _) (weight_measurable _).inv,
    ← withDensity_indicator_one hA]
  congr 1
  funext z
  rw [Pi.mul_apply,Pi.inv_apply]
  by_cases hz : values z i = 1
  · simp [weight,loss_singleton,hz]
  rw [indicator_of_mem (show z ∈ {z : Points ι | values z i ≠ 1} from hz),Pi.one_apply]
  refine ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr ?_) ENNReal.ofReal_ne_top
  rw [loss_singleton]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))

/-- The possible ambiguity is confined to the all-identity configuration.
There is no dimensional restriction on the countable set of labels. -/
theorem determine_away (hP : ∀ L M, Integrable (loss L M) P)
    (hQ : ∀ L M, Integrable (loss L M) Q)
    (hp : P.map reverse = P) (hq : Q.map reverse = Q)
    (h : ∀ L M, (∫ z, loss L M z ∂P) = ∫ z, loss L M z ∂Q) :
    P.restrict {z | ∃ i, values z i ≠ 1} = Q.restrict {z | ∃ i, values z i ≠ 1} := by
  have hA : {z : Points ι | ∃ i, values z i ≠ 1} =
      ⋃ i : ι, {z : Points ι | values z i ≠ 1} := by ext; simp
  rw [hA,Measure.restrict_iUnion_congr]
  intro i
  rw [← remove_weight,← remove_weight]
  have := finite i (hP [i] [])
  have := finite i (hQ [i] [])
  have he : P.withDensity (weight i) = Q.withDensity (weight i) := by
    apply determine
    intro L M
    have h₁ := congrArg Complex.im (weight_conj i L M hp)
    have h₂ := congrArg Complex.im (weight_conj i L M hq)
    apply Complex.ext
    · rw [weight_real _ _ _ hP,weight_real _ _ _ hQ,h,h,h]
    · rw [Complex.conj_im] at h₁ h₂
      linarith
  rw [he]

theorem determine_nontrivial (hP : ∀ L M, Integrable (loss L M) P)
    (hQ : ∀ L M, Integrable (loss L M) Q)
    (hp : P.map reverse = P) (hq : Q.map reverse = Q)
    (hp₀ : ∀ᵐ z ∂P, ∃ i, values z i ≠ 1) (hq₀ : ∀ᵐ z ∂Q, ∃ i, values z i ≠ 1)
    (h : ∀ L M, (∫ z, loss L M z ∂P) = ∫ z, loss L M z ∂Q) : P = Q := by
  have he := determine_away hP hQ hp hq h
  rwa [Measure.restrict_eq_self_of_ae_mem hp₀,Measure.restrict_eq_self_of_ae_mem hq₀] at he

end Kpz.Headline.Static.Torus
