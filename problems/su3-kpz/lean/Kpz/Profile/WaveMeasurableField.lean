module

public import Kpz.Profile.WaveUniformCut
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Joint representatives for fields continuous in mean square
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Kpz.Profile.Field

variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure Ω} {f : Ω → X → ℂ}


/-- Only the differences have to be square integrable. -/
def MeanSquare (μ : Measure Ω) (f : Ω → X → ℂ) :=
  ∀ x, ∀ e : ℝ, 0 < e → ∀ᶠ z in 𝓝 x,
    Integrable (fun y => ‖f y x - f y z‖^2) μ ∧
    (∫ y, ‖f y x-f y z‖^2 ∂μ) ≤ e

theorem MeanSquare.approximation [Nonempty X] (h : MeanSquare μ f)
    (hf : ∀ x, Measurable (fun y => f y x)) {e : ℝ} (he : 0 < e) :
    ∃ g : Ω × X → ℂ, Measurable g ∧ ∀ x, Integrable (fun y => ‖g (y,x)-f y x‖^2) μ ∧
      (∫ y, ‖g (y,x)-f y x‖^2 ∂μ) ≤ e := by
  classical
  choose U hu ho hx using fun x => mem_nhds_iff.mp (h x e he)
  obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have hc (z : X) : ∃ n, z ∈ U (p n) := mem_iUnion.mp (hp (mem_univ z))
  let j (z : X) := Nat.find (hc z)
  have hj : Measurable j := measurable_find hc fun n => (ho _).measurableSet
  have hm : Measurable (fun v : Ω × ℕ => f v.1 (p v.2)) :=
    measurable_from_prod_countable_left fun n => hf (p n)
  refine ⟨fun z => f z.1 (p (j z.2)),hm.comp (measurable_fst.prodMk (hj.comp measurable_snd)),?_⟩
  exact fun z => hu _ (Nat.find_spec (hc z))

lemma converges {g : ℕ → Ω → ℂ} {u : Ω → ℂ}
    (h : ∀ n, Integrable (fun y => ‖g n y-u y‖^2) μ ∧
      (∫ y, ‖g n y-u y‖^2 ∂μ) ≤ (1/2:ℝ)^n) :
    ∀ᵐ y ∂μ, Tendsto (fun n => g n y) atTop (𝓝 (u y)) := by
  let E (n : ℕ) (y : Ω) := ENNReal.ofReal (‖g n y-u y‖^2)
  have hm (n) : AEMeasurable (E n) μ := (h n).1.aemeasurable.ennreal_ofReal
  have hb (n) : (∫⁻ y, E n y ∂μ) ≤ (ENNReal.ofReal (1/2))^n := by
    unfold E
    rw [← ofReal_integral_eq_lintegral_ofReal (h n).1 (.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
    exact ENNReal.ofReal_le_ofReal (h n).2
  have hi : (∫⁻ y, ∑' n, E n y ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    refine ne_of_lt ((tsum_le_tsum hb).trans_lt ?_)
    rw [ENNReal.tsum_geometric,ENNReal.inv_lt_top]
    exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (by norm_num : (1/2:ℝ) < 1))
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hi] with y hy
  have hc := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hc
  unfold E at hr
  simp only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_zero] at hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hr.sqrt

theorem MeanSquare.version [Nonempty X] (h : MeanSquare μ f)
    (hf : ∀ x, Measurable (fun y => f y x)) (hu : ∀ y x, ‖f y x‖ = 1) :
    ∃ G : Ω × X → ℂ, Measurable G ∧ (∀ z, ‖G z‖ = 1) ∧
      ∀ x, ∀ᵐ y ∂μ, f y x = G (y,x) := by
  choose g hm he using fun n : ℕ =>
    h.approximation hf (by positivity : 0 < (1/2:ℝ)^n)
  let G := fun z => limUnder atTop (fun n => g n z)
  have hG : Measurable G :=
    (StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable
  refine ⟨fun z => if ‖G z‖ = 1 then G z else 1,
    Measurable.ite (measurableSet_eq_fun hG.norm measurable_const) hG measurable_const,
    ?_,fun x => ?_⟩
  · intro z
    dsimp only
    split
    · assumption
    · exact norm_one
  filter_upwards [converges (g:=fun n y => g n (y,x)) (u:=fun y => f y x)
    (fun n => he n x)] with y hy
  have hh : G (y,x) = f y x := hy.limUnder_eq
  simp only [hh,hu,ite_true]

end Kpz.Profile.Field
