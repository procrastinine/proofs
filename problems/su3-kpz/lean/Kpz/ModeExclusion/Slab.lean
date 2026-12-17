import Kpz.ModeExclusion.FreeVelocity

/-!
# Unit interval pulses for the scalar transport equation

A pulse of height ψ(z) at a mark z is supported on an interval of
length one. The overlap of two such pulses is explicit. In particular
the lag covariance of the moving pulse is the free velocity integral.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

abbrev MarkSpace (μ : Measure Ω) := Lp ℝ 2 (μ.prod (volume : Measure ℝ))

def slabValue (ψ : Lp ℝ 2 μ) (a : Ω → ℝ) (z : Ω × ℝ) : ℝ :=
  if a z.1 ≤ z.2 ∧ z.2 ≤ a z.1+1 then ψ z.1 else 0

lemma slab_section (ψ : Lp ℝ 2 μ) (a : Ω → ℝ) (x : Ω) :
    (fun u => slabValue ψ a (x,u)^2) =
      (Set.Icc (a x) (a x+1)).indicator (fun _ => ψ x ^ 2) := by
  ext u
  by_cases h : a x ≤ u ∧ u ≤ a x + 1 <;> simp [slabValue,Set.indicator,Set.mem_Icc,h]

lemma slab_mem (ψ : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : Measurable a) :
    MemLp (slabValue ψ a) 2 (μ.prod volume) := by
  have hm : Measurable (slabValue ψ a) := by
    have hx := (Lp.stronglyMeasurable ψ).measurable
    unfold slabValue
    exact Measurable.ite ((measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((ha.comp measurable_fst).add_const _)))
      (hx.comp measurable_fst) measurable_const
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,integrable_prod_iff
    (hm.pow_const 2).aestronglyMeasurable]
  constructor
  · exact Eventually.of_forall fun x => by
      rw [slab_section]
      exact (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  · refine (Lp.memLp ψ).integrable_sq.congr (Eventually.of_forall fun x => ?_)
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [slab_section,integral_indicator measurableSet_Icc,setIntegral_const,
      Real.volume_real_Icc]
    simp

def slab (ψ : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : Measurable a) : MarkSpace μ :=
  (slab_mem ψ ha).toLp _

lemma slab_mul (ψ φ : Lp ℝ 2 μ) (a b : Ω → ℝ) (x : Ω) :
    (∫ u, slabValue ψ a (x,u)*slabValue φ b (x,u)) =
      ψ x * φ x * overlap (a x - b x) := by
  let S := Set.Icc (a x) (a x+1) ∩ Set.Icc (b x) (b x+1)
  have h : (fun u => slabValue ψ a (x,u)*slabValue φ b (x,u)) =
      S.indicator (fun _ => ψ x * φ x) := by
    ext u
    by_cases h : a x ≤ u ∧ u ≤ a x+1 <;> by_cases h' : b x ≤ u ∧ u ≤ b x+1 <;>
      simp [S,slabValue,h,h',Set.indicator,Set.mem_Icc]
  rw [h,integral_indicator (measurableSet_Icc.inter measurableSet_Icc),setIntegral_const,
    smul_eq_mul,overlap_volume,mul_comm]

theorem slab_inner [SFinite μ] (ψ φ : Lp ℝ 2 μ) {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    ⟪slab ψ ha,slab φ hb⟫ = ∫ x, ψ x * φ x * overlap (a x - b x) ∂μ := by
  rw [slab,slab,inner_cast,integral_prod (fun z => slabValue ψ a z * slabValue φ b z)
    ((slab_mem ψ ha).integrable_mul (slab_mem φ hb))]
  exact integral_congr_ae (Eventually.of_forall fun x => slab_mul ψ φ a b x)

def advected (hw : Measurable w) (ψ : Lp ℝ 2 μ) (v : ℝ) (i : ℕ) : MarkSpace μ :=
  slab ψ (show Measurable (fun x => (i:ℝ)*(v-w x)) by fun_prop)

theorem advected_inner [SFinite μ] (hw : Measurable w) (ψ : Lp ℝ 2 μ) (v : ℝ) (i j : ℕ) :
    ⟪advected hw ψ v (i+(j+1)),advected hw ψ v i⟫ = freeLag (velocity w ψ) overlap v j := by
  rw [advected,advected,slab_inner,freeLag,
    integral_velocity hw ψ (g:=fun u => overlap (((j:ℝ)+1)*(v-u))) (overlap_continuous.measurable.comp (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [sq,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

end Kpz.ModeExclusion
