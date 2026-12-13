module

public import Kpz.Profile.WaveMeasurableField

/-!
# Mean-square continuity from distinct rapidities
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Kpz.Profile.Field

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


abbrev Domain := Ioc (0:ℝ) 1 × ℝ

instance : Nonempty Domain := ⟨⟨⟨1,zero_lt_one,le_rfl⟩,0⟩⟩

def cost (μ : Measure Ω) (a b : Ω → ℂ) (e : ℝ) : Prop :=
  Integrable (fun y => ‖a y - b y‖^2) μ ∧ (∫ y, ‖a y-b y‖^2 ∂μ) ≤ e

lemma cost.chain {a b c : Ω → ℂ} {e : ℝ} (hu : Measurable a) (hv : Measurable b)
    (h : cost μ a c (e/4)) (k : cost μ b c (e/4)) : cost μ a b e := by
  let w := fun y => 2 * (‖a y-c y‖^2 + ‖b y-c y‖^2)
  have ht : Integrable w μ := (h.1.add k.1).const_mul 2
  have hl (y) : ‖a y-b y‖^2 ≤ w y := by
    have h₀ := norm_sub_le_norm_sub_add_norm_sub (a y) (c y) (b y)
    rw [norm_sub_rev (c y)] at h₀
    unfold w
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₀ 2,
      sq_nonneg (‖a y-c y‖-‖b y-c y‖)]
  have hi : Integrable (fun y => ‖a y-b y‖^2) μ := by
    refine ht.mono' (((hu.sub hv).norm.pow_const 2).aestronglyMeasurable) ?_
    exact .of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hl y
  refine ⟨hi,(integral_mono hi ht hl).trans ?_⟩
  unfold w
  rw [integral_const_mul,integral_add h.1 k.1]
  linarith only [h.2,k.2]

lemma meanSquare_of_distinct {g : Ω → Domain → ℂ}
    (hm : ∀ x, Measurable (fun y => g y x))
    (h : ∀ x : Domain, ∀ e : ℝ, 0 < e → ∀ᶠ z in 𝓝 x,
      z.2 ≠ x.2 → cost μ (fun y => g y x) (fun y => g y z) e) :
    MeanSquare μ g := by
  intro x e he
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (h x _ (by positivity : 0 < e/4))
  filter_upwards [ho.mem_nhds hx] with z hz
  let k := fun t : ℝ => (z.1,t)
  have hk : Tendsto k (𝓝[≠] z.2) (𝓝 z) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  have hv : ∀ᶠ t in 𝓝[≠] z.2, t ≠ x.2 := by
    by_cases he' : x.2 = z.2
    · rw [he']; exact self_mem_nhdsWithin
    · exact eventually_nhdsWithin_of_eventually_nhds
        (isOpen_ne.mem_nhds (Ne.symm he'))
  obtain ⟨t,ht,ht',ht'',ht₀⟩ := ((hk.eventually (ho.mem_nhds hz)).and
    ((hk.eventually (h z _ (by positivity : 0 < e/4))).and
      (hv.and (show ∀ᶠ t in 𝓝[≠] z.2, t ≠ z.2 from self_mem_nhdsWithin)))).exists
  exact cost.chain (hm x) (hm z) (hu ht ht'') (ht' ht₀)


end Kpz.Profile.Field
