import Kpz.Profile.WaveUniformBoard

/-!
# Limits of unit phases in a measure of infinite mass

Only differences from the constant phase need to be square integrable.
Completeness gives a limit for these differences. An almost everywhere
convergent subsequence then identifies a circle-valued representative.
The estimate for each original scale passes to the limit unchanged.
-/

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace Kpz.Headline.Static.Circle

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}

lemma distance {a b : Lp ℂ 2 μ} (ha : a =ᵐ[μ] f-1) (hb : b =ᵐ[μ] g-1) :
    MemLp (f-g) 2 μ ∧ dist a b = lpNorm (f-g) 2 μ := by
  have he : ⇑(a-b) =ᵐ[μ] f-g := by
    refine (Lp.coeFn_sub a b).trans ?_
    rw [← sub_sub_sub_cancel_right f g 1]
    exact ha.sub hb
  refine ⟨(Lp.memLp (a-b)).ae_eq he,?_⟩
  rw [dist_eq_norm,Lp.norm_def,eLpNorm_congr_ae he,toReal_eLpNorm]

private lemma recover (z : ℂ) (h : ‖z‖ = 1) : phase z.arg = z := by
  simpa [phase,h,mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I z

theorem complete {U : ℝ → Ω → ℂ} {K : ℝ}
    (hi : ∀ u, 4 < u → MemLp (U u-1) 2 μ)
    (hu : ∀ u, 4 < u → ∀ y, ‖U u y‖ = 1)
    (hc : ∀ u v, 4 < u → u ≤ v → Close μ (U u) (U v) (K*u^(-(1/6:ℝ)))) :
    ∃ w : Ω → ℝ, Measurable w ∧ MemLp ((phase ∘ w)-1) 2 μ ∧
      ∀ u, 4 < u → Close μ (U u) (phase ∘ w) (K*u^(-(1/6:ℝ))) := by
  let r := fun j : ℕ => (j:ℝ)+5
  have hr (j : ℕ) : 4 < r j := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) j]
  have ht : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro j
    unfold r
    linarith
  let a := fun j : ℕ => (hi (r j) (hr j)).toLp _
  have he (j : ℕ) : ⇑(a j) =ᵐ[μ] U (r j)-1 := (hi (r j) (hr j)).coeFn_toLp
  have hy : CauchySeq a := by
    refine cauchySeq_of_le_tendsto_0' (fun j => K * (r j)^(-(1/6:ℝ))) ?_ ?_
    · intro i j hij
      rw [(distance (he i) (he j)).2]
      exact (hc (r i) (r j) (hr i) (by unfold r; gcongr)).bound
    · simpa only [Function.comp_apply,mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp ht).const_mul K
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hy
  let w := fun y => Complex.arg (b y + 1)
  have hw : Measurable w := Complex.measurable_arg.comp ((Lp.stronglyMeasurable b).measurable.add_const _)
  obtain ⟨m,_,hm⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  have hg : ⇑b =ᵐ[μ] (phase ∘ w)-1 := by
    filter_upwards [hm,ae_all_iff.mpr he] with y h hy
    have hh : ‖b y+1‖ = 1 := by
      apply tendsto_nhds_unique (h.add_const (1:ℂ)).norm
      refine tendsto_const_nhds.congr' (.of_forall fun j => ?_)
      change 1 = ‖a (m j) y+1‖
      rw [hy,Pi.sub_apply,Pi.one_apply,sub_add_cancel,hu _ (hr _)]
    rw [Pi.sub_apply,Pi.one_apply,Function.comp_apply]
    exact (congrArg (fun u : ℂ => u-1) (recover _ hh)).trans (add_sub_cancel_right _ _) |>.symm
  refine ⟨w,hw,(Lp.memLp b).ae_eq hg,?_⟩
  intro u h
  let c := (hi u h).toLp _
  have hu' : ⇑c =ᵐ[μ] U u-1 := (hi u h).coeFn_toLp
  have hd := distance hu' hg
  refine ⟨hd.1,?_⟩
  rw [←hd.2]
  refine le_of_tendsto (tendsto_const_nhds.dist hb) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop u)] with j hj
  rw [(distance hu' (he j)).2]
  exact (hc u (r j) h hj).bound

end Kpz.Headline.Static.Circle
