module

public import Quench.Protocol.ClockError

/-!
# Locally uniform partition ratios

The partition ratio for every real linear combination of the
fields is a static ordered series. The variational bound keeps
the limiting ratio strictly positive at every field strength.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ Y : Type*} [Fintype κ] {l : Filter ι}

theorem regular_shift : RegularSources (shiftSource (κ := κ)) where
  local_bound x := ⟨‖x‖+1,
    ((continuous_norm.tendsto x).eventually_lt_const (show ‖x‖ < ‖x‖+1 by linarith)).mono
      fun _ h => shiftSource_bound h.le⟩
  continuous _ i := (Complex.continuous_ofReal.comp (continuous_apply i)).neg

theorem local_real [TopologicalSpace Y] {F : ι → Y → ℂ} {f : Y → ℂ}
    (h : TendstoLocallyUniformly F f l) :
    TendstoLocallyUniformly (fun i y => (F i y).re) (fun y => (f y).re) l := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he x
  obtain ⟨V,hV,ht⟩ := Metric.tendstoLocallyUniformly_iff.mp h ε he x
  refine ⟨V,hV,ht.mono fun i hi y hy => ?_⟩
  rw [Real.dist_eq,← sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hi y hy)

namespace Family

variable (A B : Family ι κ)

theorem partition_ratio (i : ι) (v : κ → ℝ) :
    partition (A.data i) (shiftSource v) = (A.ratio v i:ℂ) :=
  (ratio_static (A.faithful i) (A.symmetry i) v).symm

theorem ratio_lower [Nonempty ι] (v : κ → ℝ) (i : ι) :
    Real.exp (-(|(-1:ℝ)| * fieldScale κ (A.C*4^A.b) A.b ‖v‖)) ≤ A.ratio v i :=
  (A.series v i).partition_lower A.angle (norm_nonneg v) (A.faithful i) (A.shift v i)

variable [l.NeBot] [l.IsCountablyGenerated]

theorem ratios_compare (hd : Words l (fun i => A.data i - B.data i)) :
    TendstoLocallyUniformly (fun i v => A.ratio v i - B.ratio v i) (fun _ => 0) l := by
  have := l.nonempty_of_neBot
  simpa only [partition_ratio,sub_re,ofReal_re,zero_re] using
    local_real (hd.sources A.domination B.domination regular_shift)

theorem ratio_limits (h : WordLimits l A.data) :
    ∃ f, Continuous f ∧ (∀ v, 0 < f v) ∧
      TendstoLocallyUniformly (fun i v => A.ratio v i) f l := by
  have := l.nonempty_of_neBot
  obtain ⟨f,hf,ht⟩ := h.sources A.domination regular_shift
  have hu : TendstoLocallyUniformly (fun i v => A.ratio v i) (fun v => (f v).re) l := by
    simpa only [partition_ratio,ofReal_re] using local_real ht
  refine ⟨_,Complex.continuous_re.comp hf,fun v => ?_,hu⟩
  exact (Real.exp_pos _).trans_le
    (ge_of_tendsto (hu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ v))
      (.of_forall (A.ratio_lower v)))

end Family

end Quench.Protocol
end
