module

public import Quench.Potts.Pressure.PressureNormal
public import Quench.Potts.Pressure.DiscRecovery
public import Quench.Three.Contour.HarmonicBox

/-!
# A uniform inward comparison on a compact part of the middle line
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Set Metric HarmonicBox

variable {l ε K T δ : ℝ} {P : Bulk l} {w : ℂ}

/-- The first comparison uses the sign of the normal derivative. The second
only needs continuity in a small disc. -/
def drop (P : Bulk l) (ε K δ : ℝ) (w : ℂ) : Prop :=
  ∃ r t : ℝ, δ < r ∧ r < 1/2 ∧ 0 < t ∧
    (∀ b, factor P ε (w-r) b ≤ exp (-(K*t)) * factor P ε w b) ∧
    ∀ z ∈ closedBall w (2*δ), ∀ b, factor P ε z b ≤ exp t * factor P ε w b

theorem drop_point (P : Bulk l) (K : ℝ) (hl : 0 ≤ l) (hl' : l < π/2)
    (hε : 0 < ε) (hw : w.re = 1/2) :
    ∃ r t : ℝ, 0 < r ∧ r < 1/2 ∧ 0 < t ∧
      ∀ b, factor P ε (w-r) b < exp (-(K*t)) * factor P ε w b := by
  have h : ∀ᶠ x : ℝ in 𝓝[<] 0, ∀ b, factor P ε (w+x) b < factor P ε w b :=
    eventually_all.mpr fun b => outward P b hl hl' hε hw
  obtain ⟨x,hx,(hx₁ : x < 0),hx₂⟩ :=
    (h.and ((show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (by norm_num : -(1/2:ℝ) < 0))))).exists
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ b, factor P ε (w+x) b < exp (-(K*t)) * factor P ε w b := by
    refine eventually_all.mpr fun b => ?_
    exact (show Continuous (fun t : ℝ => exp (-(K*t)) * factor P ε w b) by fun_prop).continuousAt
      |>.eventually (lt_mem_nhds (by simpa using hx b))
  obtain ⟨t,ht,(hp : 0 < t)⟩ :=
    ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨-x,t,by linarith,by linarith,hp,by simpa using ht⟩

theorem drop_local (P : Bulk l) (K : ℝ) (hl : 0 ≤ l) (hl' : l < π/2)
    (hε : 0 < ε) (hw : w.re = 1/2) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (0,w), drop P ε K p.1 p.2 := by
  obtain ⟨r,t,hr,hr',ht,he⟩ := drop_point P K hl hl' hε hw
  have hb : w-r ∈ band := by
    rw [band,Set.mem_preimage,Complex.sub_re,Complex.ofReal_re,hw,Set.mem_Icc]
    constructor <;> linarith
  have hi : ∀ᶠ z : ℂ in 𝓝 w,
      ∀ b, factor P ε (z-r) b < exp (-(K*t)) * factor P ε z b := by
    refine eventually_all.mpr fun b => ?_
    have hc := factor_continuous P ε b hw
    have hd := (factor_continuous_band P ε b hb).comp
      (f := fun z : ℂ => z-r) (x := w) (continuousAt_id.sub continuousAt_const)
    exact hd.eventually_lt (continuousAt_const.mul hc) (he b)
  have hu : ∀ᶠ z : ℂ × ℂ in 𝓝 (w,w),
      ∀ b, factor P ε z.1 b < exp t * factor P ε z.2 b := by
    refine eventually_all.mpr fun b => ?_
    have hc := factor_continuous P ε b hw
    refine (hc.comp (f := Prod.fst) (x := (w,w)) continuousAt_fst).eventually_lt
      (continuousAt_const.mul (hc.comp (f := Prod.snd) (x := (w,w)) continuousAt_snd)) ?_
    exact lt_mul_of_one_lt_left (factor_pos P ε hl hl' hw b) (one_lt_exp_iff.mpr ht)
  obtain ⟨d,hd,hdu⟩ := Metric.eventually_nhds_iff.mp hu
  filter_upwards [
    (continuousAt_snd.eventually hi),
    (continuousAt_fst.eventually (gt_mem_nhds hr)),
    (continuousAt_fst.eventually (gt_mem_nhds (show 0 < d/4 by positivity))),
    (continuousAt_snd.eventually (ball_mem_nhds w (show 0 < d/4 by positivity)))]
    with p hp hp₁ hp₂ hp₃
  refine ⟨r,t,hp₁,hr',ht,fun b => (hp b).le,?_⟩
  intro z hz b
  apply (hdu (y := (z,p.2)) _ b).le
  rw [Prod.dist_eq,max_lt_iff]
  have hh : dist p.2 w < d/4 := hp₃
  have hl : p.1 < d/4 := hp₂
  exact ⟨by linarith [dist_triangle z p.2 w,mem_closedBall.mp hz],by linarith⟩

def segment (T : ℝ) := box (1/2) (1/2) (-T) T

theorem segment_re (hw : w ∈ segment T) : w.re = 1/2 := le_antisymm hw.2.1 hw.1

theorem drops (P : Bulk l) (K T : ℝ) (hl : 0 ≤ l) (hl' : l < π/2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ w ∈ segment T, drop P ε K δ w := by
  have hs : IsCompact (segment T) := isCompact_iff_isClosed_bounded.mpr ⟨closed,bounded⟩
  have hh := hs.eventually_forall_of_forall_eventually
    (P := fun δ w => drop P ε K δ w) (fun _ hw => drop_local P K hl hl' hε (segment_re hw))
  obtain ⟨δ,⟨hd,hd'⟩,hp⟩ :=
    (((hh.and (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨δ,hp,hd',hd⟩

end Quench.Potts.Pressure
end
