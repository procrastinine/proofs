module

public import Quench.Thermal.AgeShort
public import Quench.Thermal.AgeLong
public import Quench.Thermal.Passage
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The first loss of a fixed fraction of the thermal signal

For dimensions between zero and one the zero-momentum response is
strictly positive at finite age and decreases to zero. Every fractional
passage therefore persists under local uniform convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


theorem uniform_vanish (hx : 0 < x) (hx' : x < 1) :
    Tendsto (fun t => profile x (0,t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => t * exp (-x*t)) atTop (𝓝 0) := by
    simpa only [rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 x hx
  have h := (profile_late hx hx').mul ht
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht'
  exact div_mul_cancel₀ _ (by positivity)

theorem uniform_positive (hx : 0 < x) (hx' : x < 1) (t : ℝ) : 0 < profile x (0,t) := by
  have h (u : ℝ) (hu : 0 ≤ u) : 0 ≤ profile x (0,u) := by
    refine le_of_tendsto (uniform_vanish hx hx') ?_
    filter_upwards [eventually_gt_atTop u] with v hv
    exact (uniform_strict hx hx' hu (hu.trans hv.le) hv).le
  have hp := (uniform_strict hx hx' (abs_nonneg t)
    ((abs_nonneg t).trans (lt_add_one _).le) (lt_add_one _))
  have h' := (h _ ((abs_nonneg t).trans (lt_add_one _).le)).trans_lt hp
  change 0 < profile x (0,|t|) at h'
  rw [profile_integral hx hx',abs_abs,← profile_integral hx hx'] at h'
  exact h'

/-- The level is a fraction of the initial value, and d is the lost fraction. -/
def passageAge (x d : ℝ) := firstPassage (fun t => profile x (0,t)) (1-d)

variable {d : ℝ}

theorem passageAge_spec (hx : 0 < x) (hx' : x < 1) (hd : d ∈ Ioo (0:ℝ) 1) :
    0 < passageAge x d ∧ profile x (0,passageAge x d) = 1-d ∧
      ∀ t ∈ Ico 0 (passageAge x d), 1-d < profile x (0,t) :=
  passage_exists (profile_trace hx hx' 0).continuous
    (by rw [profile_origin hx hx']; linarith [hd.1]) (sub_pos.mpr hd.2) (uniform_vanish hx hx')

theorem passageAge_unique (hx : 0 < x) (hx' : x < 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (ht : 0 ≤ t) (he : profile x (0,t) = 1-d) : t = passageAge x d := by
  obtain ⟨hp,hh,_⟩ := passageAge_spec hx hx' hd
  exact (uniform_strict hx hx').injOn ht hp.le (he.trans hh.symm)

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}

theorem passageAge_limit (hx : 0 < x) (hx' : x < 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hf : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F (fun t => profile x (0,t)) l (Icc 0 R)) :
    Tendsto (fun i => firstPassage (F i) ((1-d)*F i 0)) l (𝓝 (passageAge x d)) := by
  obtain ⟨hp,hh,_⟩ := passageAge_spec hx hx' hd
  have h := ((hf 1 one_pos).tendsto_at (left_mem_Icc.mpr zero_le_one)).const_mul (1-d)
  rw [profile_origin hx hx',mul_one] at h
  exact passage_stable hf h (uniform_strict hx hx') hp hh

theorem passageAge_eventually (hx : 0 < x) (hx' : x < 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hf : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F (fun t => profile x (0,t)) l (Icc 0 R))
    (hc : ∀ᶠ i in l, Continuous (F i)) :
    ∀ᶠ i in l, 0 < firstPassage (F i) ((1-d)*F i 0) ∧
      F i (firstPassage (F i) ((1-d)*F i 0)) = (1-d)*F i 0 ∧
      ∀ t ∈ Ico 0 (firstPassage (F i) ((1-d)*F i 0)), (1-d)*F i 0 < F i t := by
  obtain ⟨hp,hh,_⟩ := passageAge_spec hx hx' hd
  have h := ((hf 1 one_pos).tendsto_at (left_mem_Icc.mpr zero_le_one)).const_mul (1-d)
  rw [profile_origin hx hx',mul_one] at h
  exact passage_eventually hf h (uniform_strict hx hx') hp hh hc

end Quench.Thermal
end
