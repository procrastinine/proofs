module

public import Quench.Three.Response.Grid

/-!
# First loss of a fixed fraction of the measured signal
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {κ T : ℝ} {L : ℕ → ℕ} {β p U : ℕ → ℝ}

open Thermal
variable {d : ℝ}

/-- The measured first passage and its limit. The signal can oscillate
on the way to this level. -/
def Passage (R : ℕ → ℝ → ℝ) (d : ℝ) : Prop :=
  let t := fun i => firstPassage (R i) ((1-d)*R i 0)
  Tendsto t atTop (𝓝 (passageAge x₀ d)) ∧
    ∀ᶠ i in atTop, 0 < t i ∧ R i (t i) = (1-d)*R i 0 ∧
      ∀ s ∈ Set.Ico 0 (t i), (1-d)*R i 0 < R i s

theorem passage_of_scaled {R : ℕ → ℝ → ℝ} {a : ℕ → ℝ} (hd : d ∈ Set.Ioo (0:ℝ) 1)
    (hr : LocallyUniform (fun i t => R i t / a i) (fun t => profile x₀ (0,t)))
    (ha : ∀ᶠ i in atTop, 0 < a i) (hc : ∀ᶠ i in atTop, Continuous (R i)) :
    Passage R d := by
  let F := fun i t => R i t / a i
  have hf : ∀ r : ℝ, 0 < r → TendstoUniformlyOn F (fun t => profile x₀ (0,t))
      atTop (Set.Icc 0 r) := fun r _ => hr _ isCompact_Icc
  have he : ∀ᶠ i in atTop, firstPassage (F i) ((1-d)*F i 0) =
      firstPassage (R i) ((1-d)*R i 0) := by
    filter_upwards [ha] with i hi
    simp only [firstPassage,F,← mul_div_assoc,div_le_div_iff_of_pos_right hi]
  refine ⟨(passageAge_limit (by norm_num) (by norm_num) hd hf).congr' he, ?_⟩
  have hu : ∀ᶠ i in atTop, Continuous (F i) := hc.mono fun _ h => h.div_const _
  filter_upwards [passageAge_eventually (by norm_num) (by norm_num) hd hf hu,
    he,ha] with i hi h hi'
  rw [h] at hi
  simpa only [F,← mul_div_assoc,div_left_inj₀ hi'.ne',div_lt_div_iff_of_pos_right hi'] using hi

theorem joint_passage (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    Passage (fun i t => deriv (Kubo.release (β i) 0 (β i*t/(2*π)) f (L i)) 0) d := by
  have hp : ∀ᶠ i in atTop, ∃ j : ℤ, (0:ℝ) * L i = 2*π*j :=
    .of_forall fun _ => ⟨0,by simp⟩
  refine passage_of_scaled hd (joint_compact hf hv hβ hl
    (p := fun _ => 0) (κ := 0) (by simp) hp) ?_ ?_
  · filter_upwards [scale_pos hf hv hβ,(finite_static hf hv hβ hl).eventually
      (lt_mem_nhds zero_lt_one)] with i hi h
    exact (div_pos_iff_of_pos_right hi).mp h
  · filter_upwards [ring_nonzero hβ hl,hp] with i hi h
    let : NeZero (L i) := ⟨hi.ne'⟩
    simp_rw [fun t => (Kubo.derivative (β i) hf h t).deriv]
    exact (Thermal.cosine_trace _).continuous.const_mul _

theorem line_passage (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop) (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    Passage (fun i t => Kubo.lineResponse (β i) 0 t f) d := by
  refine passage_of_scaled (a := fun i => susceptibility (β i) f) hd ?_ ?_ ?_
  · refine (locallyUniform_iff (profile_trace (by norm_num : 0 < x₀)
      (by norm_num) 0).continuous).mpr ?_
    exact fun _ _ ht => line_quench hf hv hβ (p := fun _ => 0) (by simp) ht
  · filter_upwards [scale_pos hf hv hβ,(susceptibility_limit hf hv hβ).eventually
      (lt_mem_nhds zero_lt_one)] with i hi h
    exact (div_pos_iff_of_pos_right hi).mp h
  · exact .of_forall fun _ => (Thermal.cosine_trace _).continuous.const_mul _

end Quench.Potts.Three.Magnetic
end
