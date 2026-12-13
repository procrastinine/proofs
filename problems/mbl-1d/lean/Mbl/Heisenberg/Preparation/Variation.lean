module

public import Mbl.Heisenberg.Preparation.Fields
public import Mbl.Heisenberg.Preparation.Interpolation

/-!
# Field sensitivity of the core perturbation
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x y ω v : Sample} {a b : ℝ}
variable (P : CoreProblem u I M J) (h : Size u r J)

/-- A unit direction through a sample. -/
def Unit (J : Finset ℤ) (v : Sample) := ∀ z ∈ J, |v z| ≤ 1

lemma zero_unit (J : Finset ℤ) : Unit J 0 := by simp [Unit]

lemma axis_unit (J : Finset ℤ) (i : ℤ) : Unit J (axis i) := fun j _ => axis_le i j

lemma complex_norm_real (a : ℝ) : ‖(a:ℂ)‖ = |a| := by rw [Complex.norm_real,Real.norm_eq_abs]

include h

/-- The extra margin in the definition of the core allows a circle
of radius u⁻¹⁵⁰ for the Cauchy estimates. -/
lemma disk (hx : x ∈ P.domain) (hv : Unit J v) :
    ∃ F : ℂ → Op I, DifferentiableOn ℂ F (closedBall 0 (u^(-150:ℤ))) ∧
    (∀ z ∈ closedBall (0:ℂ) (u^(-150:ℤ)), ‖F z‖ ≤ u^(-900:ℤ)) ∧
    F 0 = P.V x ∧ ∀ t : ℝ, |t| ≤ u^(-150:ℤ) → x+t • v ∈ P.domain →
      F t = P.V (x+t • v) := by
  obtain ⟨F,hd,hb,he⟩ := P.V_along _ hx v hv
  have hu : u^(-150:ℤ) < (u^128)⁻¹ := by
    simpa only [zpow_neg,zpow_ofNat] using h.zlt (by decide : (-150:ℤ) < -128)
  have hc := closedBall_subset_ball hu (x := (0:ℂ))
  refine ⟨F,hd.mono hc,fun z hz => ?_,?_,fun t ht => he t (ht.trans_lt hu)⟩
  · rw [zpow_neg,zpow_ofNat]
    exact hb z (hc hz)
  · simpa using he 0 (by simpa using (h.zpos (-150)).trans hu) (by simpa)

lemma disk_slope {F : ℂ → Op I} (hd : DifferentiableOn ℂ F (closedBall 0 (u^(-150:ℤ))))
    (hb : ∀ z ∈ closedBall (0:ℂ) (u^(-150:ℤ)), ‖F z‖ ≤ u^(-900:ℤ)) :
    ∀ z ∈ closedBall (0:ℂ) (u^(-150:ℤ)), ‖dslope F 0 z‖ ≤ u^(-740:ℤ) := by
  intro z hz
  have hp := h.zpos (-150)
  refine (dslope_max_half hp hd hb (by rw [norm_zero]; positivity) hz).trans ?_
  rw [div_le_iff₀ hp, ← zpow_add₀ h.pos.ne']
  exact h.raise (by linarith [h.big]) (by decide)

lemma V_along_lip (hx : x ∈ P.domain) (hv : Unit J v)
    (ha : |a| ≤ u^(-150:ℤ)) (hy : x+a • v ∈ P.domain) :
    ‖P.V (x+a • v)-P.V x‖ ≤ u^(-740:ℤ) * |a| := by
  obtain ⟨F,hd,hb,h0,he⟩ := P.disk h hx hv
  rw [← he _ ha hy,← h0,← norm_dslope_identity,sub_zero,complex_norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right (disk_slope h hd hb _ (by
    rwa [mem_closedBall,dist_zero_right,complex_norm_real])) (abs_nonneg _)

/-- A first divided difference at a gives the linear part for all
smaller changes along the same line. -/
lemma V_line_error (hx : x ∈ P.domain) (hv : Unit J v)
    (ha : 0 < a) (ha' : a ≤ u^(-200:ℤ)) (hb : |b| ≤ a)
    (hy : x+a • v ∈ P.domain) (hz : x+b • v ∈ P.domain) :
    ‖P.V (x + b • v)-P.V x - (b:ℂ) •
      ((a:ℂ)⁻¹ • (P.V (x+a • v) - P.V x))‖ ≤ a * |b| := by
  obtain ⟨F,hd,hf,h0,he⟩ := P.disk h hx hv
  have hu := h.zpos (-150)
  have hh : 2 * a ≤ u^(-150:ℤ) :=
    (mul_le_mul_of_nonneg_left ha' (by norm_num : (0:ℝ) ≤ 2)).trans
      (h.raise (by linarith [h.big]) (by decide))
  have hm : ‖dslope (dslope F 0) (a:ℂ) (b:ℂ)‖ ≤ 1/2 := by
    refine (dslope_max_half hu (dslope_diff_half hu hd (by rw [norm_zero]; positivity))
      (disk_slope h hd hf) (by rw [complex_norm_real,abs_of_pos ha];linarith)
      (by rw [mem_closedBall,dist_zero_right,complex_norm_real]; linarith)).trans ?_
    rw [div_le_iff₀ hu]
    linarith [h.raise (by linarith [h.big] : 8 ≤ u) (by decide : (-740:ℤ) < -150)]
  have hda : |a| ≤ u^(-150:ℤ) := by rw [abs_of_pos ha]; linarith
  have hdb : |b| ≤ u^(-150:ℤ) := by linarith
  have hs : (a:ℂ)⁻¹ • (F a-F 0) = dslope F 0 (a:ℂ) := by
    rw [← sub_smul_dslope,sub_zero,inv_smul_smul₀]
    exact_mod_cast ha.ne'
  have ht : ‖dslope F 0 (b:ℂ) - dslope F 0 (a:ℂ)‖ ≤ a := by
    rw [← norm_dslope_identity]
    have ht : ‖(b:ℂ)-(a:ℂ)‖ ≤ 2*a := by
      refine (norm_sub_le _ _).trans ?_
      rw [complex_norm_real,complex_norm_real,abs_of_pos ha]
      linarith
    exact (mul_le_mul ht hm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← he _ hda hy,← he _ hdb hz,← h0,hs,← sub_smul_dslope,sub_zero,
    ← smul_sub,norm_smul,complex_norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

/-- Only fields on I and its adjacent middle spins M affect the
perturbation once the test has succeeded. -/
lemma V_lip (hx : x ∈ P.active) (hy : y ∈ P.domain) (ha : 0 ≤ a) (ha' : a ≤ u^(-200:ℤ))
    (hd : ∀ i ∈ I ∪ M, |y i-x i| ≤ a) :
    ‖P.V y-P.V x‖ ≤ u^(-740:ℤ) * a := by
  rcases ha.eq_or_lt with he|hp
  · subst a
    rw [P.V_congr y hy x (P.active_subset hx) (fun i hi =>
      sub_eq_zero.mp (abs_nonpos_iff.mp (hd i hi))),sub_self,norm_zero,mul_zero]
  let w := fun i => if i ∈ I ∪ M then (y i-x i)/a else 0
  have hw : Unit J w := by
    intro i _
    unfold w
    split
    · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
      exact hd _ ‹_›
    simp
  have ha₀ := (abs_of_pos hp).le.trans ha'
  have hz := P.near_domain hx (fun i hi => (field_displacement hw
    (show x+a • w = _ from rfl) i hi).trans ha₀)
  have he : P.V y = P.V (x+a • w) := by
    apply P.V_congr _ hy _ hz
    intro i hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,w,hi,↓reduceIte]
    field_simp
    ring
  rw [he]
  simpa only [abs_of_pos hp] using P.V_along_lip h (P.active_subset hx) hw
    (ha₀.trans (h.zle (by decide))) hz

end CoreProblem

end Rotation

end Mbl.Heisenberg
