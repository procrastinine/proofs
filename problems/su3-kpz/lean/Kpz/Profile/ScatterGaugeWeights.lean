import Kpz.Profile.ScatterGaugeSpins

/-!
# Recovering the velocity from a weighted cut

The observed coordinates are embedded in a longer word. Every
coordinate outside the observation has the same coefficient in each
of its suffixes. Subtracting a reference cut with those coefficients
therefore leaves only interactions within the observation.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Finset
namespace Kpz.Profile.Gauge

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [NormedRing E] [NormedAlgebra ℝ E]

def inList (L : List ι) (j : ι) : ℝ := if j ∈ L then 1 else 0

def mix (w : ι → ℝ) (X : ι → E) := ∑ j, w j • X j

lemma mix_inList {L : List ι} (hl : L.Nodup) (X : ι → E) :
    mix (inList L) X = (L.map X).sum := by
  simp only [mix,inList,ite_smul,one_smul,zero_smul,← Finset.sum_filter]
  have he : (Finset.univ.filter (fun j => j ∈ L)) = L.toFinset := by ext;simp
  rw [he,List.sum_toFinset X hl]

lemma mix_sub (w v : ι → ℝ) (X : ι → E) :
    mix w X - mix v X = mix (fun j => w j - v j) X := by
  simp only [mix,←Finset.sum_sub_distrib,sub_smul]

lemma turn_mix (w : ι → ℝ) (X : ι → E) (A : E) :
    turn A (mix w X) = mix w (fun j => turn A (X j)) := by
  simp only [turn,mix,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    ←Finset.sum_sub_distrib,smul_sub]

lemma mix_restrict {g : κ → ι} (hg : Function.Injective g) {w : ι → ℝ}
    (hw : ∀ j ∉ Set.range g, w j = 0) (X : ι → E) :
    mix w X = mix (w ∘ g) (X ∘ g) := by
  exact (Fintype.sum_of_injective g hg _ _ (fun j hj => by rw [hw j hj,zero_smul])
    (fun _ => rfl)).symm

/-- A weighted cut through the observed part of the word. -/
structure CutWeights (L : List ι) (g : κ → ι) (w : ι → ℝ) : Prop where
  nodup : L.Nodup
  injection : Function.Injective g
  weights : ∀ j, w j ∈ Set.Icc 0 1
  fixed : ∀ i j, j ∉ Set.range g → inList (after (g i) L) j = w j

def coeffs (L : List ι) (g : κ → ι) (w : ι → ℝ) (i j : κ) :=
  inList (after (g i) L) (g j) - w (g j)

namespace CutWeights
variable {L : List ι} {g : κ → ι} {w : ι → ℝ} (h : CutWeights L g w)
include h

lemma coeffs_le (i j : κ) : |coeffs L g w i j| ≤ 1 := by
  have hw := h.weights (g j)
  unfold coeffs inList
  rw [abs_le]
  split <;> constructor <;> linarith [hw.1,hw.2]

lemma decompose (X : ι → E) (i : κ) :
    mix (inList (after (g i) L)) X =
      mix w X + mix (coeffs L g w i) (X ∘ g) := by
  rw [add_comm,←sub_eq_iff_eq_add,mix_sub]
  exact mix_restrict h.injection (fun j hj => sub_eq_zero.mpr (h.fixed i j hj)) X

lemma velocity_eq {R : ℝ} (hr : 0 < R) (X : ι → E) (b : κ → ℝ) (i : κ) :
    velocity R (coeffs L g w) b (mix w X) (fun j => R⁻¹ • X (g j)) i =
      turn (R⁻¹ • X (g i)) (mix (inList (after (g i) L)) X) + b i • R⁻¹ • X (g i) := by
  classical
  rw [h.decompose,turn_add_right,velocity,add_right_comm _ (b i • _)]
  have e : R • interaction (coeffs L g w) (fun j => R⁻¹ • X (g j)) i =
      turn (R⁻¹ • X (g i)) (mix (coeffs L g w i) (X ∘ g)) := by
    rw [interaction,Finset.smul_sum,turn_mix,mix]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm R,turn_smul_right,smul_smul R,mul_inv_cancel₀ hr.ne',one_smul]
    rfl
  rw [e]

end CutWeights
end Kpz.Profile.Gauge
