module

public import Mbl.Heisenberg.Preparation.Step
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic continuation of the projection

The fixed point iteration converges geometrically even for complex
perturbations. On Hermitian inputs the spectral theorem identifies its
limit without choosing a basis inside a cluster.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator
open Filter
open scoped Topology

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A X : Mat ι} {e : ι → ℝ} {s : Finset ι} {δ r : ℝ}
    {U : Set ℂ} {F G : ℂ → Mat ι}

lemma diff_entry (h : DifferentiableOn ℂ F U) (i j : ι) :
    DifferentiableOn ℂ (fun z => F z i j) U :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiable.comp_differentiableOn h

lemma diff_matrix (h : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U) :
    DifferentiableOn ℂ F U := by
  have he : F = fun z => ∑ i, ∑ j, F z i j • (Matrix.single i j 1 : Mat ι) := by
    funext z
    ext a b
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  rw [he]
  refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
  exact (h i j).smul (differentiableOn_const _)

lemma diff_step (h : DifferentiableOn ℂ F U) (hg : DifferentiableOn ℂ G U)
    (e : ι → ℝ) (s : Finset ι) : DifferentiableOn ℂ (fun z => step e s (F z) (G z)) U := by
  apply diff_matrix
  intro i j
  simp only [step,Matrix.of_apply]
  by_cases hi : i ∈ s ↔ j ∈ s
  · simp only [ite_eq_left hi]
    by_cases h' : i ∈ s
    · simp only [h',↓reduceIte]
      exact (diff_entry (hg.mul hg) i j).neg
    simp only [h',↓reduceIte]
    exact diff_entry (hg.mul hg) i j
  simp only [hi,↓reduceIte]
  have hx : DifferentiableOn ℂ (fun z => select s + G z) U := (differentiableOn_const (select s)).add hg
  exact (diff_entry ((hx.mul h).sub (h.mul hx)) i j).div_const _

/-- Successive approximations to the correction. -/
def approx (e : ι → ℝ) (s : Finset ι) (A : Mat ι) : ℕ → Mat ι
  | 0 => 0
  | n+1 => step e s A (approx e s A n)

/-- Extension of the spectral projection to non-Hermitian perturbations.
At Hermitian matrices it agrees with the orthogonal spectral projection. -/
def projector (e : ι → ℝ) (s : Finset ι) (A : Mat ι) : Mat ι :=
  select s + limUnder atTop (approx e s A)

namespace Small

variable (h : Small A δ r) (hs : Separated e s δ)
include h hs

lemma approx_norm (n : ℕ) : ‖approx e s A n‖ ≤ r := by
  induction n with
  | zero => exact norm_zero.trans_le h.radius
  | succ n ih => exact h.bound hs ih

lemma geometric (n : ℕ) :
    dist (approx e s A n) (approx e s A (n+1)) ≤ r * (1/2:ℝ)^n := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,approx,dist_zero_left]
    exact h.approx_norm hs _
  | succ n ih =>
    rw [dist_eq_norm] at ih ⊢
    refine (h.lip hs (h.approx_norm hs n) (h.approx_norm hs (n+1))).trans ?_
    exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
      (by rw [pow_succ]; ring)

lemma approx_tendsto :
    Tendsto (approx e s A) atTop (𝓝 (limUnder atTop (approx e s A))) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ) < 1) (h.geometric hs)))

lemma projector_close : ‖projector e s A - select s‖ ≤ r := by
  rw [projector,add_sub_cancel_left]
  exact le_of_tendsto (h.approx_tendsto hs).norm (Eventually.of_forall (h.approx_norm hs))

lemma projector_norm : ‖projector e s A‖ ≤ 2 := by
  linarith [norm_le_norm_sub_add (projector e s A) (select s),h.projector_close hs,h.half,select_norm s]

lemma lim_eq (hfix : step e s A X = X) (hx : ‖X‖ ≤ r) :
    limUnder atTop (approx e s A) = X := by
  have h₁ (n : ℕ) : ‖approx e s A n - X‖ ≤ r * (1/2:ℝ)^n := by
    induction n with
    | zero => simpa [approx] using hx
    | succ n ih =>
      rw [approx,show step e s A (approx e s A n) - X = step e s A (approx e s A n) - step e s A X by rw [hfix]]
      refine (h.lip hs (h.approx_norm hs n) hx).trans ?_
      rw [pow_succ]; linarith
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul r
  rw [mul_zero] at h₂
  exact tendsto_nhds_unique (h.approx_tendsto hs)
    (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) h₁ h₂))

lemma spectral (f : Frame (realDiag e + A)) :
    projector e s A = f.projection (near e s δ f.E) := by
  let t := near e s δ f.E
  have hc : ‖f.projection t - select s‖ ≤ r := by
    have h' := projection_near f h.gap hs
    rw [add_sub_cancel_left] at h'
    exact h'.trans (h.close.trans (half_le_self h.radius))
  have hf : step e s A (f.projection t - select s) = f.projection t - select s := by
    apply step_fix hs h.gap
    · rw [add_sub_cancel,f.projection_sq]
    · rw [add_sub_cancel]
      exact f.projection_commute _
  rw [projector,h.lim_eq hs hf hc,add_sub_cancel]

lemma near_card (f : Frame (realDiag e + A)) :
    (near e s δ f.E).card = s.card := by
  apply f.card_eq_of_close (Frame.standard e)
  rw [projection_standard,← h.spectral hs f]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.projector_close hs) (by unfold dim; positivity))
    (by linarith [h.scaled])

end Small

lemma diff_projector (hU : IsOpen U) (h : DifferentiableOn ℂ F U) (hs : Separated e s δ)
    (hb : ∀ z ∈ U, Small (F z) δ r) :
    DifferentiableOn ℂ (fun z => projector e s (F z)) U := by
  have ht : TendstoUniformlyOn (fun n z => approx e s (F z) n)
      (fun z => limUnder atTop (approx e s (F z))) atTop U := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul r).div_const (1-1/2)
    rw [mul_zero,zero_div] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/2:ℝ) < 1)
      ((hb z hz).geometric hs) ((hb z hz).approx_tendsto hs) n).trans_lt hn
  refine (differentiableOn_const (select s)).add (ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => ?_) hU)
  induction n with
  | zero => exact differentiableOn_const 0
  | succ n ih => exact diff_step h ih e s

end Spectral

end Mbl.Heisenberg
