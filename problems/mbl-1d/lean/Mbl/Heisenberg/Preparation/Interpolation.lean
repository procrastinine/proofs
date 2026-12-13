module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mbl.Memory.Bounds

/-!
# Quantitative interpolation of bounded holomorphic functions

For uniform fields one can average over finitely many translations along
a single direction. The required counting estimate follows from iterating
the maximum modulus principle on difference quotients.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator
open Metric Filter
open scoped Topology

namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {x y : ℂ} {R M L a : ℝ}

lemma dslope_diff_half (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hx : ‖x‖ ≤ R/2) : DifferentiableOn ℂ (dslope f x) (closedBall 0 R) := by
  have hu : x ∈ ball (0:ℂ) R := by rw [mem_ball,dist_zero_right]; linarith
  exact (Complex.differentiableOn_dslope (mem_of_superset (isOpen_ball.mem_nhds hu)
    ball_subset_closedBall)).mpr hf

lemma dslope_diff (hR : 2 ≤ R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hx : ‖x‖ ≤ 1) : DifferentiableOn ℂ (dslope f x) (closedBall 0 R) :=
  dslope_diff_half (by linarith) hf (by linarith)

omit [CompleteSpace E] in
lemma norm_dslope_identity (f : ℂ → E) (x y : ℂ) :
    ‖y-x‖ * ‖dslope f x y‖ = ‖f y-f x‖ := by
  rw [← norm_smul,sub_smul_dslope]

/-- A difference quotient removes one small value. The cost on the
outer circle is bounded by the reciprocal of the available radius. -/
lemma dslope_max_half (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hm : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M) (hx : ‖x‖ ≤ R/2)
    (hy : y ∈ closedBall (0:ℂ) R) : ‖dslope f x y‖ ≤ 4 * M / R := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    (isClosed_closedBall.diffContOnCl_iff.mpr (dslope_diff_half hR hf hx)) ?_ (subset_closure hy)
  intro z hz
  have he := mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hz)
  have hx' : x ∈ closedBall (0:ℂ) R := by simp only [mem_closedBall,dist_zero_right]; linarith
  have hz' := sphere_subset_closedBall (frontier_closedBall_subset_sphere hz)
  have h₁ : R ≤ 2 * ‖z-x‖ := by linarith [norm_le_norm_sub_add z x]
  apply (le_div_iff₀ (by linarith : 0 < R)).mpr
  linarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (dslope f x z)),norm_dslope_identity f x z,
    norm_sub_le (f z) (f x),hm z hz',hm x hx']

lemma dslope_max (hR : 2 ≤ R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hm : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M) (hx : ‖x‖ ≤ 1)
    (hy : y ∈ closedBall (0:ℂ) R) : ‖dslope f x y‖ ≤ 4 * M / R :=
  dslope_max_half (by linarith) hf hm (by linarith) hy

/-- Interpolation at finitely many separated points in a unit disc.
The estimate is insensitive to how the points were selected. -/
theorem interpolation {α : Type*} {S : Finset α} {z : α → ℂ} (hR : 2 ≤ R) (hL : 1 ≤ L)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ L * ‖z i - z j‖)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hm : ∀ t ∈ closedBall (0:ℂ) R, ‖f t‖ ≤ M)
    (ha : 0 ≤ a) (hs : ∀ i ∈ S, ‖f (z i)‖ ≤ a) (hy : ‖y‖ ≤ 1) :
    ‖f y‖ ≤ (5*L)^S.card * a + (8/R)^S.card * M := by
  classical
  have hy' : y ∈ closedBall (0:ℂ) R := by simp only [mem_closedBall,dist_zero_right]; linarith
  induction S using Finset.induction_on generalizing f M a with
  | empty => simpa using (hm y hy').trans (le_add_of_nonneg_left ha)
  | @insert i S hi ih =>
    have h0 : 0 < L := by linarith
    have hh := hz i (mem_insert_self _ _)
    have h₁ := hs i (mem_insert_self _ _)
    have hb (j) (hj : j ∈ S) : ‖dslope f (z i) (z j)‖ ≤ 2*L*a := by
      have hj' : j ∈ insert i S := mem_insert_of_mem hj
      have hp := hd j hj' i (mem_insert_self _ _) (by rintro rfl; contradiction)
      have hsub := (norm_sub_le (f (z j)) (f (z i))).trans (add_le_add (hs j hj') h₁)
      rw [← norm_dslope_identity] at hsub
      linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (dslope f (z i) (z j))),
        mul_le_mul_of_nonneg_left hsub h0.le]
    have hc := ih (fun j hj => hz j (mem_insert_of_mem hj))
      (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (dslope_diff hR hf hh) (fun _ => dslope_max hR hf hm hh) (by positivity) hb
    have hdist : ‖y-z i‖ ≤ 2 := by linarith [norm_sub_le y (z i)]
    have hw := mul_le_mul hdist hc (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    rw [norm_dslope_identity] at hw
    have hl : a ≤ (5*L)^S.card * L * a :=
      le_mul_of_one_le_left ha (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith)) hL)
    rw [card_insert_of_notMem hi,pow_succ,pow_succ]
    rw [show 4*M/R = (8/R)*M/2 by ring] at hw
    linarith [norm_le_norm_sub_add (f y) (f (z i))]

/-- If f is appreciable somewhere, its sufficiently small values
cannot contain k well-separated points. -/
theorem sparse {α : Type*} {S : Finset α} {z : α → ℂ} {k : ℕ}
    (hR : 2 ≤ R) (hL : 1 ≤ L) (hz : ∀ i ∈ S, ‖z i‖ ≤ 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ L * ‖z i-z j‖)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hm : ∀ t ∈ closedBall (0:ℂ) R, ‖f t‖ ≤ M)
    (ha : 0 ≤ a) (hs : ∀ i ∈ S, ‖f (z i)‖ ≤ a) (hy : ‖y‖ ≤ 1)
    (hl : (5*L)^k * a + (8/R)^k * M < ‖f y‖) : S.card < k := by
  by_contra! h
  obtain ⟨T,hT,he⟩ := exists_subset_card_eq h
  have h' := interpolation (S := T) (z := z) hR hL (fun i hi => hz i (hT hi))
    (fun i hi j hj => hd i (hT hi) j (hT hj)) hf hm ha (fun i hi => hs i (hT hi)) hy
  rw [he] at h'
  exact hl.not_ge h'

end Spectral

end Mbl.Heisenberg
