module

public import Mbl.Heisenberg.Preparation.Groups

/-!
# Testing energy and velocity separation along one line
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

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x v y : Sample}
    (P : CoreProblem u I M J) (h : Size u r J)
    {s : Finset (Config I)}

def profile (r : ℕ) (x v : Sample) (s : Finset (Config I)) (y : Sample) : ℂ :=
  test s.card (projector (classicalLevels u I x) s
    (P.scaled y - realDiag (classicalLevels u I x))) (P.scaled y) (P.probe r v y)

include h

lemma matrix_half (hx : x ∈ P.active) {A : Op I}
    (ha : ‖A-realDiag (classicalLevels u I x)‖ ≤ u^(-500:ℤ)) : ‖A‖ ≤ 1/2 := by
  have ht := h.raise (by linarith [h.big] : 2 ≤ u) (by decide : (-2:ℤ) < 0)
  rw [zpow_zero] at ht
  exact (norm_le_norm_sub_add _ (realDiag (classicalLevels u I x))).trans
    ((h.add_le ha (P.base_norm h hx) (by decide : (-500:ℤ) < -2) (by decide)).trans
      (by linarith))

lemma real_close (hx : x ∈ P.active) (hv : Unit J v) {t : ℝ} (ht : |t| ≤ 1) :
    ‖P.scaled (line u x v t)-realDiag (classicalLevels u I x)‖ ≤ u^(-500:ℤ) := by
  obtain ⟨A,_,hb,he⟩ := P.analytic_matrix h hx hv
  rw [← he t ht]
  exact hb _ (by rw [mem_ball,dist_zero_right,complex_norm_real]
                 exact ht.trans_lt ((zpow_zero u).ge.trans_lt (h.zlt (by decide))))

lemma analytic_profile (hx : x ∈ P.active) (hv : Unit J v)
    (hs : Separated (classicalLevels u I x) s (u^(-400:ℤ))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 (u^(40:ℤ))) ∧
      (∀ z ∈ ball (0:ℂ) (u^(40:ℤ)),
        ‖F z‖ ≤ ((s.card:ℝ)*s.card * (10*(dim (Config I))^2))^(s.card*s.card)) ∧
      ∀ t : ℝ, |t| ≤ 1 → F t = P.profile r x v s (line u x v t) := by
  obtain ⟨A,hA,hb,he⟩ := P.analytic_matrix h hx hv
  obtain ⟨B,hB,hc,hf⟩ := P.analytic_probe h hx hv
  let e := classicalLevels u I x
  let Z := fun z => A z - realDiag e
  have hz : DifferentiableOn ℂ Z (ball 0 (u^(40:ℤ))) :=
    hA.sub (differentiableOn_const _)
  have hd (z) (hz' : z ∈ ball (0:ℂ) (u^(40:ℤ))) :
      Small (Z z) (u^(-400:ℤ)) (u^(-30:ℤ)) :=
    h.small (h.dim_le P.left_subset) (hb _ hz') (by decide) (by decide)
  refine ⟨_,diff_test s.card (diff_projector isOpen_ball hz hs hd) hA hB,?_,?_⟩
  · intro z hzz
    exact test_bound _ ((hd _ hzz).projector_norm hs)
      ((P.matrix_half h hx (hb _ hzz)).trans (by norm_num)) (hc _ hzz)
  intro t ht
  unfold Z
  rw [he t ht,hf t ht]
  rfl

lemma small_real (hx : x ∈ P.active) (hv : Unit J v) {t : ℝ} (ht : |t| ≤ 1) :
    Small (P.scaled (line u x v t)-realDiag (classicalLevels u I x))
      (u^(-400:ℤ)) (u^(-30:ℤ)) :=
  h.small (h.dim_le P.left_subset) (P.real_close h hx hv ht) (by decide) (by decide)

lemma profile_lower (hx : x ∈ P.active) (hv : Direction u I J v)
    (hs : Separated (classicalLevels u I x) s (u^(-400:ℤ))) :
    ∃ t : ℝ, |t| ≤ 1 ∧
      (u^(-1000:ℤ))^(degreeCost s.card) ≤ ‖P.profile r x v s (line u x v t)‖ := by
  obtain ⟨t,ht,f,hf⟩ := P.anchor h hx hv
  obtain ⟨he,hc⟩ := (P.small_real h hx hv.1 ht).compare f hs
  refine ⟨t,ht,?_⟩
  rw [profile,he]
  exact f.test_lower hc (h.zpos _).le (h.zunit (by decide))
    (fun i _ j _ hij => (hf i j hij).1) (fun i _ j _ hij => (hf i j hij).2)

lemma scaled_failure (hy : y ∈ P.domain) (hn : ¬ P.Good r v y) :
    ∃ f : P.ScaledFrame y, ∃ i j, i ≠ j ∧
      min |f.E i-f.E j| ‖f.slope (P.probe r v y) i-f.slope (P.probe r v y) j‖ ≤
      u^(-(corePower r:ℤ)) := by
  let g := Frame.ofHermitian (P.matrix_hermitian hy)
  have hn' : ¬ P.Regular r y v g := fun hr => hn ⟨_,hr⟩
  unfold Regular at hn'
  push Not at hn'
  obtain ⟨i,j,hij,hij'⟩ := hn'
  refine ⟨g.rescale (scale u),i,j,hij,?_⟩
  have hs : scale u ≤ 1 := h.zunit (by decide)
  by_cases hm : u^(-(corePower r:ℤ)) ≤ |g.E i-g.E j|
  · refine (min_le_right _ _).trans ?_
    unfold scaled probe
    rw [Frame.slope_rescale,Frame.slope_rescale,← mul_sub,norm_mul,complex_norm_real,
      abs_of_pos (scale_pos h)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (hij' hm).le
  refine (min_le_left _ _).trans ?_
  change |scale u * g.E i - scale u * g.E j| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (scale_pos h)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (lt_of_not_ge hm).le

lemma profile_upper (hx : x ∈ P.active) (hv : Unit J v) (g : Groups u r I x)
    {t : ℝ} (ht : |t| ≤ 1) (hn : ¬ P.Good r v (line u x v t)) :
    ∃ p, ‖P.profile r x v (g.pair p) (line u x v t)‖ ≤ u^(-(corePower r:ℤ)) := by
  obtain ⟨f,i,j,hij,hh⟩ := P.scaled_failure h
    (P.line_mem h hx hv (line_radius h ht)) hn
  have hd := P.small_real h hx hv ht
  obtain ⟨p,hi,hj⟩ := g.covers f hd i j
  obtain ⟨he,hc⟩ := hd.compare f (g.gap p)
  refine ⟨p,?_⟩
  rw [profile,he]
  exact (f.test_upper hc (P.matrix_half h hx (P.real_close h hx hv ht))
    (P.probe_norm h hx hv (line_radius h ht)) hi hj hij).trans hh

end CoreProblem

end Rotation

end Mbl.Heisenberg
