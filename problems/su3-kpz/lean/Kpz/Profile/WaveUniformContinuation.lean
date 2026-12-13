module

public import Kpz.Profile.WaveUniformLarge
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville

/-!
# Analytic continuation of both spectral variables together

A real-diameter estimate for an analytic function on the unit disk
retains three quarters of its decay at `13i/100`. To use it on the
bidisk, a single complex affine line moves both arguments off their
real diameters at once.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

private def upperDisk : Set ℂ := ball 0 1 ∩ {w : ℂ | 0 < w.im}

private lemma upperDisk_open : IsOpen upperDisk :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

private lemma upperDisk_closed {w : ℂ} (h : w ∈ closure upperDisk) :
    ‖w‖ ≤ 1 ∧ 0 ≤ w.im := by
  have hh : upperDisk ⊆ closedBall 0 1 ∩ {w : ℂ | 0 ≤ w.im} :=
    fun w ht => ⟨ball_subset_closedBall ht.1,show 0 ≤ w.im from (show 0 < w.im from ht.2).le⟩
  have he := closure_minimal hh (isClosed_closedBall.inter
    (isClosed_le continuous_const Complex.continuous_im)) h
  exact ⟨by simpa only [mem_closedBall,dist_zero_right] using he.1,he.2⟩

private lemma upperDisk_boundary {w : ℂ} (h : w ∈ frontier upperDisk) :
    w.im = 0 ∨ ‖w‖ = 1 := by
  obtain ⟨hw,hi⟩ := upperDisk_closed (frontier_subset_closure h)
  by_cases hx : w.im = 0
  · exact Or.inl hx
  right
  apply hw.eq_or_lt.resolve_right
  intro hlt
  have hu : w ∈ upperDisk := ⟨by simpa only [mem_ball,dist_zero_right] using hlt,
    lt_of_le_of_ne hi (Ne.symm hx)⟩
  exact h.2 (upperDisk_open.interior_eq.symm ▸ hu)

private def barrier (t : ℝ) (w : ℂ) :=
  Complex.exp (-(t:ℂ)*(w^2 - 2*Complex.I*w))

private lemma barrier_norm (t : ℝ) (w : ℂ) :
    ‖barrier t w‖ = exp (-t*(2*w.im+w.re^2-w.im^2)) := by
  rw [barrier,Complex.norm_exp]
  congr 1
  norm_num [pow_two,Complex.mul_re,Complex.mul_im]
  left
  ring

private lemma barrier_boundary {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (hw : ‖w‖ = 1) (hi : 0 ≤ w.im) :
    ‖barrier t w‖ ≤ exp (-t) := by
  have hu : w.im ≤ 1 := by
    exact (le_trans (le_abs_self _) (Complex.abs_im_le_norm w)).trans_eq hw
  have hh := Complex.sq_norm w
  rw [hw,Complex.normSq_apply] at hh
  rw [barrier_norm]
  apply Real.exp_le_exp.mpr
  have hs : 1 ≤ 2*w.im+w.re^2-w.im^2 := by nlinarith only [hh,hi,hu]
  simpa only [mul_one] using mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr ht)

def depth : ℝ := 13/100

/-- A maximum principle estimate on the upper half of the unit disk. -/
theorem diameter_bound {f : ℂ → ℂ} {M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hc : ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ M)
    (hr : ∀ w, ‖w‖ ≤ 1 → w.im = 0 → ‖f w‖ ≤ M * exp (-t)) :
    ‖f ((depth:ℂ)*Complex.I)‖ ≤ M * exp (-(3/4)*t) := by
  let g := fun w => f w * barrier t w
  have hg : DiffContOnCl ℂ g upperDisk := by
    apply DifferentiableOn.diffContOnCl
    refine DifferentiableOn.mul (hf.mono ?_) ?_
    · intro w hw
      simpa only [mem_closedBall,dist_zero_right] using (upperDisk_closed hw).1
    · unfold barrier
      fun_prop
  have hb (w : ℂ) (hw : w ∈ frontier upperDisk) : ‖g w‖ ≤ M * exp (-t) := by
    obtain ⟨hu,hi⟩ := upperDisk_closed (frontier_subset_closure hw)
    rw [show g w = f w * barrier t w from rfl,norm_mul]
    rcases upperDisk_boundary hw with h|h
    · apply le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hr w hu h)
      rw [barrier_norm,h,Real.exp_le_one_iff]
      simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg w.re)
    exact mul_le_mul (hc w hu) (barrier_boundary ht h hi) (norm_nonneg _) hM
  have hw : (depth:ℂ)*Complex.I ∈ closure upperDisk := by
    apply subset_closure
    refine ⟨?_,?_⟩
    · norm_num [mem_ball,depth,Complex.norm_real,Real.norm_eq_abs]
    · change 0 < ((depth:ℂ)*Complex.I).im
      norm_num [depth]
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset (inter_subset_left (s := ball (0:ℂ) 1))) hg hb hw
  unfold g at he
  rw [norm_mul,barrier_norm] at he
  norm_num [depth] at he ⊢
  refine (le_div_iff₀ (by positivity)).mpr he |>.trans ?_
  rw [mul_div_assoc,← Real.exp_sub]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) hM

/-- A point reached on the affine complex line through its real part. -/
def reachable (u : ℂ) : Prop := |u.re| + |u.im|/depth ≤ 1

private def travel (u w : ℂ) : ℂ := u.re + w*(u.im/depth:ℝ)

private lemma travel_bound {u w : ℂ} (hu : reachable u) (hw : ‖w‖ ≤ 1) :
    ‖travel u w‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_div,abs_of_pos (by norm_num [depth] : 0 < depth)]
  exact (add_le_add le_rfl (mul_le_of_le_one_left
    (div_nonneg (abs_nonneg _) (by norm_num [depth])) hw)).trans hu

private lemma travel_real (u : ℂ) {w : ℂ} (h : w.im = 0) :
    (travel u w).im = 0 := by simp [travel,h]

private lemma travel_reaches (u : ℂ) : travel u ((depth:ℂ)*Complex.I) = u := by
  rw [travel,Complex.ofReal_div,
    show (depth:ℂ) * Complex.I * ((u.im:ℂ) / depth) = u.im * Complex.I by
      have hd : (depth:ℂ) ≠ 0 := by norm_num [depth]
      field_simp]
  exact Complex.re_add_im u

theorem simultaneous_continuation {F : ℂ × ℂ → ℂ} {M d : ℝ} {u v : ℂ}
    (hM : 0 ≤ M) (hd : 1 ≤ d) (hf : DifferentiableOn ℂ F (closedBall 0 1))
    (hc : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖F (a,b)‖ ≤ M)
    (hr : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → a.im = 0 → b.im = 0 →
      ‖F (a,b)‖ ≤ M * d^(-(199/100:ℝ)))
    (hu : reachable u) (hv : reachable v) :
    ‖F (u,v)‖ ≤ M * d^(-(597/400:ℝ)) := by
  let t := (199/100) * log d
  have hp : 0 < d := zero_lt_one.trans_le hd
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (Real.log_nonneg hd)
  let G := fun w => (travel u w,travel v w)
  have hg : DifferentiableOn ℂ G (closedBall 0 1) := by unfold G travel; fun_prop
  have hmap : MapsTo G (closedBall 0 1) (closedBall 0 1) := by
    intro w hw
    simp only [mem_closedBall,dist_zero_right] at hw ⊢
    rw [Prod.norm_def,max_le_iff]
    exact ⟨travel_bound hu hw,travel_bound hv hw⟩
  have hh := diameter_bound (f := F ∘ G) hM ht (hf.comp hg hmap)
    (fun w hw => hc _ _ (travel_bound hu hw) (travel_bound hv hw))
    (fun w hw hi => (hr _ _ (travel_bound hu hw) (travel_bound hv hw)
      (travel_real u hi) (travel_real v hi)).trans_eq (by
        rw [Real.rpow_def_of_pos hp]; unfold t; ring_nf))
  simp only [Function.comp_apply,G,travel_reaches] at hh
  exact hh.trans_eq (by rw [Real.rpow_def_of_pos hp]; unfold t; ring_nf)

end Kpz.Profile.UniformColour.Certificate
