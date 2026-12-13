module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Propagation of smallness from a diameter

A holomorphic function bounded by C N on a disk and by C/N⁵ on the
real diameter is bounded by C/N² on a smaller disk. Apply the maximum
modulus principle separately on the two half disks after dividing by
the exponential of a quadratic polynomial. The resulting bound is
summable in N.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal.Disk

open Filter Set Metric
open scoped Topology

variable {R σ a C N : ℝ} {z : ℂ} {f : ℂ → ℂ}

private def half (R σ : ℝ) := {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ σ*z.im}

private lemma closed (R σ : ℝ) : IsClosed (half R σ) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))

private lemma boundary (h : z ∈ frontier (half R σ)) : ‖z‖ = R ∨ σ*z.im = 0 := by
  have hz := (closed R σ).frontier_subset h
  by_contra! hn
  have hr := lt_of_le_of_ne hz.1 hn.1
  have hs := lt_of_le_of_ne hz.2 (Ne.symm hn.2)
  refine h.2 (mem_interior_iff_mem_nhds.mpr ?_)
  have h₁ : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < R :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hr)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 z, 0 < σ*w.im :=
    (continuous_const.mul Complex.continuous_im).continuousAt.eventually (lt_mem_nhds hs)
  exact (h₁.and h₂).mono fun _ hw => ⟨hw.1.le,hw.2.le⟩

private def phase (R σ : ℝ) (z : ℂ) :=
  z^2 - ((2*R*σ:ℝ):ℂ) * Complex.I * z

private lemma phase_re (hσ : |σ| = 1) (hz : z ∈ half R σ) :
    (phase R σ z).re = ‖z‖^2 + 2*|z.im| * (R-|z.im|) := by
  have he : σ*z.im = |z.im| := by
    rw [← abs_of_nonneg hz.2,abs_mul,hσ,one_mul]
  rw [phase,sq,Complex.sub_re,Complex.mul_re,Complex.mul_re,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sq_norm,Complex.normSq_apply]
  linear_combination 2*R*he + 2*sq_abs z.im

private lemma phase_outer (hσ : |σ| = 1) (hz : z ∈ half R σ) :
    ‖z‖^2 ≤ (phase R σ z).re := by
  rw [phase_re hσ hz]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sub_nonneg.mpr ((Complex.abs_im_le_norm _).trans hz.1)))

private lemma phase_inner (hσ : |σ| = 1) (hz : z ∈ half R σ)
    (h : ‖z‖ ≤ R/8) : (phase R σ z).re ≤ R^2 / 2 := by
  have hi := (Complex.abs_im_le_norm z).trans h
  have hr := (norm_nonneg z).trans hz.1
  rw [phase_re hσ hz]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, mul_le_mul_of_nonneg_right hi hr]

private def damped (f : ℂ → ℂ) (a R σ : ℝ) (z : ℂ) :=
  f z / Complex.exp ((a:ℂ) * phase R σ z)

private lemma damped_norm (f : ℂ → ℂ) (a R σ : ℝ) (z : ℂ) :
    ‖damped f a R σ z‖ = ‖f z‖ / Real.exp (a * (phase R σ z).re) := by
  rw [damped,norm_div,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

private lemma damped_diff (hf : DifferentiableAt ℂ f z) (a R σ : ℝ) :
    DifferentiableAt ℂ (damped f a R σ) z := by
  have hp : DifferentiableAt ℂ (phase R σ) z := by unfold phase; fun_prop
  exact hf.div ((hp.const_mul (a:ℂ)).cexp) (Complex.exp_ne_zero _)

private lemma damped_boundary (hN : 1 ≤ N) (hc : 0 ≤ C) (hσ : |σ| = 1)
    (ha : 0 ≤ a) (he : Real.exp (a * R^2) = N^6)
    (h₁ : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ C*N)
    (h₂ : ∀ x : ℝ, |x| ≤ R → ‖f x‖ ≤ C/N^5)
    (h : z ∈ frontier (half R σ)) : ‖damped f a R σ z‖ ≤ C/N^5 := by
  have hz := (closed R σ).frontier_subset h
  have hp := zero_lt_one.trans_le hN
  have hφ := phase_outer hσ hz
  rw [damped_norm,div_le_iff₀ (Real.exp_pos _)]
  rcases boundary h with hr | hs
  · rw [hr] at hφ
    have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ ha)
    rw [he] at ht
    refine (h₁ z hz.1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity)))
    exact le_of_eq (by field_simp)
  · have h₀ : z.im = 0 := (mul_eq_zero.mp hs).resolve_left
      (by intro h; simp [h] at hσ)
    have hx : (z.re:ℂ) = z := Complex.ext rfl (by simp [h₀])
    have ht := h₂ z.re ((Complex.abs_re_le_norm z).trans hz.1)
    rw [hx] at ht
    refine ht.trans (le_mul_of_one_le_right (by positivity) ?_)
    exact Real.one_le_exp_iff.mpr (mul_nonneg ha ((sq_nonneg _).trans hφ))

private lemma inside (hR : 0 < R) (hN : 1 ≤ N) (hc : 0 ≤ C)
    (hd : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z)
    (h₁ : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ C*N)
    (h₂ : ∀ x : ℝ, |x| ≤ R → ‖f x‖ ≤ C/N^5) (hz : ‖z‖ ≤ R)
    {b : ℝ} (hb' : ∀ σ : ℝ, |σ| = 1 → z ∈ half R σ → (phase R σ z).re ≤ b) :
    ‖f z‖ ≤ C / N^5 * Real.exp (6 * Real.log N / R^2 * b) := by
  obtain ⟨σ,hσ,hs⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 ≤ σ*z.im := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1,by simp,by simpa using h⟩
    · exact ⟨-1,by simp,by simpa using h⟩
  let a := 6 * Real.log N / R^2
  have hp := zero_lt_one.trans_le hN
  have ha : 0 ≤ a := by
    unfold a
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hN)) (sq_nonneg _)
  have he : Real.exp (a * R^2) = N^6 := by
    rw [show a * R^2 = (↑(6:ℕ) : ℝ) * Real.log N by unfold a; push_cast; field_simp,
      Real.exp_nat_mul,Real.exp_log hp]
  have hcd : DifferentiableOn ℂ (damped f a R σ) (closure (half R σ)) := by
    rw [(closed _ _).closure_eq]
    exact fun w hw => (damped_diff (hd w hw.1) _ _ _).differentiableWithinAt
  have hb : Bornology.IsBounded (half R σ) :=
    (isBounded_closedBall (x := (0:ℂ)) (r := R)).subset fun w hw => by
      rw [mem_closedBall,dist_zero_right]; exact hw.1
  have hmem : z ∈ half R σ := ⟨hz,hs⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hcd.diffContOnCl
    (fun _ hw => damped_boundary hN hc hσ ha he h₁ h₂ hw) (subset_closure hmem)
  rw [damped_norm,div_le_iff₀ (Real.exp_pos _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb' σ hσ hmem) ha)) (by positivity))

/-- At a small fraction of the radius the loss depends linearly on
that fraction on the logarithmic scale. -/
theorem near_center (hR : 0 < R) (hN : 1 ≤ N) (hc : 0 ≤ C)
    (hd : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z)
    (h₁ : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ C*N^6)
    (h₂ : ∀ x : ℝ, |x| ≤ R → ‖f x‖ ≤ C)
    {q : ℝ} (hq : q ≤ 1) (hz : ‖z‖ ≤ R*q) :
    ‖f z‖ ≤ C * Real.exp (18*q*Real.log N) := by
  have hn := zero_lt_one.trans_le hN
  have hz' := hz.trans (mul_le_of_le_one_right hR.le hq)
  have hh := inside (C := C * N^5) hR hN (by positivity) hd
    (fun z h => by rw [mul_assoc,← pow_succ]; exact h₁ z h)
    (fun x h => by rw [mul_div_cancel_right₀ _ (by positivity)]; exact h₂ x h) hz'
    (b := 3 * R^2 * q) (by
      intro σ hσ h
      have hi := Complex.abs_im_le_norm z
      rw [phase_re hσ h]
      nlinarith [mul_le_mul_of_nonneg_right hz hR.le, mul_le_mul_of_nonneg_right hi hR.le,
        mul_le_mul_of_nonneg_left hz' (norm_nonneg z),sq_nonneg |z.im|])
  rwa [mul_div_cancel_right₀ _ (by positivity),
    show 6 * Real.log N / R^2 * (3*R^2*q) = 18*q*Real.log N by field_simp; ring] at hh

theorem interior_bound (hR : 0 < R) (hN : 1 ≤ N) (hc : 0 ≤ C)
    (hd : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z)
    (h₁ : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ C*N)
    (h₂ : ∀ x : ℝ, |x| ≤ R → ‖f x‖ ≤ C/N^5) (hz : ‖z‖ ≤ R/8) :
    ‖f z‖ ≤ C/N^2 := by
  have hp := zero_lt_one.trans_le hN
  have h := inside hR hN hc hd h₁ h₂ (show ‖z‖ ≤ R by linarith)
    (b := R^2/2) (fun _ hσ h => phase_inner hσ h hz)
  rw [show 6 * Real.log N / R^2 * (R^2/2) = (↑(3:ℕ) : ℝ) * Real.log N by
    push_cast; field_simp; ring, Real.exp_nat_mul,Real.exp_log hp] at h
  exact h.trans_eq (by field_simp)

end Mbl.Heisenberg.Thermal.Disk
