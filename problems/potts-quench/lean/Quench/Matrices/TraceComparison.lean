module

public import Quench.Matrices.TraceInterpolation
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A finite heat trace bound from a vertical family of transfers
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.TraceBound

open Real Potts.HarmonicBox

variable {a Y : ℝ} {z : ℂ}
  {ι : Type*} [Fintype ι] {w D : ι → ℝ} {f : ι → ℂ → ℂ} {p : ℝ}

theorem tilt_bound (ha : 0 < a) (hy : 0 < Y) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ j, DifferentiableOn ℂ (f j) (window a Y))
    (hf : ∀ j, ∀ z ∈ window a Y, ‖f j z‖ ≤ 1)
    (h : ∀ z ∈ window a Y, z.re = a → exp p * (∑ j, w j * ‖f j z‖) ≤ total w D)
    (hz : z ∈ window a Y) : ‖tilt a Y w D f p z‖ ≤ total w D := by
  have hdif : DifferentiableOn ℂ (tilt a Y w D f p) (closure (window a Y)) := by
    rw [show closure (window a Y) = window a Y from closed.closure_eq]
    exact tilt_diff a Y w D p hd
  refine Complex.norm_le_of_forall_mem_frontier_norm_le bounded hdif.diffContOnCl
    (fun z hz => ?_) (subset_closure hz)
  obtain ⟨hi,h₀|⟨hr,hl,hu⟩⟩ := weight_side ha hy hz
  · refine (estimate (D := D) hw p (fun j => hf j _ hi) h₀.ge (by rw [h₀]; norm_num)).trans ?_
    simp [h₀]
  refine (estimate (D := D) hw p (fun j => hf j _ hi) hl hu).trans ?_
  linarith [mul_le_mul_of_nonneg_left (h _ hi hr) hl]

theorem inward {g : ℂ → ℂ} {r d : ℝ} (ha : 0 < a) (hy : 0 < Y)
    (hd : HasDerivAt g (d:ℂ) 0) (h₀ : g 0 = (r:ℂ))
    (h : ∀ z ∈ window a Y, ‖g z‖ ≤ r) : d ≤ 0 := by
  have hd' : HasDerivAt g (d:ℂ) ((0:ℝ):ℂ) := by simpa using hd
  have hm := hd'.real_of_complex.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  rw [Complex.ofReal_re] at hm
  refine le_of_tendsto hm ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with x (hx : 0 < x) hx'
  have hz : (x:ℂ) ∈ window a Y :=
    ⟨by simpa using hx.le, by simpa using hx'.le, by simp [hy.le],by simp [hy.le]⟩
  have hh := (Complex.re_le_norm _).trans (h _ hz)
  simp only [smul_eq_mul,zero_add,Complex.ofReal_zero,h₀,Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx.le) (sub_nonpos.mpr hh)

/-- For nonnegative weights the heat sum of the slopes is controlled
by the largest weighted sum of transfer moduli on the opposite edge.
Eigenvalues can have zeros, even on that edge. -/
theorem compare {C : ℝ} (ha : 0 < a) (hy : 0 < Y) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ j, DifferentiableOn ℂ (f j) (window a Y))
    (hf : ∀ j, ∀ z ∈ window a Y, ‖f j z‖ ≤ 1)
    (h₀ : ∀ j, f j 0 = 1)
    (h₁ : ∀ j, HasDerivAt (f j) (-↑(slope a Y * D j) : ℂ) 0)
    (h : ∀ z ∈ window a Y, z.re = a → (∑ j, w j * ‖f j z‖) ≤ C) :
    total w D ≤ C := by
  by_contra! he
  have hc : 0 ≤ C := by
    refine le_trans (sum_nonneg (fun j _ => mul_nonneg (hw j) (norm_nonneg _)))
      (h a ?_ rfl)
    exact ⟨ha.le,le_rfl,by simp [hy.le],by simp [hy.le]⟩
  have hT : ∀ᶠ p : ℝ in 𝓝 0, exp p * C < total w D :=
    (show Continuous (fun p => exp p*C) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using he))
  obtain ⟨p,hp,(hp' : 0 < p)⟩ :=
    ((hT.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have hb (z : ℂ) := tilt_bound (z := z) (p := p) (D := D) ha hy hw hd hf (fun z hz hx =>
    (mul_le_mul_of_nonneg_left (h _ hz hx) (exp_pos p).le).trans hp.le)
  have hn := inward ha hy (tilt_deriv a Y w D p h₀ h₁) (tilt_zero a Y w D p h₀) hb
  exact hn.not_gt (mul_pos (hc.trans_lt he) (mul_pos (slope_pos ha hy) hp'))


/-- The exponent in the heat sum for the k-th power of a row. -/
def time (a Y : ℝ) (k : ℕ) := (k:ℝ) / slope a Y

theorem time_nonneg (ha : 0 < a) (hy : 0 < Y) (k : ℕ) : 0 ≤ time a Y k :=
  div_nonneg (Nat.cast_nonneg _) (slope_pos ha hy).le

theorem power {C : ℝ} (ha : 0 < a) (hy : 0 < Y) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ j, DifferentiableOn ℂ (f j) (window a Y))
    (hf : ∀ j, ∀ z ∈ window a Y, ‖f j z‖ ≤ 1)
    (h₀ : ∀ j, f j 0 = 1)
    (h₁ : ∀ j, HasDerivAt (f j) (-(D j:ℂ)) 0) (k : ℕ)
    (h : ∀ z ∈ window a Y, z.re = a → (∑ j, w j * ‖f j z‖^k) ≤ C) :
    (∑ j, w j * exp (-(time a Y k * D j))) ≤ C := by
  refine compare (D := fun j => time a Y k * D j) (f := fun j z => (f j z)^k)
    ha hy hw (fun j => (hd j).pow k) (fun j z hz =>
      by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hf j z hz) (n := k))
    (fun j => by simp [h₀]) ?_ (fun z hz hx => by simpa only [norm_pow] using h z hz hx)
  intro j
  have he : slope a Y * (time a Y k * D j) = k * D j := by
    rw [time,← mul_assoc,mul_div_cancel₀ _ (slope_pos ha hy).ne']
  rw [he]
  change HasDerivAt ((f j)^k) _ _
  simpa [h₀] using (h₁ j).pow k
end Quench.TraceBound
end
