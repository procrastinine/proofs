import Kpz.Profile.SharpWindow
import Kpz.Transport.MomentumClipped

/-!
# Recovering a matching current lower bound

A normalized current interval bound controls the whole outer part
of the clipped integral. At a smaller fixed fraction of the radius,
the microscopic lower bound on the clipped integral then forces
positive mass inside the original interval.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma clipped_inner_outer (μ : Measure ℝ) [IsFiniteMeasure μ] {v h : ℝ}
    (hv : 0 < v) (hh : 0 < h) :
    clippedCurrent μ h ≤ psi μ v / h + clippedCurrent μ v := by
  let f : ℝ → ℝ := (Icc (-v) v).indicator (fun _ => h⁻¹)
  have hi : Integrable f μ := (integrable_const _).indicator measurableSet_Icc
  have he : (∫ w, f w ∂μ) = psi μ v / h := by
    unfold f
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,
      div_eq_mul_inv]
    rfl
  rw [← he, clippedCurrent, clippedCurrent, ← integral_add hi (integrable_clippedInv _ hv)]
  apply integral_mono (integrable_clippedInv _ hh) (hi.add (integrable_clippedInv _ hv))
  intro w
  simp only [Pi.add_apply,f,indicator_apply,mem_Icc,←abs_le]
  split
  · exact (clippedInv_le hh w).trans (le_add_of_nonneg_right (clippedInv_nonneg v w))
  · next hn =>
      simp only [zero_add,clippedInv,max_eq_right (le_of_not_ge hn)]
      exact inv_anti₀ (hv.trans (not_le.mp hn)) (le_max_right _ _)

variable {C : ℝ}

lemma CurrentUpper.clipped (h : CurrentUpper q C) (hc : 0 ≤ C)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (k : ℝ) {v : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1) :
    clippedCurrent (Ik q k) v ≤ (3*C+2) / v^(1/3:ℝ) := by
  have he := clipped_slice_le (Ik q k) hv hv' hc (fun t ht => h k t (hv.trans ht.1))
  have hu := clipped_total_le _ (Ik_univ hH h0 ht k) (by norm_num : (0:ℝ) < 1)
  rw [add_div]
  apply he.trans
  apply add_le_add le_rfl
  exact hu.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Real.rpow_le_one hv.le hv' (by norm_num)))

lemma recover_power {μ : Measure ℝ} [IsFiniteMeasure μ] {x a B : ℝ}
    (hx : 0 < x) (ha : 0 < a)
    (hi : (2*B)/x ≤ clippedCurrent μ ((a*x)^3))
    (ho : clippedCurrent μ (x^3) ≤ B / x) :
    B * a^3 * x^2 ≤ psi μ (x^3) := by
  have h := (hi.trans (clipped_inner_outer μ (pow_pos hx 3)
    (pow_pos (mul_pos ha hx) 3))).trans (add_le_add le_rfl ho)
  field_simp at h
  linarith

/-- Uniform lower and upper bounds with fixed constants, up to a fixed
multiple of the three-halves frequency scale. -/
def CurrentLower (q : Matrix (Fin d) (Fin d) ℂ) (c δ : ℝ) : Prop :=
  ∀ k v : ℝ, 0 < v → v ≤ 1 → Dk k ≤ δ * v^(2/3:ℝ) →
    c * v^(2/3:ℝ) ≤ psi (Ik q k) v

theorem CurrentUpper.lower (h : CurrentUpper q C) (hc : 0 ≤ C) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ CurrentLower q c δ := by
  let B := 3*C+2
  let a := csharp d / (2*B)
  have hb : 2 ≤ B := by unfold B; linarith
  have hb' : 0 < B := by linarith
  have hs := csharp_pos d
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < 2*B)).mpr
    ((csharp_le_one d).trans (by linarith))
  refine ⟨B*a^3, a^2/2, by positivity, by positivity, fun k v hv hv1 hk => ?_⟩
  let x := v^(1/3:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hv _
  have hx1 : x ≤ 1 := Real.rpow_le_one hv.le hv1 (by norm_num)
  have hx2 : x^2 = v^(2/3:ℝ) := by
    unfold x; rw [← Real.rpow_mul_natCast hv.le]; norm_num
  have hx3 : x^3 = v := by
    unfold x; rw [← Real.rpow_mul_natCast hv.le]; norm_num
  have hax := mul_pos ha hx
  have hcut : (2 * Dk k)^(3/2:ℝ) ≤ (a*x)^3 := by
    have hu : 2 * Dk k ≤ (a*x)^2 := by rw [mul_pow,hx2]; linarith
    refine (Real.rpow_le_rpow (mul_nonneg (by norm_num) (Dk_nonneg k)) hu
      (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hax.le]
    norm_num
  have hsmall : (a*x)^3 ≤ 1 :=
    pow_le_one₀ hax.le ((mul_le_of_le_one_left hx.le ha').trans hx1)
  have hi := momentum_clipped_lower hd hH h0 ht (pow_pos hax 3) hsmall hcut
  rw [←Real.rpow_natCast_mul hax.le,show ((3:ℕ):ℝ)*(1/3:ℝ) = 1 by norm_num,Real.rpow_one] at hi
  have he : csharp d/(a*x) = (2*B)/x := by unfold a; field_simp
  rw [he] at hi
  have ho : clippedCurrent (Ik q k) (x^3) ≤ B / x := by
    rw [hx3]; exact h.clipped hc hH h0 ht k hv hv1
  simpa only [hx2,hx3] using recover_power hx ha hi ho


theorem CurrentUpper.positive_fraction (h : CurrentUpper q C) (hc : 0 ≤ C)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ θ A c : ℝ, 0 < θ ∧ θ < A ∧ 0 < c ∧
      ∀ᶠ k in 𝓝[≠] 0, c ≤ (Sk q k).real (fractionWindow θ A (freqScale k)) := by
  apply positive_fraction_of_critical_current hd q hH h0 ht hc (v₀ := 1) zero_lt_one
    (A₀ := 1)
  filter_upwards [eventually_Dk_pos] with k hk v hv _
  exact h k v (lt_of_lt_of_le (by unfold freqScale; positivity) hv)

/-- Bounds uniform in k and v, with no slowly varying factors. The upper
bound holds for every v > 0. The lower bound holds up to a fixed
multiple of the critical momentum at each v ≤ 1. -/
def SharpCurrent (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ CurrentUpper q C ∧ CurrentLower q c δ

theorem CurrentUpper.sharp (h : CurrentUpper q C) (hc : 0 < C) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) : SharpCurrent q := by
  obtain ⟨c,δ,hc',hδ,hl⟩ := h.lower hc.le hd hH h0 ht
  exact ⟨C,c,δ,hc,hc',hδ,h,hl⟩

theorem StrongLimit.sharp_current (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) : SharpCurrent q := by
  obtain ⟨C,hC,hu⟩ := h.current_upper hd hH h0 ht
  exact hu.sharp hC hd hH h0 ht


end Kpz.Profile
