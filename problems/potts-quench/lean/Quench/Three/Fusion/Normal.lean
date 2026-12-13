module

public import Quench.Three.Fusion.PhysicalLimit

/-!
# Normality inside the two strips

The finite rectangle estimate bounds the second transfer uniformly
on every horizontal truncation. Its shifted product gives the same
compactness for Z. No charge or nonvanishing assumption is needed.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion HarmonicBox Metric

variable {ι : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {Y : ι → ℝ}

theorem bound_on_window {F : ι → ℂ → ℂ} {a M : ℝ} (hM : 0 < M)
    (h : ∀ R : ℝ, ∀ᶠ i in l, ∀ t : ℂ, |t.re| < a → |t.im| ≤ R → ‖F i t‖ ≤ M) :
    Protocol.LocalBound l F (window a) := by
  intro z hz
  let R := |z.im|+1
  have hR : |z.im| < R := by unfold R; linarith
  have ho : IsOpen {t : ℂ | |t.im| < R} := isOpen_lt Complex.continuous_im.abs continuous_const
  obtain ⟨s,hs,H⟩ := Metric.mem_nhds_iff.mp (((window_open a).inter ho).mem_nhds
    (x := z) ⟨hz,hR⟩)
  refine ⟨s/2,half_pos hs,M,hM,?_⟩
  filter_upwards [h R] with i hi t ht
  rw [mul_div_cancel₀ _ two_ne_zero] at ht
  exact hi t (H ht).1 (le_of_lt (H ht).2)

theorem C_diff_window (i : ι) : DifferentiableOn ℂ ((L i).C β) (window 2) := by
  intro t ht
  have hh : |t.re| < 2 := ht
  exact ((L i).C_diff β (by linarith) (.inl (by linarith))).differentiableWithinAt

theorem z_diff_window (i : ι) : DifferentiableOn ℂ (L i).z (window (3/2)) := by
  intro t ht
  have hh : |t.re| < 3/2 := ht
  exact ((L i).z_diff (.inl (by linarith))).differentiableWithinAt

namespace Regime

variable (h : Regime β l L Y)

include h

theorem C_truncated (R : ℝ) {M : ℝ} (hM : 6 < M) :
    ∀ᶠ i in l, ∀ t : ℂ, |t.re| ≤ 2 → |t.im| ≤ R → ‖(L i).C β t‖ ≤ M := by
  obtain ⟨A,hA,H⟩ := C_envelope β
  have ht := ((h.decay.mul_const (coreScale A * exp (2*R))).const_add (log 6)).rexp
  rw [zero_mul, add_zero, exp_log (by norm_num : (0:ℝ)<6)] at ht
  filter_upwards [h.positive,h.height.eventually (eventually_ge_atTop 1),
    h.height.eventually (eventually_ge_atTop R),h.julia,ht.eventually (gt_mem_nhds hM)]
    with i hn hy hy' hj h₀ t hx ht
  refine ((L i).C_rectangle β hn hA (H (L i)) hy hj hx (ht.trans hy')).trans ?_
  refine le_trans (exp_le_exp.mpr ?_) (le_of_lt h₀)
  have hs := coreScale_nonneg hA
  gcongr

theorem C_normal : Protocol.LocalBound l (fun i => (L i).C β) (window 2) := by
  refine bound_on_window (by norm_num : (0:ℝ)<7) fun R => ?_
  filter_upwards [h.C_truncated R (by norm_num : (6:ℝ)<7)] with i hi t hx ht
  exact hi t hx.le ht

theorem z_truncated (R : ℝ) : ∀ᶠ i in l, ∀ t : ℂ, |t.re| < 3/2 → |t.im| ≤ R →
    ‖(L i).z t‖ ≤ 50 := by
  filter_upwards [h.C_truncated R (by norm_num : (6:ℝ)<7)] with i hi t hx ht
  have hp := abs_lt.mp hx
  have hm := hi (t-1/2) (by simp [abs_le]; constructor <;> linarith) (by simpa using ht)
  have hq := hi (t+1/2) (by simp [abs_le]; constructor <;> linarith) (by simpa using ht)
  have he := (L i).C_shift β (t := t) (by linarith)
  have hz : (L i).z t = (L i).C β (t-1/2)*(L i).C β (t+1/2)-1 := by rw [he]; ring
  rw [hz]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_one]
  nlinarith [norm_nonneg ((L i).C β (t-1/2))]

theorem z_normal : Protocol.LocalBound l (fun i => (L i).z) (window (3/2)) :=
  bound_on_window (by norm_num : (0:ℝ)<50) h.z_truncated

end Regime

end Quench.Potts.Three.Spectral
end
