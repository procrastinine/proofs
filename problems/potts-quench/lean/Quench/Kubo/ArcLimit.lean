module

public import Quench.Kubo.ArcMotion
public import Quench.Protocol.Limits
public import Quench.Protocol.Strip

/-!
# From Euclidean traces with short free intervals to the released signal
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix Protocol Set
open scoped Matrix.Norms.Operator Classical

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] [∀ n, Nonempty (I n)]
  {X Y D : ∀ n, Matrix (I n) (I n) ℂ} {M F r : ℝ}

theorem arc_limit (hX : ∀ n, (X n).IsHermitian) (hY : ∀ n, (Y n).IsHermitian)
    (h : ∀ᶠ n in atTop, TraceBound (toEuclideanLin (Y n-X n)) 0 M)
    (hd : ∀ᶠ n in atTop, TraceBound (toEuclideanLin (D n)) 0 F)
    (hr : 0 < r) (hr' : 2*r ≤ 1)
    (he : ∀ s : ℝ, |s| < r → HasLimit atTop (fun n => arcRatio (X n) (Y n) (D n) r s))
    (t : ℝ) :
    HasLimit atTop (fun n => arcRatio (X n) (Y n) (D n) r (Complex.I*t)) := by
  let A (p : ℕ × ℕ) (z : ℂ) :=
    arcRatio (X p.1) (Y p.1) (D p.1) r (Complex.I*z) -
    arcRatio (X p.2) (Y p.2) (D p.2) r (Complex.I*z)
  have hf : 0 ≤ F := hd.exists.choose_spec.nonnegative
  refine hasLimit_iff.mpr (vertical_criterion (F := A)
    (fun p => ((arc_entire _ _ _ _).comp (by fun_prop : Differentiable ℂ
      (fun z => Complex.I*z))).sub ((arc_entire _ _ _ _).comp (by fun_prop)))
    hr (show 0 < 2*F*Real.exp M+1 by positivity) ?_ ?_ t)
  · filter_upwards [tendsto_fst.eventually (h.and hd),tendsto_snd.eventually (h.and hd)]
      with p hp hq
    intro z hz
    have hz' : |(Complex.I*z).re| ≤ r := by
      rw [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,abs_neg]
      exact (abs_lt.mpr hz).le
    refine (norm_sub_le _ _).trans ((add_le_add
      (arcRatio_bound (hX _) (hY _) hp.1 hp.2 hr' hz')
      (arcRatio_bound (hX _) (hY _) hq.1 hq.2 hr' hz')).trans (by linarith))
  intro s hs
  have hh : Complex.I * down s = s := by
    rw [down,mul_comm,mul_assoc,Complex.I_mul_I];simp
  simpa only [A,hh] using hasLimit_iff.mp (he s hs)

theorem approximate_limit {f : ℕ → ℂ}
    (h : ∀ δ > 0, ∃ g : ℕ → ℂ, HasLimit atTop g ∧ ∀ᶠ n in atTop, ‖f n-g n‖ ≤ δ) :
    HasLimit atTop f := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨g,⟨a,ha⟩,hg⟩ := h (ε/5) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hg.and (Metric.tendsto_nhds.mp ha (ε/5) (by positivity)))
  have hh (n : ℕ) (hn : N ≤ n) : dist (f n) a ≤ ε/5 + ε/5 := by
    refine (dist_triangle _ (g n) _).trans (add_le_add ?_ (hN _ hn).2.le)
    rw [dist_eq_norm]
    exact (hN _ hn).1
  refine ⟨N,fun n hn m hm => (dist_triangle_right _ _ a).trans_lt ?_⟩
  linarith [hh n hn,hh m hm]

theorem free_limit (hX : ∀ n, (X n).IsHermitian) (hY : ∀ n, (Y n).IsHermitian)
    (h : ∀ᶠ n in atTop, TraceBound (toEuclideanLin (Y n-X n)) 0 M)
    (hd : ∀ᶠ n in atTop, TraceBound (toEuclideanLin (D n)) 0 F)
    (he : ∀ r : ℝ, 0 < r → 2*r ≤ 1 → ∀ s : ℝ, |s| < r →
      HasLimit atTop (fun n => arcRatio (X n) (Y n) (D n) r s)) (t : ℝ) :
    HasLimit atTop (fun n => freeReading (X n) (Y n) (D n) (Complex.I*t)) := by
  refine approximate_limit fun δ hδ => ?_
  have hv : Tendsto (fun r : ℝ => 2*r*M*F*Real.exp M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 2*r*M*F*Real.exp M) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  obtain ⟨r,hr,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      (hv.eventually (gt_mem_nhds hδ)))).exists
  have hr' : 2*r ≤ 1 := by linarith
  refine ⟨_,arc_limit hX hY h hd hr hr' (he r hr hr') t,?_⟩
  filter_upwards [h,hd] with n hn h₃
  exact (free_error (hX _) (hY _) hn h₃ hr.le hr' (by simp)).trans h₂.le

end Quench.Potts.Kubo
end
