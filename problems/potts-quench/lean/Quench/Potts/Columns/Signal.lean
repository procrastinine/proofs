module

public import Quench.Potts.Marks.Harmonic
public import Quench.Potts.Columns.Line

/-!
# Thermal harmonics in infinite volume
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial

open MeasureTheory Real Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {β F G : ℝ} {f g : C → ℝ} {n N j : ℕ}

open scoped Matrix.Norms.Operator in
omit [Nonempty C] in
theorem heat_continuous (C : Type*) [Fintype C] [DecidableEq C] (e : ℝ) (n : ℕ) :
    Continuous (heat (C := C) (finRotate n) e) := by
  unfold heat
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

omit [Nonempty C] in
theorem read_continuous (e β : ℝ) (f g : C → ℝ) (j N : ℕ) :
    Continuous (fun τ : ℝ => read e (β*τ) (β*(1-τ)) f g j N) := by
  by_cases hj : j < N
  · let : NeZero N := ⟨(Nat.zero_le j |>.trans_lt hj).ne'⟩
    simp only [read,dite_eq_left hj,show ∀ τ : ℝ, β*τ+β*(1-τ)=β by intro τ;ring]
    unfold marked
    exact (((continuous_const.matrix_mul ((heat_continuous C (N*e) N).comp
      (continuous_const.mul continuous_id))).matrix_mul continuous_const).matrix_mul
      ((heat_continuous C (N*e) N).comp (continuous_const.mul (continuous_const.sub
        continuous_id)))).matrix_trace.div_const _
  simp only [read,dite_eq_right hj]
  exact continuous_const

omit [Nonempty C] in
theorem mode_integrable (e β : ℝ) (f : C → ℝ) (k : ℤ) (j N : ℕ) :
    IntervalIntegrable (fun τ : ℝ => harmonic k τ * (read e (β*τ) (β*(1-τ)) f f j N : ℂ))
      volume 0 1 :=
  ((harmonic_continuous k).mul
    (Complex.continuous_ofReal.comp (read_continuous e β f f j N))).intervalIntegrable 0 1

theorem arc_error (hβ : 0 ≤ β) (e : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ c, |f c| ≤ F) (hg : ∀ c, |g c| ≤ G)
    (hn : 0 < n) (hr : ratio C e β n < 1) (hN : j+n ≤ N)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    |read e (β*τ) (β*(1-τ)) f g j N - line e (β*τ) (β*(1-τ)) f g j| ≤
      2 * ratio C e β n ^ ((N-j)/n) * (F*G) := by
  have ht := mul_nonneg hβ hτ.1
  have hu := mul_nonneg hβ (sub_nonneg.mpr hτ.2)
  have he : β*τ+β*(1-τ) = β := by ring
  simpa only [he] using line_error ht hu e hF hG hf hg hn (by rwa [he]) hN

theorem uniform_line (hβ : 0 ≤ β) (e : ℝ) (f g : C → ℝ) (j : ℕ) :
    TendstoUniformlyOn (fun N τ => read e (β*τ) (β*(1-τ)) f g j N)
      (fun τ => line e (β*τ) (β*(1-τ)) f g j) atTop (Set.Icc (0:ℝ) 1) := by
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and (detect C hβ e one_pos)).exists
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun c => |f c|) univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun c => |g c|) univ_nonempty
  have h₁ := exterior_vanish (ratio_nonneg C hβ e hn) hs hn j (|f a| * |g b|)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (j+n), h₁.eventually (gt_mem_nhds hε)] with N hN h
  intro τ hτ
  rw [dist_comm,Real.dist_eq]
  exact (arc_error hβ e (abs_nonneg _) (abs_nonneg _) (fun i => ha i (mem_univ _))
    (fun i => hb i (mem_univ _)) hn hs hN τ hτ).trans_lt h

theorem line_continuousOn (hβ : 0 ≤ β) (e : ℝ) (f g : C → ℝ) (j : ℕ) :
    ContinuousOn (fun τ => line e (β*τ) (β*(1-τ)) f g j) (Set.Icc (0:ℝ) 1) :=
  (uniform_line hβ e f g j).continuousOn
    (.of_forall fun N => (read_continuous e β f g j N).continuousOn)

def lineMode (e β : ℝ) (f : C → ℝ) (k : ℤ) (j : ℕ) :=
  ∫ τ in (0:ℝ)..1, harmonic k τ * line e (β*τ) (β*(1-τ)) f f j

theorem line_integrable (hβ : 0 ≤ β) (e : ℝ) (f : C → ℝ) (k : ℤ) (j : ℕ) :
    IntervalIntegrable (fun τ => harmonic k τ * (line e (β*τ) (β*(1-τ)) f f j : ℂ))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact (harmonic_continuous _).continuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn (line_continuousOn hβ e f f j))

end Quench.Potts.Spatial
end
