module

public import Kpz.Profile.WaveSchurLocal

/-!
# Passing from discrete slopes to derivatives on the real line
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Zoom

variable {ι : Type*} {A : Zoom ι} {x y : ℝ}
  {n m : ι → ℕ} {f g : ι → ℕ → ℝ} {F G : ℝ → ℝ}


lemma Track.close (h : A.Track x n) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in A.U, |(A.grid i).s (n i)-x| < r :=
  (Metric.tendsto_nhds.mp h r hr).mono (fun _ h' => by rwa [Real.dist_eq] at h')

lemma Track.near (h : A.Track y n) {r : ℝ} (hr : |y-x| < r) :
    ∀ᶠ i in A.U, |(A.grid i).s (n i)-x| < r :=
  (h.sub_const x).abs.eventually_lt_const hr

def Bounded (A : Zoom ι) (f : ι → ℕ → ℝ) :=
  ∀ x : ℝ, ∃ B : ℝ, ∀ n, A.Track x n → ∀ᶠ i in A.U, |f i (n i)| ≤ B

lemma Shows.bound (h : A.Shows f F) : A.Bounded f := by
  intro x
  refine ⟨|F x|+1,fun n hn => ?_⟩
  exact ((h x n hn).abs.eventually_lt_const (lt_add_one _)).mono fun _ hi => hi.le

lemma compact (hf : A.Bounded f) (hd : A.Bounded (A.derivative f)) :
    A.Shows f (A.profile f) := by
  intro x n hn
  obtain ⟨B,hB⟩ := hf x
  obtain ⟨C,hC⟩ := hd x
  obtain ⟨r,hr,h⟩ := local_of_track (x:=x) (A:=A)
    (fun i k => |A.derivative f i k| ≤ C) hC
  have hm := A.atSite_track x
  have ht : Tendsto (fun i => f i (A.atSite x i)) A.U (𝓝 (A.profile f x)) :=
    exists_limit (hB _ hm)
  have he : Tendsto (fun i => f i (n i)-f i (A.atSite x i)) A.U (𝓝 0) := by
    have hl : Tendsto (fun i => C*|(A.grid i).s (n i)-(A.grid i).s (A.atSite x i)|)
        A.U (𝓝 0) := by
      simpa using (hn.sub hm).abs.const_mul C
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (.of_forall (fun _ => abs_nonneg _)) ?_ hl
    filter_upwards [h,hm.close hr,hn.close hr] with i hi he hk
    simpa only [zero_mul,sub_zero] using telescope (a:=f i) (c:=C) (d:=0) he hk
      (fun j hj => by rw [sub_zero]; exact hi j hj)
  simpa using he.add ht

lemma passes {r c d : ℝ} (hf : A.Shows f F) (hr : 0 < r)
    (h : ∀ᶠ i in A.U, ∀ k, |(A.grid i).s k - x| < r → |A.derivative f i k - d| ≤ c)
    (hy : |y-x| < r) :
    |F y - F x - d*(y-x)| ≤ c*|y-x| := by
  have hx := A.atSite_track x
  have hz := A.atSite_track y
  refine le_of_tendsto_of_tendsto
    ((((hf _ _ hz).sub (hf _ _ hx)).sub ((hz.sub hx).const_mul d)).abs)
    ((hz.sub hx).abs.const_mul c) ?_
  filter_upwards [h,hx.close hr,hz.near hy] with i hi he hk
  exact telescope (a:=f i) he hk hi

theorem differentiates (hf : A.Shows f F) (hd : A.Shows (A.derivative f) G) (x : ℝ) :
    HasDerivAt F (G x) x := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,h⟩ := local_of_track (A:=A) (x:=x)
    (fun i k => |A.derivative f i k - G x| ≤ ε/2) (by
      intro n hn
      filter_upwards [Metric.tendsto_nhds.mp (hd _ _ hn) (ε/2) (by positivity)] with i hi
      rw [Real.dist_eq] at hi
      exact hi.le)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x hr)] with y hne hy
  have hn : y - x ≠ 0 := sub_ne_zero.mpr hne
  rw [Real.dist_eq,slope_def_field,div_sub' hn,abs_div]
  rw [Metric.mem_ball,Real.dist_eq] at hy
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (abs_pos.mpr hn),mul_comm (y-x) (G x)]
  exact passes hf hr h hy

end Zoom

end Kpz.Profile.Schur

