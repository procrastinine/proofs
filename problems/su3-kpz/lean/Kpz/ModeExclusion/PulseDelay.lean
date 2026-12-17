import Kpz.ModeExclusion.PulseCovariant

/-!
# A cut tested against an arbitrary spin input in the past

The output is a genuine Hilbert vector, while its equality with a
product is an equality against the bounded tests. The norm estimate
does not depend on any operator bound on the input.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}
open Kpz.CurrentBound Kpz.Rows.Gate Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalCurrent (norm_spin norm_register)
open Kpz.ThermalTransport (sweep_norm sweep_op)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Gate ι d)
open scoped Kronecker

/-- Local restrictions to intervals ending at zero have some common
operator bound. No quantitative estimate of the bound is needed. -/
structure Past (x : Hs d) : Prop where
  support : x ∈ HL (Set.Iic 0)
  bound : ∃ K : ℝ, ∀ r : ℕ, ‖cutMat r x‖ ≤ K

def fedAt (Q : Mat ι) (x : Hs d) (r : ℕ) :=
  emb (1-(r:ℤ)) r (G.Tb Q (cutMat r x))

def feed (Q : Mat ι) (x : Hs d) := limUnder atTop (fedAt G Q x)

lemma cut_limit (Q : Mat ι) :
    Tendsto (fun n : ℕ => emb (1-(n:ℤ)) n (G.Tb Q 1)) atTop (𝓝 (G.bn Q 0)) := by
  apply (tendsto_EL (G.bn_mem _)).congr
  intro n
  have h := aligned_cut G Q (1-(n:ℤ)) n
  rw [sub_add_cancel,sub_self] at h
  rw [←h,emb_toMat]

lemma left_limit (hx : x ∈ HL (Set.Iic 0)) :
    Tendsto (fun n : ℕ => emb (1-(n:ℤ)) n (G.TcU (cutMat n x))) atTop (𝓝 (G.Trow x)) := by
  apply (tendsto_EL (G.Trow_mem_Iic hx)).congr
  intro n
  rw [G.EL_Trow (by simpa using hx)]
  rfl

lemma feed_exists (Q : Mat ι) (hx : Past x) (hu : Regular G.Trow) :
    ∃ z, Tendsto (fedAt G Q x) atTop (𝓝 z) ∧
      observe d z = pair d (G.bn Q 0) (G.Trow x) := by
  let F (n : ℕ) : Factors d := ⟨1-(n:ℤ),n,G.Tb Q 1,G.TcU (cutMat n x)⟩
  obtain ⟨K,hK⟩ := hx.bound
  have hl : Tendsto (fun n => (F n).left) atTop (𝓝 (G.bn Q 0)) := cut_limit G Q
  have hr : Tendsto (fun n => (F n).right) atTop (𝓝 (G.Trow x)) := left_limit G hx.support
  obtain ⟨z,hz⟩ := Factors.strong hl hr (bound_cut G Q)
    (fun n => (sweep_op G _).trans (hK n))
  refine ⟨z, ?_,(Factors.integral_eq hl hr hz).symm⟩
  have hL : Tendsto (fun n : ℕ => emb (1-(n:ℤ)) n (cutMat n x)) atTop (𝓝 x) := by
    simpa only [cutMat,emb_toMat] using tendsto_EL hx.support
  have h := (rowLoss_limit G hL (left_limit G hx.support) (hu.norm_eq x)).const_mul ‖Q‖
  rw [mul_zero] at h
  have ht : Tendsto (fun n => fedAt G Q x n - (F n).product) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => cut_defect G _ _ _) h
  simpa only [sub_add_cancel,zero_add] using ht.add hz

theorem feed_limit (Q : Mat ι) (hx : Past x) (hu : Regular G.Trow) :
    Tendsto (fedAt G Q x) atTop (𝓝 (feed G Q x)) :=
  tendsto_nhds_limUnder ⟨(feed_exists G Q hx hu).choose,(feed_exists G Q hx hu).choose_spec.1⟩

theorem observe_feed (Q : Mat ι) (hx : Past x) (hu : Regular G.Trow) :
    observe d (feed G Q x) = pair d (G.bn Q 0) (G.Trow x) := by
  obtain ⟨z,hz,he⟩ := feed_exists G Q hx hu
  rw [feed,hz.limUnder_eq,he]

lemma feed_support (Q : Mat ι) (hx : Past x) (hu : Regular G.Trow) :
    feed G Q x ∈ HL (Set.Iic 0) := by
  apply (isClosed_HL _).mem_of_tendsto (feed_limit G Q hx hu)
  refine .of_forall fun r => HL_mono ?_ (emb_mem (1-(r:ℤ)) (G.Tb Q (cutMat r x)))
  exact (Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr (by omega))

end Kpz.ModeExclusion.Quantum
