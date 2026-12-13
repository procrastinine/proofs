import Kpz.Profile.WaveColour

/-!
# The linear prediction from all initial one-site charges

The closed linear span includes arbitrary site-dependent colours. Its
orthogonal projection commutes with translation. Applied after time
evolution to a single initial charge, the projection is a convolution
by the scalar response of that colour.
-/

noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Nonlinear

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Kpz.CurrentBound
open Kpz.Lax Kpz.LaxFamily

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ}

def charges (d : ℕ) [NeZero d] : Set (Hs d) :=
  {v | ∃ (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ), qᴴ = q ∧ trace q = 0 ∧ qv q x = v}

def space (d : ℕ) [NeZero d] : Submodule ℂ (Hs d) :=
  (Submodule.span ℂ (charges d)).topologicalClosure

lemma closed (d : ℕ) [NeZero d] : IsClosed (space d : Set (Hs d)) :=
  Submodule.isClosed_topologicalClosure _

instance (d : ℕ) [NeZero d] : CompleteSpace (space d) :=
  (closed d).completeSpace_coe

/-- The least-squares predictor using all one-site charges, with the
colour allowed to vary arbitrarily from site to site. -/
def projection (d : ℕ) [NeZero d] : Hs d →L[ℂ] Hs d := (space d).starProjection

lemma projection_mem (v : Hs d) : projection d v ∈ space d :=
  (space d).starProjection_apply_mem v

lemma qv_mem_space (hH : qᴴ = q) (ht : trace q = 0) (x : ℤ) : qv q x ∈ space d :=
  (Submodule.span ℂ (charges d)).le_topologicalClosure
    (Submodule.subset_span ⟨q,x,hH,ht,rfl⟩)

lemma shift_mem {v : Hs d} (hv : v ∈ space d) (n : ℤ) : Sh n v ∈ space d := by
  let V := (space d).comap (ShL n).toLinearMap
  have hs : Submodule.span ℂ (charges d) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q,x,hH,ht,rfl⟩
    change Sh n (qv q x) ∈ space d
    rw [Sh_qv]
    exact qv_mem_space hH ht _
  have hc : IsClosed (V : Set (Hs d)) := (closed d).preimage (ShL n).continuous
  exact (Submodule.topologicalClosure_minimal _ hs hc) hv

lemma projection_shift (v : Hs d) (n : ℤ) :
    projection d (Sh n v) = Sh n (projection d v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (shift_mem (projection_mem v) n) fun w hw => ?_
  rw [← map_sub,Kpz.Setting.inner_Sh_left]
  exact Submodule.starProjection_inner_eq_zero _ _ (shift_mem hw (-n))

lemma in_H0 : space d ≤ H0 := by
  have hc : IsClosed (H0 (d := d) : Set (Hs d)) := by
    have he : (H0 (d := d) : Set (Hs d)) = {v | ⟪Kpz.Setting.one, v⟫_ℂ = 0} := by
      ext v
      change tau v = 0 ↔ ⟪Kpz.Setting.one, v⟫_ℂ = 0
      rw [tau_eq_inner]
    rw [he]
    exact isClosed_eq (by fun_prop) continuous_const
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨q,x,_,ht,rfl⟩
  exact qv_mem_H0 ht x

def convolution (d : ℕ) [NeZero d] (f : ℤ → ℝ) : Hs d →L[ℂ] Hs d :=
  ∑' m, (f m : ℂ) • ShL m

variable {f : ℤ → ℝ}

lemma summable_response (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    Summable (ct q t) := by
  by_contra h
  exact one_ne_zero ((Kpz.Setting.ct_sum hH h0 ht t).symm.trans (tsum_eq_zero_of_not_summable h))

lemma summable_convolution (hf : Summable f) (v : Hs d) :
    Summable fun m => (f m : ℂ) • Sh m v := by
  apply Summable.of_norm
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
    using hf.abs.mul_right ‖v‖

lemma convolution_apply (hf : Summable f) (v : Hs d) :
    convolution d f v = ∑' m, (f m : ℂ) • Sh m v := by
  have hs : Summable fun m => (f m : ℂ) • (ShL (d := d) m) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hf.abs
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_)
    rw [ShL_apply,LinearIsometryEquiv.norm_map,one_mul]
  exact (ContinuousLinearMap.apply ℂ (Hs d) v).map_tsum hs

lemma convolution_commute (hf : Summable f) (T : Hs d →L[ℂ] Hs d)
    (hT : ∀ (n : ℤ) (v : Hs d), T (Sh n v) = Sh n (T v)) (v : Hs d) :
    convolution d f (T v) = T (convolution d f v) := by
  rw [convolution_apply hf,convolution_apply hf,T.map_tsum (summable_convolution hf _)]
  simp only [map_smul,hT]

lemma convolution_shift (hf : Summable f) (v : Hs d) (n : ℤ) :
    convolution d f (Sh n v) = Sh n (convolution d f v) := by
  exact convolution_commute hf (ShL n) (fun m w => by
    rw [ShL_apply,ShL_apply,Sh_add,Sh_add,add_comm]) v

lemma convolution_H0 (hf : Summable f) {v : Hs d} (hv : v ∈ H0) :
    convolution d f v ∈ H0 := by
  change tau _ = 0
  rw [tau_eq_inner,← innerSL_apply_apply,convolution_apply hf,
    ContinuousLinearMap.map_tsum _ (summable_convolution hf _)]
  refine (tsum_congr fun m => ?_).trans tsum_zero
  rw [map_smul,innerSL_apply_apply,← tau_eq_inner]
  have hz : tau (Sh m v) = 0 := Sh_mem_H0 hv m
  rw [hz,smul_zero]

lemma orthogonal_of_pairings {v : Hs d}
    (h : ∀ r : Matrix (Fin d) (Fin d) ℂ, rᴴ = r → trace r = 0 →
      ∀ x : ℤ, ⟪qv r x,v⟫_ℂ = 0) : v ∈ (space d)ᗮ := by
  rw [space,Submodule.orthogonal_closure]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r,x,hr,ht,rfl⟩ := hw
    exact h r hr ht x
  | zero => exact inner_zero_left _
  | add _ _ _ _ ih jh => rw [inner_add_left,ih,jh,zero_add]
  | smul _ _ _ ih => rw [inner_smul_left,ih,mul_zero]

/-- Projecting the time-evolved charge onto all colours gives a
convolution in its own initial direction. -/
theorem projection_charge (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (t : ℝ) (y : ℤ) :
    projection d (U t (qv q y)) = convolution d (ct q t) (qv q y) := by
  have hs := summable_response hH h0 ht t
  have hS := summable_convolution hs (qv q y)
  rw [convolution_apply hs]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ (orthogonal_of_pairings ?_)
  · refine (closed d).mem_of_tendsto hS.hasSum (.of_forall (fun s => ?_))
    refine Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ ?_)
    rw [Sh_qv]
    exact qv_mem_space hH ht _
  · intro r hr hr' x
    rw [inner_sub_right,mixed hd hH h0 ht hr hr',← innerSL_apply_apply ℂ (qv r x)
      (∑' m, (ct q t m : ℂ) • Sh m (qv q y)),ContinuousLinearMap.map_tsum _ hS]
    simp only [innerSL_apply_apply,inner_smul_right,Sh_qv]
    rw [tsum_eq_single (x-y)]
    · rw [static hd hH h0 ht hr hr' x (y + (x-y)),ite_eq_left (show x = y + (x-y) by omega),sub_self]
    · intro m hm
      rw [static hd hH h0 ht hr hr' x (y+m),ite_eq_right (show x ≠ y + m by omega),mul_zero]

end Kpz.Profile.Nonlinear
