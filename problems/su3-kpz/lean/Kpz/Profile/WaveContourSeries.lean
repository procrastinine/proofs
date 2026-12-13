module

public import Kpz.Profile.WaveContour

/-!
# Power series of a vector with a holomorphic Gram kernel

The boundary functions span a closed real subspace. Their divided
differences at the centre belong to this subspace, by the resolvent
identity and continuity. Applying the bounded map into the Hilbert
space to the geometric series on the circle gives all vector
coefficients at once.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

namespace StripKernel

variable {c R : ℝ}

def boundarySpace (c R : ℝ) := (contour c R).range.topologicalClosure

def boundaryMap (c R : ℝ) : (ball c R →₀ ℝ) →ₗ[ℝ] boundarySpace c R :=
  (contour c R).codRestrict _ fun a => (contour c R).range.le_topologicalClosure ⟨a,rfl⟩

theorem boundary_dense (c R : ℝ) : DenseRange (boundaryMap c R) := by
  let w := contour c R
  have hi : DenseRange (Set.inclusion (subset_closure (s := Set.range w))) :=
    (denseRange_inclusion_iff _).mpr subset_rfl
  exact hi.comp (Set.rangeFactorization_surjective (f := w)).denseRange
    (continuous_inclusion _)

lemma pole_mem (t : ball c R) : pole t ∈ boundarySpace c R := by
  apply (contour c R).range.le_topologicalClosure
  exact ⟨Finsupp.single t 1, by rw [contour,Finsupp.linearCombination_single,one_smul]⟩

lemma continuous_pole (c R : ℝ) : Continuous (pole (c := c) (R := R)) := by
  let f : C(ball c R × sphere (c : ℂ) R, ℂ) :=
    ⟨fun z => (z.2.val - z.1.val)⁻¹, Continuous.inv₀ (by fun_prop) fun z => pole_ne z.1 z.2.2⟩
  exact f.curry.continuous

def centre (c : ℝ) (hr : 0 < R) : ball c R := ⟨c,mem_ball_self hr⟩

lemma pole_succ (hr : 0 < R) (n : ℕ) (t : ball c R) (ht : t.val ≠ c) :
    pole (centre c hr)^(n+1) * pole t =
      (t.val-c)⁻¹ • (pole (centre c hr)^n * pole t - pole (centre c hr)^n * pole (centre c hr)) := by
  ext z
  have ha : z.val - (c : ℂ) ≠ 0 := pole_ne (centre c hr) z.property
  have hb := pole_ne t z.property
  have hc : (t.val:ℂ) - c ≠ 0 := sub_ne_zero.mpr (fun h => ht (ofReal_injective h))
  simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,Complex.real_smul,ofReal_inv,ofReal_sub,pow_succ]
  change (z.val - (c:ℂ))⁻¹^n * (z.val - c)⁻¹ * (z.val-t.val)⁻¹ =
    ((t.val:ℂ)-c)⁻¹ * ((z.val - c)⁻¹^n * (z.val-t.val)⁻¹ - (z.val - c)⁻¹^n * (z.val-c)⁻¹)
  rw [← mul_sub, mul_assoc, mul_left_comm (((t.val:ℂ)-c)⁻¹)]
  have he : (z.val - t.val)⁻¹ - (z.val - (c:ℂ))⁻¹ =
      ((t.val:ℂ)-c) * ((z.val-c)⁻¹ * (z.val-t.val)⁻¹) := by
    field_simp
    ring
  rw [he, inv_mul_cancel_left₀ hc]

lemma pole_pow_mem (hr : 0 < R) (n : ℕ) (t : ball c R) :
    pole (centre c hr)^n * pole t ∈ boundarySpace c R := by
  induction n generalizing t with
  | zero => simpa only [pow_zero,one_mul] using pole_mem t
  | succ n ih =>
    have hd (s : ball c R) (hs : s.val ≠ c) :
        pole (centre c hr)^(n+1) * pole s ∈ boundarySpace c R := by
      rw [pole_succ hr n s hs]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (ih s) (ih _))
    by_cases ht : t.val = c
    · have ht' : t = centre c hr := Subtype.ext ht
      subst t
      classical
      let f : ℝ → ball c R := fun x => if h : x ∈ ball c R then ⟨x,h⟩ else centre c hr
      have hf : Tendsto f (𝓝[≠] c) (𝓝 (centre c hr)) := by
        rw [tendsto_subtype_rng]
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr)] with x hx
        simp only [f,dite_eq_left hx,id_eq]
      have hF := (continuous_pole c R).continuousAt.tendsto.comp hf
      refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
        (hF.const_mul _) ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr)] with x hx hy
      exact hd (f x) (by simp only [f,dite_eq_left hy]; exact hx)
    exact hd t ht

def power (c : ℝ) (hr : 0 < R) (n : ℕ) : boundarySpace c R :=
  ⟨pole (centre c hr)^n * pole (centre c hr),pole_pow_mem hr n _⟩

lemma power_bound (c : ℝ) (hr : 0 < R) (n : ℕ) :
    ‖power c hr n‖ ≤ R⁻¹ * R⁻¹^n := by
  change ‖(power c hr n).val‖ ≤ _
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro z
  change ‖(pole (centre c hr)^n * pole (centre c hr)) z‖ ≤ _
  rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply,norm_mul,norm_pow]
  have hz : ‖pole (centre c hr) z‖ = R⁻¹ := by
    change ‖(z.val-(c:ℂ))⁻¹‖ = _
    rw [norm_inv,mem_sphere_iff_norm.mp z.property]
  rw [hz,mul_comm]

lemma polar_series (hr : 0 < R) (t : ball c R) :
    HasSum (fun n => (t.val-c)^n • power c hr n)
      (⟨pole t,pole_mem t⟩ : boundarySpace c R) := by
  have ht : ‖t.val-c‖ < R := mem_ball_iff_norm.mp t.property
  have hsum : Summable (fun n => (t.val-c)^n • (power c hr n).val) := by
    have h := summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
      ((div_lt_one hr).mpr ht)
    refine Summable.of_norm_bounded (g := fun n => R⁻¹ * (‖t.val-c‖ / R)^n)
      (h.mul_left _) ?_
    intro n
    rw [norm_smul,norm_pow,div_eq_mul_inv,mul_pow]
    calc
      _ ≤ ‖t.val-c‖^n * (R⁻¹ * R⁻¹^n) :=
        mul_le_mul_of_nonneg_left (power_bound c hr n) (by positivity)
      _ = _ := by ring
  have he : (∑' n, (t.val-c)^n • (power c hr n).val) = pole t := by
    ext z
    apply (ContinuousMap.hasSum_apply hsum.hasSum z).unique
    let w := z.val - (c:ℂ)
    have hw : ‖w‖ = R := mem_sphere_iff_norm.mp z.property
    have hw' : w ≠ 0 := pole_ne (centre c hr) z.property
    have hz := pole_ne t z.property
    have hq : ‖((t.val:ℂ)-c)*w⁻¹‖ < 1 := by
      rw [norm_mul,norm_inv,hw,← ofReal_sub,norm_real,← div_eq_mul_inv]
      exact (div_lt_one hr).mpr ht
    have hi : (1 - ((t.val:ℂ)-c)*w⁻¹)⁻¹ * w⁻¹ = pole t z := by
      change _ = (z.val - t.val)⁻¹
      rw [← mul_inv]
      congr 1
      rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ hw',mul_one]
      unfold w
      ring
    rw [← hi]
    refine ((hasSum_geometric_of_norm_lt_one hq).mul_right w⁻¹).congr_fun ?_
    intro n
    rw [ContinuousMap.smul_apply,Complex.real_smul,ofReal_pow,ofReal_sub,mul_pow,mul_assoc]
    rfl
  rw [HasSum, tendsto_subtype_rng]
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  exact he ▸ hsum.hasSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : ℝ → H}

variable [CompleteSpace H]

theorem coefficients (A : StripKernel (fun u t => ⟪v u,v t⟫_ℂ))
    (c : ℝ) (hr : 0 < R) (hR : R < 1/2) :
    ∃ (a : ℕ → H) (B : ℝ), 0 ≤ B ∧ (∀ n : ℕ, ‖a n‖ ≤ B * R⁻¹^n) ∧
      ∀ t ∈ ball c R, HasSum (fun n : ℕ => (t-c)^n • a n) (v t) := by
  let L := (combination v c R).extendOfNorm (boundaryMap c R)
  have hl (t : ball c R) : L ⟨pole t,pole_mem t⟩ = v t.val := by
    have h : (boundaryMap c R) (Finsupp.single t 1) = ⟨pole t,pole_mem t⟩ := by
      apply Subtype.ext
      change contour c R (Finsupp.single t 1) = pole t
      rw [contour,Finsupp.linearCombination_single,one_smul]
    rw [← h]
    unfold L
    rw [LinearMap.extendOfNorm_eq (boundary_dense c R) (A.combination_bound c hr hR),
      combination,Finsupp.linearCombination_single,one_smul]
  refine ⟨fun n => L (power c hr n),‖L‖ * R⁻¹,by positivity,fun n => ?_,fun t ht => ?_⟩
  · rw [mul_assoc]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (power_bound c hr n) (norm_nonneg _))
  · have h := L.hasSum (polar_series hr (⟨t,ht⟩ : ball c R))
    simpa only [map_smul,hl] using h

end StripKernel
end Kpz.Profile.Cut
