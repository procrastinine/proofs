module

public import Kpz.Profile.WaveAngleMesh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Expected error in replacing a lifted argument by its sine

A square mean bound for chords of a random path on the circle controls
the first moment of the sine defect of its continuous real lift. Only
countably many chord estimates are used. No differentiability of the
random path or of its law is required.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Kpz.Profile.Cut.Angle

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K T : ℝ} {H : Ω → ℝ → ℝ}


theorem integral_bound {g : Ω → ℝ} {f : ℕ → Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (hg' : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (hf : ∀ n, Integrable (f n) μ) (hf' : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ f n ω)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, g ω ≤ f n ω)
    (hb : ∀ n, ∫ ω, f n ω ∂μ ≤ K) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ ≤ K := by
  have hK : 0 ≤ K := (integral_nonneg_of_ae (hf' 0)).trans (hb 0)
  have h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal K := by
    calc
      _ ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [he] with ω hω
        exact le_liminf_of_le (h := hω.mono fun n hn => ENNReal.ofReal_le_ofReal hn)
      _ ≤ _ := by
        refine (lintegral_liminf_le' (f := fun n ω => ENNReal.ofReal (f n ω))
          (u := atTop) (μ := μ) (fun n => (hf n).aemeasurable.ennreal_ofReal)).trans ?_
        refine liminf_le_of_le (h := fun b hb' => ?_)
        obtain ⟨n,hn⟩ := hb'.exists
        refine hn.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hf' n)]
        exact ENNReal.ofReal_le_ofReal (hb n)
  have hi : Integrable g μ :=
    ⟨hg,(hasFiniteIntegral_iff_ofReal hg').mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hg'] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hK).mp h⟩

def Increment (μ : Measure Ω) (H : Ω → ℝ → ℝ) (K x y : ℝ) :=
  Integrable (fun ω => ‖unit (H ω y) - unit (H ω x)‖^2) μ ∧
    ∫ ω, ‖unit (H ω y) - unit (H ω x)‖^2 ∂μ ≤ K * ratio x y ^ 2

lemma cost_bound {x y : ℝ} (h₀ : ∀ ω, H ω 0 = 0) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (h : x < y) (hy : y < 1)
    (hb : 0 < x → Increment μ H K 0 x) (hi : Increment μ H K x y) :
    Integrable (fun ω => cost (ratio x y) (H ω x) (H ω y)) μ ∧
      ∫ ω, cost (ratio x y) (H ω x) (H ω y) ∂μ ≤ 3*K * ratio x y := by
  have ha : Integrable (fun ω => ‖unit (H ω x) - 1‖^2) μ ∧
      ∫ ω, ‖unit (H ω x) - 1‖^2 ∂μ ≤ K := by
    rcases hx.eq_or_lt with he | hp
    · subst x
      simp [h₀,hK]
    have he := hb hp
    simp only [Increment,h₀,unit_zero] at he
    obtain ⟨ha,hb⟩ := he
    have hr := ratio_pos hp (h.trans hy)
    have hr' := ratio_le_one hp (h.trans hy)
    exact ⟨ha,hb.trans (mul_le_of_le_one_right hK (by nlinarith))⟩
  have he := ratio_pos h hy
  unfold cost
  refine ⟨(hi.1.const_mul _).add (ha.1.const_mul _),?_⟩
  rw [integral_add (hi.1.const_mul _) (ha.1.const_mul _),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hi.2 (by positivity : 0 ≤ 2/ratio x y))
    (mul_le_mul_of_nonneg_left ha.2 he.le)).trans_eq ?_
  field_simp
  ring

lemma cost_nonneg {x y : ℝ} (h : x < y) (hy : y < 1) (a b : ℝ) :
    0 ≤ cost (ratio x y) a b := by
  have hr := ratio_pos h hy
  unfold cost
  positivity

theorem lift (hK : 0 ≤ K) (hT : 0 < T) (hT' : T < 1)
    (hm : Measurable fun ω => H ω T) (hc : ∀ᵐ ω ∂μ, ContinuousOn (H ω) (Icc 0 T))
    (h0 : ∀ ω, H ω 0 = 0)
    (hb : ∀ n j, j ∈ Finset.range (n+1) → 0 < mesh T n j →
      Increment μ H K 0 (mesh T n j))
    (hi : ∀ n j, j ∈ Finset.range (n+1) →
      Increment μ H K (mesh T n j) (mesh T n (j+1))) :
    Integrable (fun ω => defect (H ω T)) μ ∧
      ∫ ω, |defect (H ω T)| ∂μ ≤ 3*K * (-Real.log (1-T)) := by
  have hm' : Measurable (fun ω => defect (H ω T)) :=
    hm.sub (Real.measurable_sin.comp hm)
  have hstep (n j : ℕ) (hj : j ∈ Finset.range (n+1)) :=
    cost_bound h0 hK (mesh_order hT hj).1 (mesh_order hT hj).2.1
      ((mesh_order hT hj).2.2.trans_lt hT') (hb n j hj) (hi n j hj)
  let f : ℕ → Ω → ℝ := fun n ω => sumCost T (H ω) n
  have hf (n : ℕ) : Integrable (f n) μ :=
    integrable_finsetSum _ fun j hj => (hstep n j hj).1
  have hf' (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ f n ω := by
    refine .of_forall fun ω => Finset.sum_nonneg fun j hj => ?_
    obtain ⟨_,h₁,h₂⟩ := mesh_order hT hj
    exact cost_nonneg h₁ (h₂.trans_lt hT') _ _
  have he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |defect (H ω T)| ≤ f n ω :=
    hc.mono fun ω hω => eventual_cost hT hT' hω (h0 ω)
  have hbound (n : ℕ) : ∫ ω, f n ω ∂μ ≤ 3*K * (-Real.log (1-T)) := by
    unfold f sumCost weight
    rw [integral_finsetSum _ (fun j hj => (hstep n j hj).1)]
    refine (Finset.sum_le_sum (fun j hj => (hstep n j hj).2)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (weight_sum hT hT' n) (by positivity)
  obtain ⟨h1,h2⟩ := integral_bound ((continuous_abs.measurable.comp hm').aestronglyMeasurable)
    (.of_forall fun ω => abs_nonneg _) hf hf' he hbound
  exact ⟨h1.mono' hm'.aestronglyMeasurable (.of_forall fun ω => (Real.norm_eq_abs _).le),h2⟩

end Kpz.Profile.Cut.Angle
