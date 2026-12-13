module

public import Monitored.Overlap
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Convergence to a microscopic law independent of the distant boundary
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

open Filter Topology

namespace Mixing

namespace View

variable (U : View)

/-- L¹ distance of the conditional probability from a constant. -/
def variation (c : ℝ) := ∑ x, U.p x * |U.v x - c|

theorem variation_nonneg (c : ℝ) : 0 ≤ U.variation c :=
  sum_nonneg fun x _ => mul_nonneg (U.nonneg x) (abs_nonneg _)

theorem variation_bound (c : ℝ) :
    U.variation c ^ 2 ≤ U.dispersion / 2 + (U.mean - c)^2 := by
  have h (x) : 0 ≤ U.p x * (U.v x - c)^2 -
      2 * U.variation c * (U.p x * |U.v x - c|) + U.p x * U.variation c ^ 2 := by
    have hh := mul_nonneg (U.nonneg x) (sq_nonneg (|U.v x - c| - U.variation c))
    rw [sub_sq,sq_abs] at hh
    linarith only [hh]
  have hh := sum_nonneg (s := univ) fun x _ => h x
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,U.mass,U.centred] at hh
  rw [U.identity]
  unfold variation at *
  linarith only [hh]

theorem weighted (w : U.X → ℝ) (C : ℝ) (hw : ∀ x, |w x| ≤ C)
    (h1 : ∑ x, U.p x * w x = 1) :
    |(∑ x, U.p x * w x * U.v x) - U.mean| ≤ C * U.variation U.mean := by
  have h : U.mean = ∑ x, U.p x * w x * U.mean := by rw [← sum_mul,h1,one_mul]
  calc
    _ = |∑ x, U.p x * w x * (U.v x - U.mean)| := by
      simp only [mul_sub,sum_sub_distrib]
      rw [← h]
    _ ≤ ∑ x, |U.p x * w x * (U.v x - U.mean)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      unfold variation
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (U.nonneg x),← mul_assoc,mul_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw x)
        (U.nonneg x)) (abs_nonneg _)

end View

/-- Arbitrarily many overlap steps fit between any fixed initial observation
and the final boundary. The intermediate views can depend on that boundary. -/
def Couples (B : ℕ → View) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, ∀ᶠ R in atTop, ∃ U : View, Chain δ ε n U (B R)

variable {B : ℕ → View}

theorem Couples.forget (h : Couples B) :
    Tendsto (fun R => (B R).dispersion) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ,hδ,hall⟩ := h (η/4) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (8 / (δ * η))
  have hlt := (div_lt_iff₀ (by positivity : 0 < δ * η)).mp hn
  filter_upwards [hall n] with R hR
  obtain ⟨U,C⟩ := hR
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (B R).nonneg_dispersion]
  by_contra! hb
  have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ n * δ)
  linarith only [h1,hlt,C.bound hδ.le]

/-- Conditioning on survival beyond the observed boundary only reweights its
states, with bounded density. -/
def Extends (B : ℕ → View) : Prop :=
  ∃ C : ℝ, ∀ᶠ R in atTop, ∀ l ≥ R,
    ∃ w : (B R).X → ℝ, (∀ x, |w x| ≤ C) ∧
      (∑ x, (B R).p x * w x = 1) ∧
      (B l).mean = ∑ x, (B R).p x * w x * (B R).v x

theorem Couples.test (h : Couples B) {c : ℕ → ℝ}
    (hc : Tendsto (fun R => (B R).mean - c R) atTop (𝓝 0)) :
    Tendsto (fun R => (B R).variation (c R)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun R => (B R).dispersion / 2 + ((B R).mean - c R)^2)
      atTop (𝓝 0) := by simpa using (h.forget.div_const 2).add (hc.pow 2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h0.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with R hR
  rw [Real.dist_eq,sub_zero]
  exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt ((B R).variation_bound (c R)) hR) hε.le

theorem Couples.cauchy (h : Couples B) (he : Extends B) :
    CauchySeq (fun R => (B R).mean) := by
  obtain ⟨C,hC⟩ := he
  have hz := h.test (c := fun R => (B R).mean) (by simp)
  have hh : Tendsto (fun R => C * (B R).variation (B R).mean) atTop (𝓝 0) := by
    simpa using hz.const_mul C
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨R,hR,hb⟩ := (hC.and (hh.eventually (gt_mem_nhds hε))).exists
  refine ⟨R,fun l hl => ?_⟩
  obtain ⟨w,hw,h1,hm⟩ := hR l hl
  rw [Real.dist_eq,hm]
  exact lt_of_le_of_lt ((B R).weighted w C hw h1) hb

/-- Convergence of a conditional inner probability in total variation,
jointly with the entire distant state. -/
theorem Couples.limit (h : Couples B) (he : Extends B) :
    ∃ γ : ℝ, Tendsto (fun R => (B R).mean) atTop (𝓝 γ) ∧
      Tendsto (fun R => (B R).variation γ) atTop (𝓝 0) := by
  obtain ⟨γ,hγ⟩ := cauchySeq_tendsto_of_complete (h.cauchy he)
  refine ⟨γ,hγ,h.test (c := fun _ => γ) ?_⟩
  simpa using hγ.sub (tendsto_const_nhds (x := γ))

end Mixing

end Monitored.Clock
