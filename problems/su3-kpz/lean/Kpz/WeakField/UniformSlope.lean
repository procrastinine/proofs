import Kpz.WeakField.Slope

/-!
# A common field interval for the slope

To see why the interval need not shrink with the ring, fix one
sufficiently long ring. Its slope has a uniform modulus of continuity
by the quadratic remainder. The uniform error of replacing any longer
ring by this one can be made as small as required.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

private lemma derivative_right {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x t : ℝ, 0 < t → |f (x+t) - f x - t * deriv f x| ≤ C * t^2)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    |deriv f (x+t) - deriv f x| ≤ 6 * C * t := by
  have h₁ := abs_le.mp (h x t ht)
  have h₂ := abs_le.mp (h (x+t) t ht)
  have h₃ := abs_le.mp (h x (2*t) (by positivity))
  rw [show x+t+t = x+2*t by ring] at h₂
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ht <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

private lemma derivative_zero {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x t : ℝ, 0 < t → |f (x+t) - f x - t * deriv f x| ≤ C * t^2)
    (t : ℝ) : |deriv f t - deriv f 0| ≤ 6 * C * |t| := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [abs_sub_comm,abs_of_neg ht]
    simpa using derivative_right h t (neg_pos.mpr ht)
  · simp [ht]
  rw [abs_of_pos ht]
  simpa using derivative_right h 0 ht

private lemma replace_ring {a b c d u v ε : ℝ}
    (ha : dist u a < ε/6) (hb : dist v b < ε/6)
    (hc : dist u c < ε/6) (hd : dist v d < ε/6)
    (he : |c-d| ≤ ε/6) : |a-b| ≤ ε := by
  simp only [Real.dist_eq,abs_lt] at ha hb hc hd
  rw [abs_le] at he ⊢
  constructor <;> linarith

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {K : ℝ}

namespace Experiment

theorem uniform_slope (d m : ℕ) [NeZero d] [NeZero m] (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ᶠ n : ℕ in atTop, ∀ E : Experiment d, E.Bounded K →
      ∀ s : ℝ, |s| ≤ δ → |deriv (E.overlap m n) s - deriv (E.overlap m n) 0| ≤ ε := by
  have hu := Metric.tendstoUniformlyOn_iff.mp (geometric_slope d m hK).uniform (ε/6)
    (by positivity)
  obtain ⟨r,hr,hr'⟩ := (hu.and (eventually_ge_atTop 4)).exists
  let _ : NeZero r := ⟨by omega⟩
  let C := 6 * (28 * K^4 * (r:ℝ)^4)
  have hc : 0 ≤ C := by unfold C; positivity
  let δ := min (1/2) (ε/6/(C+1))
  refine ⟨δ,by unfold δ; positivity,min_le_left _ _,?_⟩
  filter_upwards [hu] with n hn E he s hs
  have h₀ : |(0:ℝ)| ≤ 1/2 := by norm_num
  have h₁ := hs.trans (min_le_left ..)
  refine replace_ring (hn (E,s) ⟨he,h₁⟩) (hn (E,0) ⟨he,h₀⟩)
    (hr (E,s) ⟨he,h₁⟩) (hr (E,0) ⟨he,h₀⟩) ?_
  have h := derivative_zero (fun x t ht => E.remainder he hK m hr' x (t:=t) ht) s
  refine h.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one :
    C ≤ C + 1) (abs_nonneg s)).trans ?_)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < C + 1)).mp (hs.trans (min_le_right ..))

end Experiment

end Kpz.WeakField
