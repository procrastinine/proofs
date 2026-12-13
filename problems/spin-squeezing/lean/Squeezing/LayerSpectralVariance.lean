module

public import Squeezing.LayerSpectralLimit

@[expose] public section

/-!
# The static susceptibility

For a diagonal form the forward velocity is proportional to the
midpoint charge. Detailed balance therefore gives the susceptibility.
Integrating out the hidden layer reduces any positive form to a
diagonal one with the effective stiffness. A fourth moment bound
makes this comparison valid for the unbounded squared charge.
-/

noncomputable section
namespace Squeezing.Layer.Thermal.Form

open Filter
open scoped Topology

variable {n : ℕ} {κ β α J m c C : ℝ} {A : ℕ → ℝ}
variable (F : Form)

def variance (n : ℕ) (J κ α : ℝ) := F.avg n J κ α (fun i => q i.1^2)

def midpoint (n : ℕ) (J κ α : ℝ) := F.avg n J κ α (fun i => (q i.1 + step n/2)^2)

theorem variance_midpoint (hn : 0 < n) (J κ : ℝ) (hc : 0 < c)
    (hl : c ≤ α) (hu : α ≤ C) :
    |F.variance n J κ α - F.midpoint n J κ α| ≤
      step n * F.cap c C (1/F.lower) + (step n/2)^2 := by
  have he (i : Joint n) : q i.1^2-(q i.1+step n/2)^2 =
      -(step n*q i.1+(step n/2)^2) := by ring
  have hb := F.charge_bound hn J κ hc hl hu 1 (by decide)
  simp only [pow_one] at hb
  have hs := step_pos hn
  rw [variance,midpoint,←avg_sub]
  apply (F.abs_avg _ _ _ _).trans
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hb hs.le) _)
  conv_rhs =>
    rw [←avg_mul,←F.avg_const n J κ α ((step n/2)^2),←avg_add]
  apply F.avg_mono
  intro i
  rw [he,abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hs,abs_of_nonneg (sq_nonneg (step n/2))]

theorem diagonal_midpoint (hb : F.b = 0) (n : ℕ) (J κ : ℝ) (ha : 0 < α) :
    F.avg n J κ α (fun i => F.forward α 1 i^2) / (α*F.a)^2 = F.midpoint n J κ α := by
  have := F.ha
  rw [midpoint,←avg_div]
  congr 1
  funext i
  rw [forward,dq,hb,zero_mul,add_zero,div_one]
  field_simp

theorem diagonal_variance (hb : F.b = 0) (ho : Ordered (β*J) m)
    (κ : ℝ) (hβ : 0 < β) (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => F.variance (n+1) J κ (A (n+1))) atTop (𝓝 (1/(β*F.a))) := by
  have := F.ha
  have ht := (F.velocity_limit ho κ hβ ha hA zero_lt_one).div
    (((hA.comp shift).mul_const F.a).pow 2) (by positivity)
  rw [show β/1*F.a/1/(β*F.a)^2 = 1/(β*F.a) by field_simp] at ht
  have hm : Tendsto (fun n => F.midpoint (n+1) J κ (A (n+1))) atTop (𝓝 (1/(β*F.a))) := by
    apply ht.congr'
    exact Eventually.of_forall fun n => F.diagonal_midpoint hb _ _ _ (ha _)
  have hs : Tendsto (fun n => step (n+1)) atTop (𝓝 0) := step_zero.comp shift
  have he := (hs.mul_const (F.cap (β/2) (2*β) (1/F.lower))).add ((hs.div_const 2).pow 2)
  simp only [zero_mul,zero_div,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  apply convergence hm he
  filter_upwards [shift.eventually (temperature_band hβ hA)] with n hn
  exact F.variance_midpoint (Nat.succ_pos n) J κ (half_pos hβ) hn.1 hn.2

theorem variance_difference (G : Form) (hn : 0 < n) (J κ : ℝ) (hc : 0 < c)
    (hl : c ≤ α) (hu : α ≤ C) :
    |F.variance n J κ α - G.variance n J κ α| ≤
      Real.sqrt (distance (F.measured n (α*J) κ α) (G.measured n (α*J) κ α) *
        (F.cap c C (1/F.lower) + G.cap c C (1/G.lower))) := by
  let w := F.measured n (α*J) κ α
  let z := G.measured n (α*J) κ α
  have hh (D : Form) : (∑ i : Index n, D.measured n (α*J) κ α i * |q i|^4) ≤
      D.cap c C (1/D.lower) := by
    rw [←D.sum_measured_test J κ α (fun i : Index n => |q i|^4)]
    exact D.charge_bound hn J κ hc hl hu 4 (by decide)
  have hv (D : Form) : D.variance n J κ α =
      ∑ i : Index n, D.measured n (α*J) κ α i * q i^2 :=
    D.sum_measured_test J κ α (fun i => q i^2)
  rw [hv,hv,←Finset.sum_sub_distrib]
  simp only [←sub_mul]
  apply (weighted_sq (fun i => w i-z i) q).trans
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (distance_nonneg _ _)
  apply le_trans _ (add_le_add (hh F) (hh G))
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change |w i-z i| ≤ w i+z i
  apply (abs_sub _ _).trans
  rw [abs_of_pos (show 0 < w i from F.measured_pos _ _ _ _ _),
    abs_of_pos (show 0 < z i from G.measured_pos _ _ _ _ _)]

def diagonal (κ : ℝ) (hβ : 0 < β) : Form where
  a := F.effective κ β
  b := 0
  d := 1
  ha := F.effective_pos κ hβ.le
  hd := zero_lt_one
  det := by simpa using F.effective_pos κ hβ.le

theorem variance_limit (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => F.variance (n+1) J κ (A (n+1))) atTop
      (𝓝 (1/(β*F.effective κ β))) := by
  let G := F.diagonal κ hβ
  have hv := G.diagonal_variance rfl ho κ hβ ha hA
  have he : F.effective κ β = G.effective κ β := by
    simp [G,diagonal,effective]
  have hd := (((F.common G (fun n => A n*J) hβ hA he).comp shift).mul_const
    (F.cap (β/2) (2*β) (1/F.lower) + G.cap (β/2) (2*β) (1/G.lower))).sqrt
  rw [zero_mul,Real.sqrt_zero] at hd
  apply convergence hv hd
  filter_upwards [shift.eventually (temperature_band hβ hA)] with n hn
  exact F.variance_difference G (Nat.succ_pos n) J κ (half_pos hβ) hn.1 hn.2

end Squeezing.Layer.Thermal.Form
