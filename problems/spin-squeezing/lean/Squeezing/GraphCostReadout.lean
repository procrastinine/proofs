module

public import Squeezing.GraphCostBridge
public import Squeezing.ProfileRate

@[expose] public section

/-!
# Squeezing with a bound on the prior loss of the mean spin

Up to the observation time the reference polarization loses at most
a constant times N^(2/3) spins. The spin-action estimate preserves
this bound whenever the graph error is O(N^(1/6)).
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime GuardHilbert
open Filter
open scoped Topology

theorem power_cos (m : ℕ) (x : ℝ) :
    1 - Real.cos x^m ≤ (m:ℝ)*x^2/2 := by
  have hi : 1-Real.cos x ≤ x^2/2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=x/2)) 2
    rw [sq_abs,sq_abs] at hh
    have he := Real.cos_two_mul' (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_sq'] at he
    linarith only [hh,he]
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : Real.cos x^m ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [pow_succ,Nat.cast_succ]
    linear_combination ih + hi + mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (Real.cos_le_one x))

theorem polarization_loss (n : ℕ) (s : ℝ) :
    1 - polarization n 1 (s/particles n) ≤ s^2/(2*particles n) := by
  rw [polarization,one_mul]
  have hn := size_pos n
  apply (power_cos (n+1) _).trans
  have hh : ((n+1:ℕ):ℝ) ≤ particles n := by unfold particles; push_cast; linarith
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (by norm_num : 0 ≤ (2:ℝ)))
    (le_of_eq (by field_simp))

theorem prior {n : ℕ} {H : Op (n+2)} {s R t : ℝ} (h : Transfer (quench H t) s R)
    (hs : |s| ≤ scale n) (hR : R ≤ scale n) :
    particles n/2 - 27*particles n^(2/3:ℝ)/2 ≤
      expval (jx (n+2)) (Protection.schrodinger H t (plusX (n+2))) := by
  have hn := size_pos n
  have hh := (abs_le.mp h.contrast).1
  rw [magnetization_eq,show ((n+2:ℕ):ℝ) = particles n by rw [particles]; push_cast; rfl] at hh
  have hu : |s| * R/particles n ≤ scale n^2/particles n := by
    apply div_le_div_of_nonneg_right _ hn.le
    exact (mul_le_mul_of_nonneg_left hR (abs_nonneg _)).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hs (scale_positive _).le)
  have hv := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hv
  rw [←scale_square]
  have h₀ := polarization_loss n s
  have h₁ : 1 - 2/particles n * expval (jx (n+2))
      (Protection.schrodinger H t (plusX (n+2))) ≤ 27*scale n^2/particles n := by
    have hz := div_le_div_of_nonneg_right hv hn.le
    have hp : 0 ≤ scale n^2/particles n := by positivity
    linear_combination h₀ + hh + hu + hz/2 + 51/2 * hp
  field_simp at h₁
  linarith only [h₁]

variable {n : ℕ → ℕ} {A : ∀ k, Op (n k + 2)} {a : ℝ} {R : ℕ → ℝ}

theorem Critical.bound (h : Critical n R) (hn : Tendsto n atTop atTop) :
    ∀ᶠ k in atTop, R k ≤ scale (n k) := by
  obtain ⟨C,hC,hb⟩ := h
  filter_upwards [hb,(Real.tendsto_sqrt_atTop.comp (scale_top hn)).eventually
    (eventually_ge_atTop C)] with k hk ht
  apply (le_abs_self _).trans
  have hs := scale_positive (n k)
  rw [div_le_iff₀ (by positivity)] at hk
  exact hk.trans ((mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hs.le))

theorem Family.polarized (h : Family (n:=n) (fun k => quench (A k)) a R)
    (hR : Critical n R) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 (2/|a| * scale (n k)),
      particles (n k)/2 - 27*particles (n k)^(2/3:ℝ)/2 ≤
        expval (jx (n k+2)) (Protection.schrodinger (A k) t (plusX (n k+2))) := by
  filter_upwards [h.finite,hR.bound h.size] with k hk hr t ht
  apply prior (hk t ht.1) _ hr
  rw [abs_div,abs_mul,abs_of_nonneg ht.1,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have := h.coupling
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2
    (abs_nonneg _)) (by norm_num : 0 ≤ (2:ℝ))) (le_of_eq ?_)
  field_simp

/-- A sequence of Hamiltonians on at least two sites, in the format
used for thermodynamic statements. -/
def sample (hn : Tendsto n atTop atTop) (hA : ∀ k, (A k).toLinearMap.IsSymmetric) :
    Conjecture.Family where
  sites k := n k+2
  growing := tendsto_atTop_mono (fun k => Nat.le_add_right (n k) 2) hn
  H := A
  hermitian k := hA k

theorem Family.cubic (h : Family (n:=n) (fun k => quench (A k)) a R)
    (hR : Critical n R) (hA : ∀ k, (A k).toLinearMap.IsSymmetric) :
    cubicReadout (GraphCost.sample h.size hA) := by
  have hb : 0 < 2/|a| := by have := h.coupling; positivity
  obtain ⟨D,hD,hu⟩ := h.power hR hb
  refine ⟨fun k => 2/|a| * scale (n k),2/|a|,D,hb,hD,?_⟩
  filter_upwards [hu,h.polarized hR] with k hk hp
  dsimp only [GraphCost.sample]
  rw [show ((n k+2:ℕ):ℝ) = particles (n k) by rw [particles]; push_cast; rfl]
  exact ⟨(mul_pos hb (scale_positive _)).le,le_rfl,hk,hp⟩

end Squeezing.GraphCost
