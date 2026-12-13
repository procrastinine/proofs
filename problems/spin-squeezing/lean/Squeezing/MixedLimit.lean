module

public import Squeezing.MixedWitness
public import Squeezing.MixedDeterminant

@[expose] public section

/-!
# The sharp one-axis twisting coefficient with partial polarization

At angle $\mu\sim aN^{-2/3}$ the chosen common axis and the best
perpendicular axis give the same leading coefficient. This statement
permits a size-dependent spin polarization with a positive limit.
-/

noncomputable section
namespace Squeezing.Mixed

open Filter OAT CubicTime Exchange ChainOperators
open scoped Topology

def coefficient (p a : ℝ) := 1/(p^4*a^2) + a^4/(6*p^2)

variable {μ P : ℕ → ℝ} {a p : ℝ}

theorem coefficient_pos (hp : 0 < p) (ha : 0 < a) : 0 < coefficient p a := by
  unfold coefficient
  positivity

theorem Window.contrast (h : Window μ a) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun n => polarization n (P n) (μ n)) atTop (𝓝 p) := by
  simpa only [polarization,mul_one] using!
    hP.mul (h.cosine (fun n => n+1) (by intro n; omega))

theorem Window.normalized (h : Window μ a) (ha : 0 < a)
    (hP : Tendsto P atTop (𝓝 p)) (hp : 0 < p)
    (F : ℕ → ℝ) (hF : Tendsto (fun n => F n / scale n^2) atTop (𝓝 ((p*a)^2))) :
    Tendsto (fun n => particles n^(2/3:ℝ) *
      (determinant n (P n) (μ n)/(F n*polarization n (P n) (μ n)^2)))
      atTop (𝓝 (coefficient p a)) := by
  have hD : Tendsto (fun n => determinant n (P n) (μ n)) atTop (𝓝 (1+p^2*a^6/6)) := by
    have ht := ((hP.pow 2).mul ((h.determinant_limit ha 1).sub_const 1)).const_add 1
    rw [show (1:ℝ)+p^2*(1+1^2*a^6/6-1) = 1+p^2*a^6/6 by ring] at ht
    apply ht.congr'
    filter_upwards with n
    unfold determinant excess shear
    ring
  have ht := hD.div (hF.mul ((h.contrast hP).pow 2)) (by positivity)
  rw [show (1+p^2*a^6/6)/((p*a)^2*p^2) = coefficient p a by
    unfold coefficient
    field_simp] at ht
  apply ht.congr'
  filter_upwards with n
  rw [←scale_square]
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem Window.upper_limit (h : Window μ a) (ha : 0 < a)
    (hP : Tendsto P atTop (𝓝 p)) (hp : 0 < p) :
    Tendsto (fun n => particles n^(2/3:ℝ) * upper n (P n) (μ n))
      atTop (𝓝 (coefficient p a)) := by
  apply h.normalized ha hP hp (fun n => 1+shear n (P n) (μ n)^2)
  have ht := (inverse_limit.pow 2).add ((hP.mul (h.shear_limit ha 1)).pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_add,one_mul] at ht
  apply ht.congr'
  filter_upwards with n
  unfold shear
  ring

theorem Window.lower_limit (h : Window μ a) (ha : 0 < a)
    (hP : Tendsto P atTop (𝓝 p)) (hp : 0 < p) :
    Tendsto (fun n => particles n^(2/3:ℝ) * lower n (P n) (μ n))
      atTop (𝓝 (coefficient p a)) := by
  apply h.normalized ha hP hp (fun n => 2+excess n (P n) (μ n))
  have ht := ((inverse_limit.pow 2).const_mul 2).add
    ((hP.pow 2).mul (h.excess_limit ha 1))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,one_mul,←mul_pow] at ht
  apply ht.congr'
  filter_upwards with n
  unfold excess
  ring

theorem Window.limit (h : Window μ a) (ha : 0 < a)
    (hP : Tendsto P atTop (𝓝 p)) (hp : 0 < p)
    {w : (n : ℕ) → Config (n+2) → ℝ} (hw : ∀ᶠ n in atTop, Signs (w n) (P n)) :
    Tendsto (fun n => particles n^(2/3:ℝ)*cost (mixture (w n) (μ n)))
      atTop (𝓝 (coefficient p a)) := by
  have ht := (h.contrast hP).eventually (eventually_gt_nhds hp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.lower_limit ha hP hp) (h.upper_limit ha hP hp)
  · filter_upwards [hw,ht] with n hn hu
    exact mul_le_mul_of_nonneg_left (hn.bounds hu).1 (Real.rpow_nonneg (size_pos n).le _)
  · filter_upwards [hw,ht] with n hn hu
    exact mul_le_mul_of_nonneg_left (hn.bounds hu).2 (Real.rpow_nonneg (size_pos n).le _)

theorem Witness.mono {N : ℕ} {ρ : Op N} {q q' : ℝ} (h : Witness ρ q) (hq : q ≤ q') :
    Witness ρ q' := by
  obtain ⟨hp,u,v,r,hu,hv,hr⟩ := h
  exact ⟨hp,u,v,r,hu,hv,hr.trans (mul_le_mul_of_nonneg_right hq hp.le)⟩

theorem Window.readout (h : Window μ a) (ha : 0 < a)
    (hP : Tendsto P atTop (𝓝 p)) (hp : 0 < p)
    {w : (n : ℕ) → Config (n+2) → ℝ} (hw : ∀ᶠ n in atTop, Signs (w n) (P n))
    {c C : ℝ} (hc : c < coefficient p a) (hC : coefficient p a < C) :
    ∀ᶠ n in atTop,
      let ρ := mixture (w n) (μ n)
      p*particles n/4 ≤ mean ρ (jx (n+2)) ∧
      Witness ρ (C/particles n^(2/3:ℝ)) ∧
      ∀ q, Witness ρ q → c/particles n^(2/3:ℝ) < q := by
  filter_upwards [hw,(h.contrast hP).eventually (eventually_gt_nhds (half_lt_self hp)),
    (h.upper_limit ha hP hp).eventually (eventually_lt_nhds hC),
    (h.lower_limit ha hP hp).eventually (eventually_gt_nhds hc)] with n hn hL hU hl
  have ht : 0 < particles n^(2/3:ℝ) := Real.rpow_pos_of_pos (size_pos n) _
  have hu := (half_pos hp).trans hL
  dsimp only
  refine ⟨?_,(hn.trial hu).mono ?_,fun q hq => ?_⟩
  · rw [hn.mean_x]
    linarith only [mul_le_mul_of_nonneg_left hL.le (size_pos n).le]
  · rw [le_div_iff₀ ht,mul_comm]
    exact hU.le
  · apply lt_of_lt_of_le _ (hn.obstruction hu hq)
    rwa [div_lt_iff₀ ht,mul_comm]

/-- For the iid product, this is the infimum over all perpendicular
detectors for the actual density matrix. -/
theorem sharp (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) :
    Tendsto (fun n => particles n^(2/3:ℝ)*cost (state (n+2) p (twistAngle a n)))
      atTop (𝓝 (coefficient p a)) :=
  (fixed_window a).limit ha tendsto_const_nhds hp
    (Eventually.of_forall fun n => signs (n+2) hp.le hp')

theorem scalable (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) :
    ∀ᶠ n in atTop,
      let ρ := state (n+2) p (twistAngle a n)
      p*particles n/4 ≤ mean ρ (jx (n+2)) ∧
      Witness ρ (2*coefficient p a/particles n^(2/3:ℝ)) ∧
      ∀ q, Witness ρ q → (coefficient p a/2)/particles n^(2/3:ℝ) < q :=
  (fixed_window a).readout ha tendsto_const_nhds hp
    (Eventually.of_forall fun n => signs (n+2) hp.le hp')
    (half_lt_self (coefficient_pos hp ha)) (by linarith only [coefficient_pos hp ha])

end Squeezing.Mixed
