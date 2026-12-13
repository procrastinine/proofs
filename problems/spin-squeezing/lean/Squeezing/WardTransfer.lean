module

public import Squeezing.WardWeight

@[expose] public section

/-!
# A transfer-operator criterion for reflection estimates

It suffices to approximate the desired evolution through second order
by operators whose norms are bounded by the reflected systems. Opposite
fields cancel the unknown first-order diagonal matrix element. A small
first-order operator error still costs a term proportional to the inverse
gap, because the tangent vector can be that large.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity HybridGibbs ChainOperators Filter
open scoped InnerProductSpace Topology

variable {N : ℕ} {H Q U W : Op N} {ψ z : Space N} {E τ D R B : ℝ}

/-- A norm comparison with the two reflected Hamiltonians, expressed
using arbitrary lower bounds on their lowest energies. The transfer T
already includes the scalar factor exp(τ E). -/
def TransferNorm (H U W : Op N) (E τ : ℝ) (T : ℝ → Op N) : Prop :=
  ∀ᶠ u : ℝ in 𝓝 0, ∀ b c : ℝ, (∀ v, b * ‖v‖^2 ≤ expval (field H U u) v) →
    (∀ v, c * ‖v‖^2 ≤ expval (field H W u) v) →
    ‖T u‖ ≤ Real.exp (τ * (E - (b+c)/2))

/-- For arbitrarily accurate approximations the residual linear term
has norm at most D and the quadratic remainder costs at most R. -/
def Transfer (H Q U W : Op N) (E τ D R : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (T : ℝ → Op N) (A : Op N), TransferNorm H U W E τ T ∧
    ‖A‖ ≤ D+d ∧ ∀ᶠ u : ℝ in 𝓝 0,
      ‖T u - weight (field H Q u) E τ - (u : ℂ) • A‖ ≤ (R+d)*u^2

private def mixed (A : Op N) (ψ z : Space N) : ℝ :=
  (inner ℂ z (A ψ)).re + (inner ℂ ψ (A z)).re

private theorem mixed_lower (A : Op N) (hu : ‖ψ‖ = 1) (z : Space N) :
    -2*‖A‖*‖z‖ ≤ mixed A ψ z := by
  have h (x y : Space N) : -(‖x‖*(‖A‖*‖y‖)) ≤ (inner ℂ x (A y)).re := by
    have h₁ := (norm_inner_le_norm (𝕜 := ℂ) x (A y)).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg x))
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans h₁)).1
  unfold mixed
  have h₁ := h z ψ
  have h₂ := h ψ z
  rw [hu] at h₁ h₂
  linarith only [h₁,h₂]

private theorem mixed_trial (A : Op N) (ψ z : Space N) (u : ℝ) :
    expval A (trial ψ z u) = expval A ψ + u*mixed A ψ z + u^2*expval A z := by
  simp only [expval, trial, mixed, map_add, map_smul, inner_add_right, inner_add_left,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
  ring

private theorem comparison (g : Ground H E ψ) (hQ : Q.toLinearMap.IsSymmetric)
    (h0 : inner ℂ ψ (Q ψ) = 0) (hz : inner ℂ ψ z = 0)
    (T A : Op N) (u : ℝ) (ht : ‖T‖ ≤ Real.exp (B*u^2))
    (hr : ‖T - weight (field H Q u) E τ - (u : ℂ) • A‖ ≤ R*u^2) :
    1 + u^2 * ‖z‖^2 + τ*u^2 * (response H Q E ψ z + u*expval Q z) +
      u * (expval A ψ + u*mixed A ψ z + u^2 * expval A z) ≤
        (Real.exp (B*u^2) + R*u^2) * (1 + u^2*‖z‖^2) := by
  let v := trial ψ z u
  have hw := weight_trial g hQ h0 z u τ
  have hn : ‖trial ψ z u‖^2 = 1 + u^2*‖z‖^2 := by rw [trial_norm, g.unit, hz]; simp
  have ha := (form_bound T v).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  have hb := (abs_form_bound _ v).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  have hc := (abs_le.mp hb).1
  change _ ≤ (inner ℂ v (T v - weight (field H Q u) E τ v - (u : ℂ) • A v)).re at hc
  rw [inner_sub_right, inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.sub_re, Complex.re_ofReal_mul] at hc
  change _ ≤ expval T v - expval (weight (field H Q u) E τ) v - u * expval A v at hc
  unfold v at ha hc
  rw [hn] at hw ha hc
  rw [mixed_trial A] at hc
  linarith only [hw, ha, hc]

private theorem exp_bound (x : ℝ) : Real.exp x ≤ 1 + x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

/-- Testing opposite fields and taking u to zero needs no differentiated
eigenvector and no differentiability of either reflected energy. -/
theorem transfer_test (g : Ground H E ψ) (hQ : Q.toLinearMap.IsSymmetric)
    (h0 : inner ℂ ψ (Q ψ) = 0) (hz : inner ℂ ψ z = 0)
    {T : ℝ → Op N} {A : Op N}
    (ht : ∀ᶠ u : ℝ in 𝓝 0, ‖T u‖ ≤ Real.exp (B*u^2))
    (hr : ∀ᶠ u : ℝ in 𝓝 0, ‖T u - weight (field H Q u) E τ - (u : ℂ) • A‖ ≤ R*u^2) :
    τ * response H Q E ψ z ≤ B + R + 2*‖A‖*‖z‖ := by
  have flip : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_neg.tendsto (0 : ℝ))
  have lim : Tendsto (fun u : ℝ => (B*Real.exp (B*u^2) + R)*(1 + u^2*‖z‖^2) +
      2*‖A‖*‖z‖) (𝓝[≠] 0) (𝓝 (B+R+2*‖A‖*‖z‖)) := by
    have hc : Continuous (fun u : ℝ =>
      (B*Real.exp (B*u^2)+R)*(1+u^2*‖z‖^2) + 2*‖A‖*‖z‖) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using! hc.tendsto 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((ht.and hr).and (flip.eventually (ht.and hr)))] with u hu hh
  have hp := comparison g hQ h0 hz _ _ u hh.1.1 hh.1.2
  have hm := comparison g hQ h0 hz _ _ (-u) hh.2.1 hh.2.2
  rw [neg_sq] at hm
  have h₁ := mul_le_mul_of_nonneg_right (exp_bound (B*u^2))
    (show 0 ≤ 1+u^2*‖z‖^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mixed_lower A g.unit z) (sq_nonneg u)
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero (show u ≠ 0 from hu))).mp
  linear_combination hp/2 + hm/2 + h₁ + h₂

/-- The two reflected energy contacts give an upper bound on the
response in the original direction. -/
theorem Transfer.compare {b c : ℝ} (ht : Transfer H Q U W E τ D R)
    (g : Ground H E ψ) (hQ : Q.toLinearMap.IsSymmetric)
    (h0 : inner ℂ ψ (Q ψ) = 0) (hz : inner ℂ ψ z = 0)
    (hb : SusceptibilityBound H U E (2*b)) (hc : SusceptibilityBound H W E (2*c)) :
    τ * response H Q E ψ z ≤ τ*((b+c)/2) + R + 2*D*‖z‖ := by
  have lim : Tendsto (fun d : ℝ => τ*((b+c)/2+d)+(R+d)+2*(D+d)*‖z‖)
      (𝓝[>] 0) (𝓝 (τ*((b+c)/2) + R + 2*D*‖z‖)) := by
    have hf : Continuous (fun d : ℝ => τ*((b+c)/2+d)+(R+d)+2*(D+d)*‖z‖) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using! hf.tendsto 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  obtain ⟨T,A,hT,hA,hr⟩ := ht d hd'
  have hu : ∀ᶠ u : ℝ in 𝓝 0, ‖T u‖ ≤ Real.exp (τ*((b+c)/2 + d)*u^2) := by
    filter_upwards [hT, hb (2*(b+d)) (by linarith), hc (2*(c+d)) (by linarith)]
      with u h hb' hc'
    refine (h _ _ hb' hc').trans_eq ?_
    congr 1
    ring
  refine (transfer_test g hQ h0 hz hu hr).trans ?_
  gcongr

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {I : Type*} [Fintype I] {δ C ε Δ L : ℝ} {Z : A → Op N}

/-- Each crossing set pays a quadratic coefficient proportional to its
weight, plus a residual error that need not vanish when the cut is empty. -/
def TransferFamily (c : Cuts I A δ) (H : Op N) (Z : A → Op N) (E τ D C ε : ℝ) : Prop :=
  ∀ (i : I) (a : A), ‖a‖ = 1 →
    Transfer H (Z a) (Z (c.left i a)) (Z (c.right i a)) E τ D (C*‖c.erase i a‖^2 + ε)

theorem TransferFamily.estimate (c : Cuts I A δ) (ht : TransferFamily c H Z E τ D C ε)
    (s : Sources Z ψ L) (g : Ground H E ψ) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ)
    (hτ : 0 < τ) (hD : 0 ≤ D) :
    ReflectionEstimate c H Z E ψ L Δ (C/τ) ((ε + 4*D*L/Δ)/τ) := by
  intro S hS i a ha z hz hw
  have hh := (ht i a ha).compare g (s.symmetric a) (s.centered a) hz
    (hS.susceptibility s g hΔ gap (c.left i a))
    (hS.susceptibility s g hΔ gap (c.right i a))
  have hh' := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*D by positivity)
  apply (mul_le_mul_iff_of_pos_left hτ).mp
  refine hh.trans ?_
  rw [mul_add, mul_add, ← mul_assoc τ (C/τ), mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hτ.ne']
  unfold reflected
  linear_combination hh'

/-- A sufficient condition for a bound uniform in the number of cuts.
The transfer approximation may depend on the cut and the source. -/
theorem TransferFamily.susceptibility [Nonempty I] (c : Cuts I A δ)
    (ht : TransferFamily c H Z E τ D C ε) (s : Sources Z ψ L)
    (g : Ground H E ψ) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ)
    (hd : 0 < loss δ) (hτ : 0 < τ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hε : 0 ≤ ε) (a : A) :
    SusceptibilityBound H (Z a) E
      (2 * ((C/τ + Fintype.card I * ((ε + 4*D*L/Δ)/τ)) / loss δ * ‖a‖^2)) := by
  have hL := s.nonneg
  exact reflected_susceptibility c s g hΔ gap hd (by positivity) (by positivity)
    (ht.estimate c s g hΔ gap hτ hD) a

end Squeezing.Ward
