module

public import Kpz.Profile.WaveSphereRegression

/-!
# Uniform control of dyadic error energies

Before the first crossing of a threshold, one conditional integral
estimate suffices at each step. At the critical square-root scale the
dyadic tail probabilities are summable after any strict decrease in
the exponent.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Dyadic

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n N m : ℕ} {γ H B b : ℝ}

private lemma remove_crossings {A D : Set Ω} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hs : D ⊆ A) {Y : Ω → ℝ} (hi : Integrable Y μ) (h : ∀ ω ∈ A \ D, b ≤ Y ω) :
    b * μ.real Dᶜ + (∫ ω in D, Y ω ∂μ) ≤ b * μ.real Aᶜ + (∫ ω in A, Y ω ∂μ) := by
  have he := setIntegral_mono_on (integrable_const b).integrableOn hi.integrableOn
    (hA.diff hD) h
  rw [setIntegral_const,measureReal_sdiff hs hD,smul_eq_mul,
    setIntegral_sdiff hD hi.integrableOn hs] at he
  rw [measureReal_compl hA,measureReal_compl hD]
  linarith

/-- A finite maximal estimate with a multiplicative conditional bound. -/
theorem threshold {Y : ℕ → Ω → ℝ} (ℱ : ℕ → MeasurableSpace Ω)
    (hmono : Monotone ℱ) (hsub : ∀ i, ℱ i ≤ mΩ)
    (hY : ∀ i, Measurable[ℱ i] (Y i)) (hi : ∀ i, Integrable (Y i) μ)
    (hn : ∀ i ω, 0 ≤ Y i ω) (hb : 0 ≤ b) {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ i, ∀ A : Set Ω, MeasurableSet[ℱ i] A →
      (∫ ω in A, Y (i+1) ω ∂μ) ≤ r * (∫ ω in A, Y i ω ∂μ)) (N : ℕ) :
    b * μ.real {ω | ∀ i ≤ N, Y i ω < b}ᶜ ≤ r^N * (∫ ω, Y 0 ω ∂μ) := by
  let S := fun i => {ω | ∀ j ≤ i, Y j ω < b}
  have hs : ∀ i, MeasurableSet[ℱ i] (S i) := by
    intro i
    rw [show S i = ⋂ j, ⋂ (_ : j ≤ i), {ω | Y j ω < b} by ext; simp [S]]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      measurableSet_lt ((hY j).mono (hmono hj) le_rfl) measurable_const
  have hc : ∀ i, MeasurableSet (S i) := fun i => hsub i _ (hs i)
  have he : b * μ.real (S N)ᶜ + (∫ ω in S N, Y N ω ∂μ) ≤
      r^N * (∫ ω, Y 0 ω ∂μ) := by
    induction N with
    | zero =>
      have hx := remove_crossings MeasurableSet.univ (hc 0) (subset_univ _) (hi 0)
        (b := b) (fun ω hω => le_of_not_gt fun ht => hω.2
          (fun j hj => by rwa [Nat.eq_zero_of_le_zero hj]))
      simpa using hx
    | succ i ih =>
      have hsi : S (i+1) ⊆ S i := fun _ hω j hj => hω j (Nat.le_succ_of_le hj)
      apply (remove_crossings (hc i) (hc (i+1)) hsi (hi (i+1))
        (b := b) (fun ω hω => le_of_not_gt fun ht => hω.2 (by
          intro j hj
          rcases eq_or_lt_of_le hj with h'|h'
          · rwa [h']
          exact hω.1 j (Nat.lt_succ_iff.mp h')))).trans
      have hh : b * μ.real (S i)ᶜ ≤ r*(b * μ.real (S i)ᶜ) :=
        le_mul_of_one_le_left (mul_nonneg hb measureReal_nonneg) hr
      rw [pow_succ']
      linarith only [hh,h i _ (hs i),mul_le_mul_of_nonneg_left ih (zero_le_one.trans hr)]
  exact (le_add_of_nonneg_right (integral_nonneg (hn N))).trans he

lemma step_card (m N : ℕ) : ((N * 2^m : ℕ) : ℝ) * step m = N := by
  rw [step,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← mul_pow]
  norm_num

lemma step_succ (m : ℕ) : step (m+1) = step m / 2 := by
  rw [step,step,pow_succ]
  ring

lemma node_twice (m i : ℕ) : node (m+1) (2*i) = node m i := by
  rw [node,node,step_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma node_next (m i : ℕ) : node m (i+1) = node m i + step m := by
  rw [node,node,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

lemma node_mono (m : ℕ) : Monotone (node m) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_pos _).le

lemma node_le_iff {i N m : ℕ} : node m i ≤ (N:ℝ) ↔ i ≤ N*2^m := by
  rw [node,← step_card m N,mul_le_mul_iff_left₀ (step_pos m),Nat.cast_le]

lemma growth_steps (hH : 0 ≤ H) (m N : ℕ) :
    (1 + H*step m)^(N*2^m) ≤ Real.exp ((N:ℝ)*H) := by
  calc
    _ ≤ Real.exp (H*step m) ^ (N*2^m) :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hH (step_pos _).le))
        (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul,← mul_assoc,mul_right_comm,step_card]

lemma ae_small {E : ℕ → Set Ω} (hγ : 0 < γ)
    (h : ∀ m, μ.real (E m) ≤ B * step m ^ γ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∉ E m := by
  have he : Summable (fun m => B * step m ^ γ) := by
    have ht := (summable_geometric_of_lt_one
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) γ)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hγ)).mul_left B
    simpa only [step,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),
      mul_comm γ,Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)] using ht
  have hs := Summable.of_nonneg_of_le (fun m => (measureReal_nonneg :
    0 ≤ μ.real (E m))) h he
  apply ae_eventually_notMem
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun m => (measureReal_nonneg :
    0 ≤ μ.real (E m))) hs
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  rw [← hh]
  exact ENNReal.ofReal_ne_top

/-- Summable maximal estimate on every fixed compact interval. -/
theorem ae_grid_energy {Y : ℕ → ℕ → Ω → ℝ} (ℱ : Filtration ℝ mΩ)
    (hH : 0 ≤ H) (hY : ∀ m i, Measurable[ℱ (node m i)] (Y m i))
    (hi : ∀ m i, Integrable (Y m i) μ) (hn : ∀ m i ω, 0 ≤ Y m i ω)
    (h₀ : ∀ m, (∫ ω, Y m 0 ω ∂μ) ≤ B * step m)
    (h : ∀ m i, ∀ A : Set Ω, MeasurableSet[ℱ (node m i)] A →
      (∫ ω in A, Y m (i+1) ω ∂μ) ≤ (1+H*step m) * (∫ ω in A, Y m i ω ∂μ))
    (hγ : γ < 1/2) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i ≤ N*2^m, Y m i ω < (step m^γ)^2 := by
  let E := fun m => {ω | ∀ i ≤ N*2^m, Y m i ω < (step m^γ)^2}ᶜ
  have he : ∀ m, μ.real (E m) ≤ (Real.exp (N*H) * B) * step m ^ (1-2*γ) := by
    intro m
    have hp := step_pos m
    have hr : 1 ≤ 1+H*step m := le_add_of_nonneg_right (mul_nonneg hH hp.le)
    have ht : (step m^γ)^2 * μ.real (E m) ≤
        (1+H*step m)^(N*2^m)*(∫ ω, Y m 0 ω ∂μ) :=
      threshold (fun i => ℱ (node m i)) (fun _ _ hle => ℱ.mono (node_mono m hle)) (fun _ => ℱ.le _)
        (hY m) (hi m) (hn m) (sq_nonneg _) hr (h m) (N*2^m)
    have hh := ht.trans (mul_le_mul (growth_steps hH m N) (h₀ m)
      (integral_nonneg (hn m 0)) (Real.exp_pos _).le)
    apply le_of_mul_le_mul_left _ (show 0 < (step m^γ)^2 by positivity)
    refine hh.trans (le_of_eq ?_)
    have hx : (step m^γ)^2 * step m^(1-2*γ) = step m := by
      rw [sq,← Real.rpow_add hp,← Real.rpow_add hp,
        show γ+γ+(1-2*γ)=1 by ring,Real.rpow_one]
    calc
      _ = Real.exp (N*H) * B * ((step m^γ)^2 * step m^(1-2*γ)) := by rw [hx]; ring
      _ = _ := by ring
  filter_upwards [ae_small (by linarith : 0 < 1-2*γ) he] with ω hω
  filter_upwards [hω] with m hm
  exact not_not.mp hm

end Dyadic
end Kpz.Profile.Sphere
