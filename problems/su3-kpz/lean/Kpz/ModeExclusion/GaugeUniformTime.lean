import Kpz.Profile.ScatterGaugeTimeSamples

/-!
# A uniform cost bound on an arc of the spectral shear

Pointwise convergence of the translated time samples gives accuracy at
the two ends of the arc. In between, a uniform bound is enough. For this
bound we keep the displacement supplied by the exact rectangular
variance, without passing to its limiting value.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}


private def angularCap (a : Fin (d-1)) (B : ℝ) :=
  |∫ p in upper, slabTail (B * (20*varianceRatio d (height a))) p|

private lemma component_bound (hB : Envelope C d B) (he : 0 < ε)
    (he' : ε ≤ 1/128) (hs : |s| ≤ 1) (a : Fin (d-1)) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) :
    |component C a M ε s| ≤ angularCap a B := by
  have hb := zero_le_one.trans hB.1
  rw [component,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (slab_integrable (B * (20*varianceRatio d (height a)))).integrableOn ?_).trans
    (le_abs_self _)
  filter_upwards [ae_restrict_mem measurable_upper] with p hp
  refine slab_of_bound (f:=fun p => residual C d ε s p * scaledVariance a M p)
    (fun hn => clipped he he' hs hp (left_ne_zero_of_mul hn)) ?_
  intro hz
  rw [abs_mul]
  have h₁ : |residual C d ε s p| ≤ B * tail p.2 := by
    refine (hB.2 ε he he' s hs p hp).trans ?_
    rw [tail,←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_right₀
      (by simp) (by norm_num))
  refine (mul_le_mul h₁ (scaled_bound a hz hM hd) (abs_nonneg _) (mul_nonneg hb
    (tail_pos _).le)).trans_eq ?_
  ring

private lemma coefficient_bound (hB : Envelope C d B) (f : Family e η)
    (hs : |s| ≤ 1) (a : Fin (d-1))
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) :
    |coefficient C a e N s| ≤ angularCap a B := by
  rw [coefficient,abs_div,abs_of_pos f.count_pos,div_le_iff₀ f.count_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => component_bound hB (f.pos i)
    ((f.small i).trans f.limit) hs a (hM i).1 (hM i).2).trans_eq ?_
  simp [nsmul_eq_mul,mul_comm]

private def angularPrice (a : Fin (d-1)) (B : ℝ) :=
  2*(18+(2*(2*(angularCap a B + (|speed a 1|+angularCap a B)))^2*1+16))

private lemma angular_estimate (hB : Envelope C d B)
    (j : Fin n) (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ)
    (a : Fin (d-1)) :
    ∀ᶠ z in stages, ∀ s : ℝ, |s| ≤ 1 →
      PhaseEstimate κ (lattice z)
        (angular J C a (widths z) (lattice z) s)
        (linearShift (lattice z) (speed a s)) (angularPrice a B) := by
  have he := (shear_error_limit n (timeScale a) (timeMass a B) 1).const_mul
    (reference.real univ^2)
  rw [mul_zero] at he
  filter_upwards [stage_ok d,he.eventually (gt_mem_nhds zero_lt_one),
    lattice_limit.eventually (eventually_ge_atTop 1)] with z hz hw hn s hs
  let N := lattice z
  let a₀ := coefficient C a (widths z) N s
  have hN : 1 ≤ N^2 := one_le_pow₀ hn
  have ha : |a₀| ≤ angularCap a B := coefficient_bound hB hz.1 hs a hz.2.2
  have hb : |speed a s| ≤ |speed a 1| := by
    rw [show speed a s = speed a 1*s by unfold speed;ring,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hs
  have h₁ : |a₀| *(1/N^2) ≤ angularCap a B :=
    (mul_le_of_le_one_right (abs_nonneg _) (one_div_le_one_div_of_le zero_lt_one hN
      |>.trans (by norm_num))).trans ha
  have h₂ : |speed a s-a₀| ≤ |speed a 1|+angularCap a B :=
    (abs_sub _ _).trans (add_le_add hb ha)
  have hd := chord_error a hz.1 hB hs hz.2.1 hz.2.2 j J zero_lt_one
  have h₃ := offset_estimate κ a₀ (speed a s) hz.2.1 zero_lt_one hN
  refine (hd.trans h₃).mono ?_
  unfold angularPrice
  simp only [div_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add ?_ ?_
  · linarith only [hw]
  · change 2*(2*(|a₀| *(1/N^2)+|speed a s-a₀|))^2*1+16 ≤ _
    gcongr

variable [NeZero (d-1)]

theorem uniform_time (C : Cutoff) (j : Fin n)
    (J : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ)
    (hJ : J.Physical) (hP : S.h = swapM) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ z in stages, ∀ (_ : NeZero z.1) (f : Family (widths z) z.2.1),
      ∀ s : ℝ, |s| ≤ 1 → SampleEstimate J C f (lattice z) s D := by
  obtain ⟨B,hB⟩ : ∃ B, Envelope C d B := residual_bound C d
  obtain ⟨B',hB'⟩ := moment_budget C d
  let K := (Fintype.card (Fin (d-1)):ℝ) * ∑ a : Fin (d-1), angularPrice a B
  refine ⟨2*(1+|K|)+20,by linarith [abs_nonneg K],?_⟩
  have hx := time_limit hJ hP (S.V.herm j) (S.V.trace_T j) (basis_charge S j).2 C
  filter_upwards [stage_ok d,hx 1 zero_lt_one,
    eventually_all.mpr (angular_estimate hB j J),
    (loss_limit d B').eventually (gt_mem_nhds zero_lt_one)] with z hz ht he hl hm f s hs
  have h₁ := PhaseEstimate.sum (fun a => he a s hs)
  have h₂ : PhaseEstimate κ (lattice z) (shearPhase J C (widths z) (lattice z) s)
      (linearShift (lattice z) (-4*s)) K := by
    have h₃ : (fun w => ∑ a : Fin (d-1), linearShift (Ω:=Ω) (lattice z) (speed a s) w) =
        linearShift (lattice z) (-4*s) := by
      funext w
      simp only [linearShift,Finset.sum_neg_distrib,←Finset.sum_mul,speed_sum S.two_le]
    rw [← h₃]
    exact h₁
  have h₃ : PhaseEstimate κ (lattice z) (movingTime J C (widths z) (lattice z) s)
      (movingTarget J (lattice z) s) (2*(1+K)) := by
    convert ht.add h₂ using 1
    · funext w
      exact movingTime_eq J C f hs _ _
    funext w
    dsimp [freeTime,linearShift,movingTarget]
    ring
  refine SampleEstimate.of_phase j J hB' f hs hz.2.2 hz.2.1 zero_lt_one h₃ ?_
  change lossRate d B' z.2.1 < 1 at hl
  linarith [le_abs_self K]

end Kpz.Profile.Gauge.Shear
