import Kpz.ThermalState.Clustering

/-!
# The Yangian overlap from local thermal correlations

Starting with one nonzero direction in the two-site test, we work in
every Lie direction. Summing the estimates for the local insertions
leaves at most a cubic polynomial in the chain length times an
exponential error. This proves convergence of the ordinary current
overlap, including at zero inverse temperature.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

section Linearity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] (H A : Matrix ι ι ℂ) (β u : ℝ)
    (s : Finset κ) (f : κ → Matrix ι ι ℂ)

theorem centered_sum : centered H β (∑ i ∈ s, f i) = ∑ i ∈ s, centered H β (f i) := by
  simp only [centered, gibbs_sum, Finset.sum_sub_distrib, Finset.sum_smul]

theorem strip_sum_right :
    strip H β A (∑ i ∈ s, f i) u = ∑ i ∈ s, strip H β A (f i) u := by
  rw [strip, Finset.mul_sum, gibbs_sum]
  rfl

theorem connected_sum_left :
    connected H β (∑ i ∈ s, f i) A = ∑ i ∈ s, connected H β (f i) A := by
  simp only [connected, Finset.sum_mul, gibbs_sum, Finset.sum_sub_distrib]

theorem connected_sum_right :
    connected H β A (∑ i ∈ s, f i) = ∑ i ∈ s, connected H β A (f i) := by
  simp only [connected, Finset.mul_sum, gibbs_sum, Finset.sum_sub_distrib]

end Linearity

omit [NeZero d] in
theorem crossing_sum (V : Rep G (Fin d)) (v : Fin N → ℝ) (n : ℕ) :
    spinDeriv (chainQ (V.act v) n) (chainY V v n) =
      ∑ a, ∑ x ∈ Iio (cut n), ∑ y ∈ Ici (cut n), pairTerm V v a x y := by
  rw [chainQ, chainY, spinDeriv, cut_expand]
  simp only [left, right, Finset.sum_mul, Finset.mul_sum, pairTerm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

namespace LocalEstimates

variable {v : Fin N → ℝ} {C : ℝ → ℤ → ℝ} {T K ρ β u : ℝ}
  (E : LocalEstimates V η v C T K ρ)

include E in
theorem interior_bound (hβ : |β| ≤ T) (n : ℕ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖strip (chainH η n) β (endSpin (V.act v) n)
      (centered (chainH η n) β (innerH η n) * chainQ (V.act v) n) u‖ ≤
        ((edges n+1:ℕ):ℝ)^2 * (K * ρ^n) := by
  have hk := E.K_nonneg
  have hr := E.rho_nonneg
  rw [innerH, bondEnergy, centered_sum, Finset.sum_mul, strip_sum_right, sq, mul_assoc]
  refine norm_edges_sum _ (by positivity) (fun j hj => ?_)
  rw [chainQ, left, Finset.mul_sum, strip_sum_right]
  exact norm_box_sum _ (by positivity) (fun x hx => E.inner β hβ n j hj x hx u hu)

include E in
theorem exterior_bound (hβ : |β| ≤ T) (n : ℕ) :
    ‖connected (chainH η n) β (chainH η n - innerH η n)
      (spinDeriv (chainQ (V.act v) n) (chainY V v n))‖ ≤
        ((edges n+1:ℕ):ℝ)^3 * ((N:ℝ)*K * ρ^n) := by
  have hk := E.K_nonneg
  have hr := E.rho_nonneg
  let m : ℝ := ((edges n+1:ℕ):ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hc : m^3 * ((N:ℝ)*K * ρ^n) = m * (N * (m * (m * (K * ρ^n)))) := by ring
  have hdiff : chainH η n - innerH η n = bondEnergy η (interior n)ᶜ :=
    energy_compl η (interior n)
  rw [hdiff, bondEnergy, connected_sum_left, crossing_sum, hc]
  refine norm_edges_sum _ (by positivity) (fun j hj => ?_)
  rw [connected_sum_right]
  refine norm_box_sum _ (by positivity) (fun a _ => ?_)
  rw [connected_sum_right]
  refine norm_box_sum _ (by positivity) (fun x hx => ?_)
  rw [connected_sum_right]
  exact norm_box_sum _ (by positivity) (fun y hy => E.outer β hβ n j hj a x hx y hy)

end LocalEstimates

variable {y : Fin N → ℝ} {C : ℝ → ℤ → ℝ}

lemma abs_segment_le (β v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : |v*β| ≤ |β| := by
  rw [abs_mul, abs_of_nonneg hv.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hv.2

/-- The susceptibility integral in the ordinary overlap formula. The
assumptions concern the Gibbs state on at most three local insertions.
The full ordered-charge sum is computed here. -/
theorem tendsto_chain_overlap (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (v : Fin N → ℝ) (β : ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) :
    Tendsto (chainOverlap V η v β) atTop
      (𝓝 ((σ:ℂ) * meanSusceptibility (spatialSum C) β)) := by
  obtain ⟨K,ρ,E⟩ := hstat |β|
  have hv := ht.all hi hy v
  have he₁ (n : ℕ) : spinDeriv (chainH η n) (chainY V v n) =
      (σ:ℂ) • endSpin (V.act v) n := hv.interval he hi (edges n)
  have he₂ (n : ℕ) : spinDeriv (innerH η n) (chainY V v n) =
      (σ:ℂ) • innerSpin (V.act v) n := interior_deriv he hi hv (inner_le n)
  have hr := E.rho_nonneg
  have hs := E.rho_lt_one
  have hk := E.K_nonneg
  have hw : Tendsto (fun n : ℕ => K * ρ^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hs).const_mul K
  rw [chain_overlap he hi v β]
  refine tendsto_overlap_of_ends (V := box d) (chain_Hermitian η) he₁ he₂
    (continuous_spatialSum hstat) (pairCost_tendsto_zero hk hr hs)
    (boxCost_tendsto_zero 2 hk hr hs)
    (boxCost_tendsto_zero 3 (mul_nonneg (Nat.cast_nonneg N) hk) hr hs)
    hw ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun n w hw' => E.interior_pair (abs_segment_le β w hw') n)
  · exact Eventually.of_forall (fun n w hw' _ hu =>
      E.interior_bound (abs_segment_le β w hw') n hu)
  · exact Eventually.of_forall (fun n w hw' => E.exterior_bound (abs_segment_le β w hw') n)
  · apply Eventually.of_forall
    intro n u hu
    rw [chain_current he hi v]
    exact E.boundary β le_rfl n u hu

/-- The cut commutator has a thermodynamic limit even though the
ordered charge need not have a finite norm in that limit. -/
theorem tendsto_chain_crossing (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (v : Fin N → ℝ) (β : ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) :
    Tendsto (fun n => gibbs (chainH η n) β
      (spinDeriv (chainQ (V.act v) n) (chainY V v n))) atTop
      (𝓝 ((β:ℂ) * ((σ:ℂ) * meanSusceptibility (spatialSum C) β))) := by
  obtain ⟨K,ρ,E⟩ := hstat |β|
  have hL := tendsto_chain_overlap he hi hy ht v β hstat
  rw [chain_overlap he hi v] at hL
  have hw : Tendsto (fun n : ℕ => |σ| * (K * ρ^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one E.rho_nonneg E.rho_lt_one).const_mul K).const_mul |σ|
  refine tendsto_crossing_of_overlap (V := box d) hL hw (Eventually.of_forall fun n u hu => ?_)
  have he₁ : spinDeriv (chainH η n) (chainY V v n) =
      (σ:ℂ) • endSpin (V.act v) n := ht.all_intervals he hi hy v (edges n)
  rw [he₁, strip_smul, chain_current he hi v, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (E.boundary β le_rfl n u hu) (abs_nonneg _)

end Kpz.ThermalState
