import Kpz.ThermalState.ChainLimit

/-!
# Susceptibility as a limit of spin fluctuations

The sum of the infinite-chain spin correlations can have terms of
either sign. To prove its nonnegativity, we average over a block whose
length and distance from the endpoints both go to infinity. At zero
inverse temperature the sum is just the one-site spin variance, so
continuity gives a strictly positive temperature average.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- The sites on which the interior energy acts. -/
def window (n : ℕ) := Icc (innerLeft n) (innerRight n)

/-- The number of lattice spacings from a site of the window to its nearer end. -/
def gap (i : Fin (edges n+1)) :=
  min (offset (innerLeft n) i).natAbs (offset (innerRight n) i).natAbs

theorem window_size (n : ℕ) : n+1 ≤ (window n).card := by
  simp only [window, Fin.card_Icc, innerLeft, innerRight, edges, margin]
  omega

theorem window_size_pos (n : ℕ) : 0 < ((window n).card : ℝ) := by
  exact_mod_cast Nat.lt_of_succ_le (le_trans (Nat.succ_le_succ (Nat.zero_le n)) (window_size n))

theorem window_grows : Tendsto (fun n => ((window n).card : ℝ)) atTop atTop := by
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (fun n => (Nat.le_succ n).trans (window_size n)) tendsto_id)

theorem window_missing {i : Fin (edges n+1)} (hi : i ∈ window n)
    (z : ℤ) (hz : z ∉ (window n).image (offset i)) :
    gap i ≤ 2 * z.natAbs := by
  simp only [window, mem_Icc, Fin.le_def] at hi
  simp only [gap, offset]
  by_contra! h
  have hl : ((innerLeft n).val : ℤ) ≤ z + i.val := by omega
  have hr : z + i.val ≤ (innerRight n).val := by omega
  apply hz
  refine mem_image.mpr ⟨⟨(z+i.val).toNat, by omega⟩, ?_, ?_⟩
  · simp only [window, mem_Icc, Fin.le_def]
    omega
  · simp only [offset]
    omega

theorem sum_offset_pow {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (i : Fin n)
    (s : Finset (Fin n)) :
    ∑ j ∈ s, ρ ^ (offset i j).natAbs ≤ geomMass ρ := by
  have h := (geom_summable hr hr').sum_le_tsum (s.image (offset i))
    (fun _ _ => pow_nonneg hr _)
  rw [sum_image (offset_injective i).injOn] at h
  exact h

theorem window_gap_sum {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (n : ℕ) :
    ∑ i ∈ window n, ρ ^ gap i ≤ 2 * geomMass ρ := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (sum_offset_pow hr hr' (innerLeft n) (window n))
    (sum_offset_pow hr hr' (innerRight n) (window n)))
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold gap
  rcases min_choice (offset (innerLeft n) i).natAbs (offset (innerRight n) i).natAbs with h|h
  · rw [h]
    exact le_add_of_nonneg_right (pow_nonneg hr _)
  · rw [h]
    exact le_add_of_nonneg_left (pow_nonneg hr _)

/-- Spin in the interior window of the growing chain. -/
def blockSpin (q : One d) (n : ℕ) := ∑ i ∈ window n, loc i q

/-- Mean square spin per site in the window. -/
def fluctuation (η : Bond d) (q : One d) (β : ℝ) (n : ℕ) :=
  (gibbs (chainH η n) β ((blockSpin q n)ᴴ * blockSpin q n)).re / (window n).card

theorem fluctuation_nonneg (η : Bond d) (q : One d) (β : ℝ) (n : ℕ) :
    0 ≤ fluctuation η q β n := by
  rw [fluctuation, gibbs_norm_sq _ _ _ (chain_Hermitian η n)]
  exact div_nonneg (div_nonneg (sq_nonneg _) (partition_pos _ _ (chain_Hermitian η n)).le)
    (window_size_pos n).le

variable {v y : Fin N → ℝ} {C : ℝ → ℤ → ℝ} {T K ρ β : ℝ}

theorem LocalEstimates.fluctuation_bound (E : LocalEstimates V η v C T K ρ)
    (hβ : |β| ≤ T) (n : ℕ) :
    |fluctuation η (V.act v) β n - spatialSum C β| ≤
    ((edges n+1:ℕ):ℝ) * (K * ρ^n) +
      (K * geomMass ρ * (2 * geomMass ρ)) / (window n).card := by
  let W := blockSpin (V.act v) n
  have hW : Wᴴ = W := by simp only [W, blockSpin, conjTranspose_sum, conjTranspose_loc, V.act_herm]
  have hcard := window_size_pos n
  let a : ℝ := ((edges n+1:ℕ):ℝ) * (K * ρ^n)
  let χ := spatialSum C β
  let f := fun i : Fin (edges n+1) => (gibbs (chainH η n) β (spin V v i * W)).re
  have hterm (i : Fin (edges n+1)) (hi : i ∈ window n) :
      |f i - χ| ≤ a + K * geomMass ρ * ρ ^ gap i := by
    have hi' := mem_Icc.mp hi
    have he := E.site_sum hβ i hi'.1 hi'.2 (window n) (window_missing hi)
    rw [mul_right_comm K]
    have hb := (Complex.abs_re_le_norm _).trans he
    rw [Complex.sub_re, Complex.ofReal_re] at hb
    exact hb
  have hsum : (gibbs (chainH η n) β (Wᴴ * W)).re = ∑ i ∈ window n, f i := by
    rw [hW]
    change (gibbs _ _ ((∑ i ∈ window n, spin V v i) * W)).re = _
    rw [Finset.sum_mul, gibbs_sum, Complex.re_sum]
  rw [fluctuation, hsum, div_sub' hcard.ne', abs_div, abs_of_pos hcard, div_le_iff₀ hcard,
    add_mul, div_mul_cancel₀ _ hcard.ne']
  have hχ : ((window n).card : ℝ) * χ = ∑ _ ∈ window n, χ := by
    rw [sum_const, nsmul_eq_mul]
  rw [hχ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_comm _ a]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (window_gap_sum E.rho_nonneg E.rho_lt_one n)
    (mul_nonneg E.K_nonneg (geomMass_nonneg E.rho_nonneg)))

theorem LocalEstimates.tendsto_fluctuation (E : LocalEstimates V η v C T K ρ)
    (hβ : |β| ≤ T) :
    Tendsto (fluctuation η (V.act v) β) atTop (𝓝 (spatialSum C β)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb := boxCost_tendsto_zero 1 E.K_nonneg E.rho_nonneg E.rho_lt_one
  have hl := hb.add (window_grows.const_div_atTop (K * geomMass ρ * (2 * geomMass ρ)))
  simp only [pow_one, add_zero] at hl
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (Real.norm_eq_abs _).trans_le (E.fluctuation_bound hβ n)) hl

theorem spatialSum_nonneg (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ)
    (β : ℝ) : 0 ≤ spatialSum C β := by
  obtain ⟨K,ρ,E⟩ := hstat |β|
  exact ge_of_tendsto (E.tendsto_fluctuation le_rfl) <|
    Eventually.of_forall (fluctuation_nonneg _ _ _)

theorem spatialSum_zero (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) :
    spatialSum C 0 = (ntr (V.act v * V.act v)).re := by
  obtain ⟨K,ρ,E⟩ := hstat |0|
  have ht := E.tendstoUniformlyOn_pair.tendsto_at (x := 0) (show |(0:ℝ)| ≤ |0| from le_rfl)
  have hc (n : ℕ) : gibbs (chainH η n) 0 (innerSpin (V.act v) n * chainQ (V.act v) n) =
      ntr (V.act v * V.act v) := by
    rw [innerSpin, chainQ, Matrix.sub_mul, gibbs_sub, trace_loc_left _ (V.trace_act v),
      trace_loc_left _ (V.trace_act v), ite_eq_left (innerLeft_lt_cut n),
      ite_eq_right (not_lt.mpr (cut_le_innerRight n)), sub_zero]
  simp only [hc] at ht
  exact congrArg Complex.re (tendsto_nhds_unique ht tendsto_const_nhds)

/-- A strict average follows from continuity and positivity at zero
inverse temperature. We do not require a positive lower bound on
susceptibility at the temperature of interest. -/
theorem spatialSum_mean_pos (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ)
    (hv : V.act v ≠ 0) (β : ℝ) :
    0 < meanSusceptibility (spatialSum C) β := by
  refine meanSusceptibility_pos (continuous_spatialSum hstat) (spatialSum_nonneg hstat) ?_ β
  rw [spatialSum_zero hstat]
  simpa only [V.act_herm] using re_ntr_conjTranspose_mul_self_pos _ hv

/-- For a nonzero end coefficient and a nonzero spin, the overlap at
every finite temperature is nonzero and has the sign of the coefficient. -/
theorem tendsto_chain_overlap_nonzero (he : η.h = toCfg h) (hi : Invariant V h)
    (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (hσ : σ ≠ 0)
    (hv : V.act v ≠ 0) (β : ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) :
    ∃ a : ℝ, 0 < σ * a ∧ a ≠ 0 ∧ Tendsto (chainOverlap V η v β) atTop (𝓝 (a:ℂ)) := by
  have hm := spatialSum_mean_pos hstat hv β
  refine ⟨σ * meanSusceptibility (spatialSum C) β, ?_, mul_ne_zero hσ hm.ne', ?_⟩
  · rw [← mul_assoc, ← sq]
    exact mul_pos (sq_pos_of_ne_zero hσ) hm
  · rw [Complex.ofReal_mul]
    exact tendsto_chain_overlap he hi hy ht v β hstat

end Kpz.ThermalState
