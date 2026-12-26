import Kpz.ThermalState.Variance

/-!
# The crossing sum counts a separation once for each cut it spans

We index each pair on opposite sides of the cut by its two distances
from the nearest sites of the cut. A uniform geometric bound gives
dominated convergence on this quadrant. Summing along an antidiagonal
then produces the separation as a multiplicity.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- The static first moment on the positive half-line. -/
def crossingMoment (C : ℝ → ℤ → ℝ) (β : ℝ) :=
  ∑' m : ℕ, ((m+1:ℕ):ℝ) * C β (m+1:ℕ)

/-- The finite crossing correlation is the sum of the correlations
over pairs on the two sides of the cut. -/
def finiteCrossing (η : Bond d) (q : One d) (β : ℝ) (n : ℕ) :=
  gibbs (chainH η n) β (left (cut n) q * right (cut n) q)

def leftSite (n a : ℕ) : Fin (edges n+1) := ⟨n+1-a, by unfold edges; omega⟩

def rightSite (n b : ℕ) (hb : b ≤ n) : Fin (edges n+1) :=
  ⟨n+2+b, by unfold edges; omega⟩

lemma offset_crossing {p : ℕ × ℕ} (hp : p.1 ≤ n+1 ∧ p.2 ≤ n) :
    offset (leftSite n p.1) (rightSite n p.2 hp.2) = ((p.1+p.2+1:ℕ):ℤ) := by
  simp only [offset, leftSite, rightSite]
  omega

/-- Extend a finite-volume crossing pair by zero outside the allowed quadrant. -/
def quadrant (η : Bond d) (q : One d) (β : ℝ) (n : ℕ) (p : ℕ × ℕ) :=
  if hp : p.1 ≤ n+1 ∧ p.2 ≤ n then
    gibbs (chainH η n) β (loc (leftSite n p.1) q * loc (rightSite n p.2 hp.2) q)
  else 0

theorem finiteCrossing_tsum (η : Bond d) (q : One d) (β : ℝ) (n : ℕ) :
    finiteCrossing η q β n = ∑' p, quadrant η q β n p := by
  have hs (p : ℕ × ℕ) (hp : p ∉ range (n+2) ×ˢ range (n+1)) : quadrant η q β n p = 0 := by
    simp only [mem_product, mem_range] at hp
    exact dite_eq_right (by omega)
  rw [finiteCrossing, left, right, Finset.sum_mul, gibbs_sum, tsum_eq_sum hs]
  simp only [Finset.mul_sum, gibbs_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => (n+1-p.1.val, p.2.val-(n+2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_Iio, mem_Ici, Fin.lt_def, Fin.le_def, cut, middle, Fin.val_succ] at hp
    simp only [mem_product, mem_range]
    have h := p.2.isLt
    unfold edges at h
    omega
  · intro p hp p' hp' he
    simp only [mem_product, mem_Iio, mem_Ici, Fin.lt_def, Fin.le_def, cut, middle,
      Fin.val_succ] at hp hp'
    rw [Prod.mk.injEq] at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p hp
    simp only [mem_product, mem_range] at hp
    refine ⟨(leftSite n p.1, rightSite n p.2 (by omega)), ?_, ?_⟩
    · simp only [mem_product, mem_Iio, mem_Ici, Fin.lt_def, Fin.le_def, cut, middle,
        Fin.val_succ, leftSite, rightSite]
      omega
    · apply Prod.ext <;> simp only [leftSite, rightSite] <;> omega
  · intro p hp
    simp only [mem_product, mem_Iio, mem_Ici, Fin.lt_def, Fin.le_def, cut, middle, Fin.val_succ] at hp
    have h := p.2.isLt
    unfold edges at h
    have hx : n+1-p.1.val ≤ n+1 ∧ p.2.val-(n+2) ≤ n := by omega
    rw [quadrant, dite_eq_left hx]
    have h₁ : leftSite n (n+1-p.1.val) = p.1 := Fin.ext (by simp only [leftSite]; omega)
    have h₂ : rightSite n (p.2.val-(n+2)) hx.2 = p.2 := Fin.ext (by simp only [rightSite]; omega)
    rw [h₁,h₂]

variable {v : Fin N → ℝ} {C : ℝ → ℤ → ℝ} {T K ρ β : ℝ}

variable {q : One d}

/-- A crossing pair at fixed distances from the cut has its bulk value
whenever the pair estimate holds on the inner half of the interval. -/
theorem tendsto_quadrant_of_pair (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hpairs : ∀ n (i j : Fin (edges n+1)), innerLeft n ≤ i → i ≤ innerRight n →
      ‖gibbs (chainH η n) β (loc i q * loc j q) - (C β (offset i j):ℂ)‖ ≤ K * ρ^n)
    (p : ℕ × ℕ) :
    Tendsto (fun n => quadrant η q β n p) atTop (𝓝 (C β (p.1+p.2+1:ℕ):ℂ)) := by
  have hw : Tendsto (fun n : ℕ => K * ρ^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw
  filter_upwards [eventually_ge_atTop (2*p.1 + p.2 + 1)] with n hn
  have hp : p.1 ≤ n+1 ∧ p.2 ≤ n := by omega
  have hl : innerLeft n ≤ leftSite n p.1 := by
    simp only [Fin.le_def, innerLeft, leftSite, margin]
    omega
  have hr : leftSite n p.1 ≤ innerRight n := by
    simp only [Fin.le_def, innerRight, leftSite, margin, edges]
    omega
  rw [quadrant, dite_eq_left hp, ← offset_crossing hp]
  exact hpairs n _ _ hl hr

theorem LocalEstimates.tendsto_quadrant (E : LocalEstimates V η v C T K ρ)
    (hβ : |β| ≤ T) (p : ℕ × ℕ) :
    Tendsto (fun n => quadrant η (V.act v) β n p) atTop (𝓝 (C β (p.1+p.2+1:ℕ):ℂ)) :=
  tendsto_quadrant_of_pair E.rho_nonneg E.rho_lt_one (E.pair β hβ) p

open Finset.HasAntidiagonal in
private theorem sum_diagonals {F : ℕ → ℂ}
    (hs : Summable (fun p : ℕ × ℕ => F (p.1+p.2))) :
    (∑' p : ℕ × ℕ, F (p.1+p.2)) = ∑' m : ℕ, ((m+1:ℕ):ℂ) * F m := by
  have h (m : ℕ) : ((m+1:ℕ):ℂ) * F m =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, F (p.1+p.2) := by
    calc
      _ = ∑ _ ∈ Finset.HasAntidiagonal.antidiagonal m, F m := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun p hp =>
        congrArg F (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
  conv_rhs => enter [1, m]; rw [h m, ← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← sigmaAntidiagonalEquivProd.tsum_eq (_ : ℕ × ℕ → ℂ)]
  exact (sigmaAntidiagonalEquivProd.summable_iff.mpr hs).tsum_sigma'
    (fun _ => (hasSum_fintype _).summable)

/-- For a compact temperature interval the sum is absolutely convergent. -/
theorem summable_crossing_of_decay (hK : 0 ≤ K) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hbulk : ∀ z : ℤ, |C β z| ≤ K * ρ ^ z.natAbs) :
    Summable (fun p : ℕ × ℕ => (C β (p.1+p.2+1:ℕ):ℂ)) := by
  have hs := (summable_geometric_of_lt_one hr hr').norm
  refine ((summable_mul_of_summable_norm hs hs).mul_left K).of_norm_bounded fun p => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, ← pow_add]
  refine (hbulk _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [Int.natAbs_natCast]
  exact pow_le_pow_of_le_one hr hr'.le (Nat.le_succ _)

theorem LocalEstimates.summable_crossing (E : LocalEstimates V η v C T K ρ)
    (hβ : |β| ≤ T) :
    Summable (fun p : ℕ × ℕ => (C β (p.1+p.2+1:ℕ):ℂ)) :=
  summable_crossing_of_decay E.K_nonneg E.rho_nonneg E.rho_lt_one (E.majorant hβ)

theorem tsum_crossing_of_summable
    (hs : Summable (fun p : ℕ × ℕ => (C β (p.1+p.2+1:ℕ):ℂ))) :
    (∑' p : ℕ × ℕ, (C β (p.1+p.2+1:ℕ):ℂ)) = (crossingMoment C β:ℂ) := by
  have h := sum_diagonals (F := fun m => (C β (m+1:ℕ):ℂ)) hs
  rw [h, crossingMoment, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]

theorem LocalEstimates.tsum_crossing (E : LocalEstimates V η v C T K ρ)
    (hβ : |β| ≤ T) :
    (∑' p : ℕ × ℕ, (C β (p.1+p.2+1:ℕ):ℂ)) = (crossingMoment C β:ℂ) :=
  tsum_crossing_of_summable (E.summable_crossing hβ)

/-- The extra hypothesis concerns pairs close to opposite free ends,
which are absent from bulk convergence estimates for an interior site. -/
theorem tendsto_crossing_of_quadrant
    (hsum : Summable (fun p : ℕ × ℕ => (C β (p.1+p.2+1:ℕ):ℂ)))
    (hpairs : ∀ p : ℕ × ℕ,
      Tendsto (fun n => quadrant η q β n p) atTop (𝓝 (C β (p.1+p.2+1:ℕ):ℂ)))
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (hdecay : ∀ n, ∀ i ∈ Iio (cut n), ∀ j ∈ Ici (cut n),
      ‖gibbs (chainH η n) β (loc i q * loc j q)‖ ≤ B * r ^ (offset i j).natAbs) :
    Tendsto (finiteCrossing η q β) atTop (𝓝 (crossingMoment C β:ℂ)) := by
  have hs := (summable_geometric_of_lt_one hr hr').norm
  have hb := (summable_mul_of_summable_norm hs hs).mul_left B
  rw [← tsum_crossing_of_summable hsum]
  simp_rw [show finiteCrossing η q β = fun n =>
      ∑' p, quadrant η q β n p from funext (finiteCrossing_tsum _ _ _)]
  apply tendsto_tsum_of_dominated_convergence hb hpairs
  refine Eventually.of_forall fun n p => ?_
  unfold quadrant
  split_ifs with hp
  · have hi : leftSite n p.1 ∈ Iio (cut n) := by
      simp only [mem_Iio, Fin.lt_def, cut, middle, Fin.val_succ, leftSite]
      omega
    have hj : rightSite n p.2 hp.2 ∈ Ici (cut n) := by
      simp only [mem_Ici, Fin.le_def, cut, middle, Fin.val_succ, rightSite]
      omega
    refine (hdecay n _ hi _ hj).trans ?_
    rw [offset_crossing hp, Int.natAbs_natCast, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr'.le (Nat.le_succ _)) hB
  · rw [norm_zero]
    positivity

theorem LocalEstimates.tendsto_finiteCrossing (E : LocalEstimates V η v C T K ρ)
    (hβ : |β| ≤ T) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (hdecay : ∀ n, ∀ i ∈ Iio (cut n), ∀ j ∈ Ici (cut n),
      ‖gibbs (chainH η n) β (spin V v i * spin V v j)‖ ≤ B * r ^ (offset i j).natAbs) :
    Tendsto (finiteCrossing η (V.act v) β) atTop (𝓝 (crossingMoment C β:ℂ)) :=
  tendsto_crossing_of_quadrant (E.summable_crossing hβ) (E.tendsto_quadrant hβ) hB hr hr' hdecay

end Kpz.ThermalState
