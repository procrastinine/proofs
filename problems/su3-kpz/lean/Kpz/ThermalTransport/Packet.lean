import Kpz.ThermalTransport.Wave
import Kpz.Fibre.Plancherel

/-!
# Physical wave packets

For a centered equilibrium observable, summing its translates with a
Fourier phase and dividing by the square root of the interval length
preserves the mean squared norm. This identity holds on the completed
physical Hilbert space, so the observable need not be local.
-/

noncomputable section

open Filter MeasureTheory Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {a b : H}

/-- Fourier wave normalized by the square root of its length. -/
def packet (k : ℝ) (N : ℕ) : H →L[ℂ] H :=
  (((Real.sqrt (N:ℝ))⁻¹:ℝ):ℂ) •
    ∑ n ∈ Finset.range N, ph k n • (E.T n).toContinuousLinearMap

theorem packet_apply (k : ℝ) (N : ℕ) (v : H) :
    E.packet k N v = (((Real.sqrt (N:ℝ))⁻¹:ℝ):ℂ) • E.wave v k N := by
  simp [packet, wave]

theorem packet_commute (k : ℝ) (N : ℕ) {M : H →L[ℂ] H}
    (hM : ∀ m v, E.T m (M v) = M (E.T m v)) (v : H) :
    E.packet k N (M v) = M (E.packet k N v) := by
  simp only [packet_apply, wave, map_sum, map_smul, hM]

theorem packet_time (k : ℝ) (N : ℕ) (t : ℝ) (v : H) :
    E.packet k N (E.U t v) = E.U t (E.packet k N v) :=
  E.packet_commute k N (fun m => E.commute m t) v

theorem continuous_packet (N : ℕ) (v : H) :
    Continuous fun k => E.packet k N v := by
  simp only [packet_apply,wave]
  apply Continuous.const_smul
  refine continuous_finsetSum _ (fun n _ => ?_)
  exact (continuous_ph n).smul continuous_const

theorem packet_pair (k : ℝ) (N : ℕ) (v w : H) :
    ⟪E.packet k N v,E.packet k N w⟫_ℂ = ⟪E.wave v k N,E.wave w k N⟫_ℂ / N := by
  rw [packet_apply,packet_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc,← sq,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),
    Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

theorem packet_limit (ha : a ∈ E.core) (hb : b ∈ E.core) (k t : ℝ) :
    Tendsto (fun N : ℕ => ⟪E.packet k N a,E.U t (E.packet k N b)⟫_ℂ)
      atTop (𝓝 (E.phi a b k t)) := by
  simp only [← packet_time,packet_pair]
  have eq : ∀ N, E.wave (E.U t b) k N = E.U t (E.wave b k N) := fun N => by
    simp only [wave,map_sum,map_smul,E.commute]
  simpa only [eq] using E.wave_limit ha hb k t

theorem integral_phase (a : ℝ) (m : ℤ) :
    ∫ k in a..a + 2 * Real.pi, ph k m =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have e : (fun k => ph (a+k) m) = (fun k => ph a m * Fibre.ph k (-m)) := by
    funext k
    unfold ph Fibre.ph
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := intervalIntegral.integral_comp_add_left (fun k => ph k m)
    (a := 0) (b := 2 * Real.pi) a
  rw [add_zero] at h
  rw [← h,e,intervalIntegral.integral_const_mul,Fibre.integral_ph]
  by_cases hm : m = 0 <;> simp [hm, ph]

omit [CompleteSpace H] in
/-- Orthogonality for a finite Fourier series with Hilbert space coefficients. -/
theorem integral_fourier_sum (v : ℕ → H) (N : ℕ) (a : ℝ) :
    ∫ k in a..a + 2 * Real.pi, ‖∑ i ∈ Finset.range N, ph k i • v i‖^2 =
      2 * Real.pi * ∑ i ∈ Finset.range N, ‖v i‖^2 := by
  let w (k : ℝ) := ∑ i ∈ Finset.range N, ph k i • v i
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h (k : ℝ) : ((‖w k‖^2:ℝ):ℂ) = ⟪w k,w k⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  change ∫ k in a..a + 2 * Real.pi, ((‖w k‖^2:ℝ):ℂ) = _
  simp_rw [h]
  let f (i j : ℕ) (k : ℝ) :=
    ph k ((j:ℤ) - i) * ⟪v i,v j⟫_ℂ
  have hf (i j : ℕ) : Continuous (f i j) :=
    (continuous_ph _).mul continuous_const
  have e (k : ℝ) : ⟪w k,w k⟫_ℂ =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j k := by
    unfold w
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, f,
      ← ph_neg, ← mul_assoc, ← ph_add, sub_eq_neg_add,add_comm]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun i k => ∑ j ∈ Finset.range N, f i j k)
    (fun i _ => (continuous_finsetSum _ fun j _ => hf i j).intervalIntegrable _ _)]
  have eq (i : ℕ) (hi : i ∈ Finset.range N) :
      ∫ k in a..a + 2 * Real.pi, ∑ j ∈ Finset.range N, f i j k =
        ((2 * Real.pi : ℝ) : ℂ) * (‖v i‖ : ℂ)^2 := by
    rw [intervalIntegral.integral_finsetSum (f := f i)
      (fun j _ => (hf i j).intervalIntegrable _ _),Finset.sum_eq_single_of_mem i hi]
    · simp [f,intervalIntegral.integral_mul_const,integral_phase,inner_self_eq_norm_sq_to_K]
    · intro j _ hji
      simp [f,intervalIntegral.integral_mul_const,integral_phase,sub_eq_zero,hji]
  rw [Finset.sum_congr rfl eq,← Finset.mul_sum]
  push_cast
  rfl

/-- The mean norm squared of a normalized wave packet equals the original
norm squared for every positive length. -/
theorem integral_packet (v : H) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    ∫ k in a..a + 2 * Real.pi, ‖E.packet k N v‖^2 = 2 * Real.pi * ‖v‖^2 := by
  simp only [packet_apply,wave,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (N:ℝ))⁻¹),mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [intervalIntegral.integral_const_mul,integral_fourier_sum (fun i => E.T i v)]
  simp only [LinearIsometry.norm_map,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

end Kpz.ThermalTransport.Equilibrium
