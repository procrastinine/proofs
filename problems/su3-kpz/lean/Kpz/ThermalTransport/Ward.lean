import Kpz.ThermalTransport.Continuity

/-!
# The Ward identity in a thermal state

For the spin, the local derivative is a spatial difference of currents.
Shifting the two arguments of the spatial Fourier pairing gives precisely
the square of the lattice multiplier. For the current, repeated time
derivatives are again local, so even frequency moments are bounded by
the static norms of these derivatives.
-/

noncomputable section

open MeasureTheory Set Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {a b v w q j : H}

theorem phi_T_left (a b : H) (x : ℤ) (k t : ℝ) :
    E.phi (E.T x a) b k t = ph k x * E.phi a b k t := by
  unfold phi
  rw [← (Equiv.addRight x).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight,E.inner_T,E.add,ph_add]
  rw [show -x + (m+x) = m by ring]; ring

theorem phi_T_right (a b : H) (x : ℤ) (k t : ℝ) :
    E.phi a (E.T x b) k t = conj (ph k x) * E.phi a b k t := by
  unfold phi
  rw [← tsum_mul_left,← (Equiv.addRight x).tsum_eq
    (fun m => conj (ph k x) * (ph k m * ⟪a,E.T m (E.U t b)⟫_ℂ))]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight,← E.commute,E.add,ph_add]
  linear_combination -(ph k m * ⟪a,E.T (m+x) (E.U t b)⟫_ℂ) * ph_conj_mul k x

theorem phi_difference (hj : j ∈ E.core) (k t : ℝ) :
    E.phi (E.T (-1) j - j) (E.T (-1) j - j) k t =
      ((Dk k ^ 2 : ℝ) : ℂ) * E.phi j j k t := by
  have hT := E.shift (-1) j hj
  have hl (a : H) (ha : a ∈ E.core) :
      E.phi (E.T (-1) j - j) a k t = E.phi (E.T (-1) j) a k t - E.phi j a k t := by
    unfold phi
    rw [← (E.summable_phi hT ha k t).tsum_sub (E.summable_phi hj ha k t)]
    exact tsum_congr fun m => by rw [inner_sub_left,mul_sub]
  have hr : E.phi j (E.T (-1) j - j) k t = E.phi j (E.T (-1) j) k t - E.phi j j k t := by
    unfold phi
    rw [← (E.summable_phi hj hT k t).tsum_sub (E.summable_phi hj hj k t)]
    exact tsum_congr fun m => by rw [map_sub,map_sub,inner_sub_right,mul_sub]
  rw [hl _ (E.core.sub_mem hT hj),E.phi_T_left,hr,E.phi_T_right,← Fibre.ph_factor]
  ring

/-- The Ward identity follows directly from the lattice continuity equation. -/
theorem ward (hq : q ∈ E.core) (hj : j ∈ E.core)
    (hd : ∀ t, HasDerivAt (fun s => E.U s q) (E.T (-1) (E.U t j) - E.U t j) t)
    (k : ℝ) :
    (E.μ q k).withDensity (fun ω => ENNReal.ofReal (ω^2)) =
      ENNReal.ofReal (Dk k^2) • E.μ j k := by
  have hb := E.core.sub_mem (E.shift (-1) j hj) hj
  have hd' (t : ℝ) : HasDerivAt (fun s => E.U s q) (E.U t (E.T (-1) j - j)) t := by
    rw [map_sub,← E.commute]; exact hd t
  rw [E.spectral_derivative hq hb hd' k]
  have : IsFiniteMeasure (ENNReal.ofReal (Dk k^2) • E.μ j k) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact Measure.ext_of_charFun (funext fun t => by
    rw [E.transform hb, E.phi_difference hj,Fibre.charFun_smul',
      ENNReal.toReal_ofReal (sq_nonneg _),E.transform hj])

theorem mass_bound (hv : v ∈ E.core) :
    ∃ B : ℝ, ∀ k, (E.μ v k).real univ ≤ B := by
  refine ⟨∑' m : ℤ, ‖⟪v,E.T m (E.U 0 v)⟫_ℂ‖,fun k => ?_⟩
  calc
    _ = ‖charFun (E.μ v k) 0‖ := by
      rw [charFun_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    _ = ‖E.phi v v k 0‖ := by rw [E.transform hv]
    _ ≤ _ := by
      simpa only [phi,norm_mul,norm_ph,one_mul] using
        norm_tsum_le_tsum_norm (E.summable_phi hv hv k 0).norm

/-- Uniform bounds at all nonnegative even orders. The constant can
depend on the observable and order, and is independent of momentum. -/
theorem even (n : ℕ) (hv : v ∈ E.core) :
    ∃ B : ℝ, ∀ k, Integrable (fun ω : ℝ => |ω|^(2*n)) (E.μ v k) ∧
      (∫ ω : ℝ, |ω|^(2*n) ∂E.μ v k) ≤ B := by
  induction n generalizing v with
  | zero =>
    obtain ⟨B,h⟩ := E.mass_bound hv
    exact ⟨B,fun k => by simpa using h k⟩
  | succ n ih =>
    obtain ⟨w,hw,hd⟩ := E.generator v hv
    obtain ⟨B,hB⟩ := ih hw
    refine ⟨B,fun k => ?_⟩
    have hh := hB k
    rw [← E.spectral_derivative hv hw hd] at hh
    have hf : Measurable (fun ω : ℝ => ENNReal.ofReal (ω^2)) := by fun_prop
    have ht : ∀ᵐ ω ∂E.μ v k, ENNReal.ofReal (ω^2) < ∞ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul' hf ht,
      integral_withDensity_eq_integral_toReal_smul hf ht] at hh
    have hpow (ω : ℝ) : (ENNReal.ofReal (ω^2)).toReal • |ω|^(2*n) = |ω|^(2*(n+1)) := by
      rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,
        show 2*(n+1) = 2 + 2*n by ring,pow_add,sq_abs]
    simpa only [hpow] using hh

end Kpz.ThermalTransport.Equilibrium
