import Kpz.ThermalRegister.CutTransfer

/-!
# A superdiffusive second moment without an upper bound

For every long time T one can find a time between T and a constant
multiple of T³ at which the physical second moment is at least a
positive constant times the four-thirds power of that time.
-/

noncomputable section

open Filter Topology Kpz.ThermalCurrent
namespace Kpz.ThermalTransport

/-- A quantitative version of a positive upper limit for the normalized
second moment, with a bound on the waiting time for a good scale. -/
def RecurrentSpreading (Y : Correlation) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : ℝ, 1 ≤ T →
    ∃ t : ℝ, T ≤ t ∧ t ≤ b*T^3 ∧ a*t^((4:ℝ)/3) ≤ Y.moment 2 t

namespace Charge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} (A : Charge E)

/-- The zero-momentum mass contained strictly below the inverse time
gives a lower bound on the second moment at that exact time. -/
theorem moment_of_mass {t w m : ℝ} (ht : 0 < t) (hw : w < t⁻¹) (hm : 0 < m)
    (hb : m ≤ A.spectrum.currentMass 0 w) :
    43/384 * t^2 * m ≤ A.correlation.moment 2 t := by
  obtain ⟨g,hg,hg'⟩ := continuous_between A.weak_symm_current hw
  have h₀ : m/2 < g 0 := by
    apply lt_of_lt_of_le (half_lt_self hm)
    refine le_trans ?_ (hg' 0).1
    rw [Spectrum.symm_currentMass,neg_zero]
    linarith
  have he : ∀ᶠ k in 𝓝[≠] (0:ℝ), 43/768 * t^2 * m ≤ A.spectrum.symm.departure k t / k^2 := by
    have h₁ : ∀ᶠ k in 𝓝 (0:ℝ), |k| ≤ 1 :=
      (continuous_abs.tendsto 0).eventually (ge_mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, h₁.filter_mono nhdsWithin_le_nhds,
      ((hg.tendsto 0).eventually (le_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds]
      with k hk hk' hk''
    have hne : k ≠ 0 := hk
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (A.spectrum.symm.departure_lower_at_cut k ht)
    have hlow : m/2 ≤ A.spectrum.symm.currentMass k t⁻¹ :=
      le_trans hk'' (hg' k).2
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (mul_le_mul (gradient_lower hk') hlow (by positivity) (sq_nonneg _))
      (by positivity : 0 ≤ 43/96*t^2))
  have hl := ge_of_tendsto (A.correlation.tendsto_second A.transform t) he
  linarith

private lemma scale_power {x : ℝ} (hx : 0 < x) :
    ((2*x)⁻¹^3)^((4:ℝ)/3) = (2*x)⁻¹^4 := by
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num

theorem recurrent_spreading (h : RecurrentMass A.spectrum.currentMass) :
    RecurrentSpreading A.correlation := by
  obtain ⟨M,K,r,hM,hK,hr,hs⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  refine ⟨43*M/1536,(8*K+N+1)^3,by positivity,by positivity,?_⟩
  intro T hT
  have hT' : 0 < T := zero_lt_one.trans_le hT
  let s := ⌈8*K*T+N⌉₊
  have h₁ : 8*K*T+N ≤ (s:ℝ) := Nat.le_ceil _
  have hs' : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₂ : (s:ℝ) ≤ (8*K+N+1)*T := by
    have h' : (s:ℝ) < 8*K*T+N+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg N) hT]
  have h₃ : N ≤ s := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity : 0 ≤ 8*K*T)).trans h₁
  obtain ⟨x,hx,hx',hm⟩ := hN s h₃ 0 (by simpa)
  have hp : 0 < x := (inv_pos.mpr hs').trans_le hx
  let t := (2*x)⁻¹^3
  have ht : 0 < t := by unfold t; positivity
  have ht' : 2*x^3 < t⁻¹ := by
    rw [show t⁻¹ = (2*x)^3 by simp [t]]
    nlinarith [show 0 < x^3 by positivity]
  refine ⟨t,?_,?_,?_⟩
  · rw [show t = (8*x^3)⁻¹ by unfold t; rw [inv_pow,mul_pow]; norm_num,
      ← one_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hs'
    have he := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs').mp hx') (by positivity : 0 ≤ 8*T)
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h₂) _
    exact (inv_le_comm₀ (by positivity) hs').mpr (hx.trans (by linarith))
  · refine le_trans ?_ (A.moment_of_mass ht ht' (by positivity) hm)
    unfold t
    rw [scale_power hp]
    exact le_of_eq (by field_simp; ring)

end Charge
end Kpz.ThermalTransport
