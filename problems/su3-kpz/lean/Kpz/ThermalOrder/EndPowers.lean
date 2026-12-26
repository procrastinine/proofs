import Kpz.ThermalOrder.PowerResponse
import Kpz.ThermalOrder.PowerSaving
import Kpz.ThermalOrder.EndResponse

/-!
# Powers strictly between diffusive and ballistic transport

Conservation of order bounds the response of the current from above by a power of the time smaller than one. A nonzero response at the left end of the conservation law bounds it from below by a positive
power. The two powers are determined by one exponent.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open scoped Topology

variable {d w m : ℕ} [NeZero d] {η : Bond d} {β δ : ℝ} {ψ : One d} {ι σ : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {c' : σ → ι × ι → ℝ} {Z L R : Obs d w} {q : One d}

/-- The conclusion that the transport of a conserved charge is faster than diffusive and slower than ballistic by powers. The response of the current on the time scale `T` is between multiples of
`T^(δ/(2+δ))` and `T^(1-δ)`, and the time average of the second moment is between multiples of `T^(1+δ/(2+δ))` and `T^(2-δ)`. The spin function in the first line is the limit of the open chains. -/
def BetweenPowers (η : Bond d) (β : ℝ) (ψ : One d) (δ : ℝ) (q : One d) : Prop :=
  ∃ (hψ : Admissible η ψ) (hc : η.Conserves q) (ht : trace q = 0) (hn : q ≠ 0), let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
    (∀ t x, Tendsto (polarSpin η β ψ q t x) atTop (𝓝 (A.correlation.C t x))) ∧ ∃ a C : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop,
      (a*T^(δ/(2+δ)) ≤ A.spectrum.symm.diffusivity T ∧ A.spectrum.symm.diffusivity T ≤ C*T^(1-δ)) ∧
      a*T^(1+δ/(2+δ)) ≤ T⁻¹*∫ t in (0:ℝ)..T, polarMoment η β ψ q 2 t ∧ T⁻¹*∫ t in (0:ℝ)..T, polarMoment η β ψ q 2 t ≤ C*T^(2-δ)

/-- A power saving in blocks and a nonzero end response give powers strictly between the diffusive and the ballistic one. -/
theorem EndConserved.betweenPowers (he : EndConserved η D c Z L R m) (hs : Saved η β ψ D δ) (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) (hδ : 0 < δ) (hδ' : δ ≤ 1/160) {v : ι → ℝ} (hv : v ≠ 0)
    (hqψ : Commute (chargeOf D v) ψ) (hℓ : Responds η β ψ L (chargeOf D v)) : BetweenPowers η β ψ (δ/4) (chargeOf D v) := by
  classical
  obtain ⟨hψ,hc,ht,hn,hlim,C,-,h₂,h₃⟩ := hs.slowed h hD hδ hδ' hv
  obtain ⟨ℓ,hℓ,hend⟩ := hℓ
  let q := chargeOf D v
  let G := hψ.limit β
  let A := polarCharge η β hψ.conserved hψ.herm q hc ht hn
  have hp := G.susceptibility_positive _ ht hn
  obtain ⟨a,ha,hlow⟩ := he.power_growth h hs hδ (by linarith) G hc hqψ hp (chargeOf_herm h v) (zero_spinAt (chargeOf_zero h v)) hℓ hend
  have hvar (t : ℝ) : polarMoment η β ψ (chargeOf D v) 2 t = A.spectrum.symm.variance 0 t := moment_variance hψ hc ht hn hlim t
  have hcont : Continuous (A.spectrum.symm.variance 0) := A.spectrum.symm.variance_time
  let α := δ/4
  have hα : 0 < α := by positivity
  let y := α/(2+α)
  refine ⟨hψ,hc,ht,hn,hlim,a/8,4*|C|,by positivity,?_⟩
  filter_upwards [hlow,eventually_ge_atTop 1] with T hT hT₁
  have hT₀ : 0 < T := by linarith
  change a*T^(2+y) ≤ ∫ s in (0:ℝ)..T, A.spectrum.symm.variance 0 s at hT
  have hpow (z : ℝ) : 0 < T^z := Real.rpow_pos_of_pos hT₀ z
  have p₁ : T^2*T^y = T^(2+y) := by rw [Real.rpow_add hT₀,← Real.rpow_natCast]; norm_num
  have p₂ : T*T^(1+y) = T^(2+y) := by
    calc _ = T^(1:ℝ)*T^(1+y) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hT₀]; congr 1; ring
  have hC : C ≤ |C| := le_abs_self C
  simp_rw [hvar]
  refine ⟨⟨?_,(h₂ T hT₁).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) (hpow _).le)⟩,?_,?_⟩
  · have h₄ := hT.trans (A.spectrum.symm.variance_diffusivity hT₀)
    change a/8*T^y ≤ A.spectrum.symm.diffusivity T
    rw [← p₁] at h₄
    refine le_of_mul_le_mul_left ?_ (show 0 < 8*T^2 by positivity)
    calc _ = a*(T^2*T^y) := by ring
      _ ≤ _ := h₄
  · rw [← div_eq_inv_mul,le_div_iff₀ hT₀]
    change a/8*T^(1+y)*T ≤ _
    calc _ = a/8*T^(2+y) := by rw [← p₂]; ring
      _ ≤ a*T^(2+y) := mul_le_mul_of_nonneg_right (by linarith) (hpow _).le
      _ ≤ _ := hT
  · rw [inv_mul_le_iff₀ hT₀]
    have h₄ (s : ℝ) (hs : s ∈ Set.Icc 0 T) : A.spectrum.symm.variance 0 s ≤ 4*|C| * T^(2-δ/4) := by
      rw [← hvar]
      refine (h₃ s).trans ?_
      have k₁ : 1+|s| ≤ 2*T := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
      calc _ ≤ |C| * (2*T)^(2-δ/4) := mul_le_mul hC (Real.rpow_le_rpow (by positivity) k₁ (by linarith)) (by positivity) (abs_nonneg C)
        _ = |C| * (2^(2-δ/4)*T^(2-δ/4)) := by rw [Real.mul_rpow (by norm_num) hT₀.le]
        _ ≤ |C| * (2^(2:ℝ)*T^(2-δ/4)) := by gcongr <;> linarith
        _ = _ := by norm_num; ring
    calc _ ≤ ∫ _s in (0:ℝ)..T, 4*|C| * T^(2-δ/4) := intervalIntegral.integral_mono_on hT₀.le (hcont.intervalIntegrable _ _) intervalIntegrable_const h₄
      _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- **Powers strictly between diffusive and ballistic transport from conserved ordered pairs and an end response.** One exponent applies to all combinations of the charges. The upper bounds do not need the
end response. -/
theorem superdiffusion_powers (ho : Ordered η D c') (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) : ∃ δ : ℝ, 0 < δ ∧ ∀ v : ι → ℝ, v ≠ 0 → Slowed η β ψ δ (chargeOf D v) ∧
    ∀ (w m : ℕ) (c : ι × ι → ℝ) (Z L R : Obs d w), EndConserved η D c Z L R m → Commute (chargeOf D v) ψ → Responds η β ψ L (chargeOf D v) → BetweenPowers η β ψ δ (chargeOf D v) := by
  obtain ⟨δ,hδ,hδ',hs⟩ := ho.saved h hD
  exact ⟨δ/4,by positivity,fun v hv => ⟨hs.slowed h hD hδ hδ' hv,fun w m c Z L R he hqψ hℓ => he.betweenPowers hs h hD hδ hδ' hv hqψ hℓ⟩⟩

variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

/-- The powers for the spins of an invariant interaction in a representation of a simple Lie algebra. -/
theorem spin_powers (hη : η.h = toCfg k) (hi : Kpz.Yangian.Invariant V k) (ho : ∀ a, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (fun p => 𝔤.f a p.1 p.2) Z L R m) (hV : ∃ v, V.act v ≠ 0) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin N → ℝ, V.act v ≠ 0 → Slowed η β 0 δ (V.act v) ∧
      ∀ (w m : ℕ) (c : Fin N × Fin N → ℝ) (Z L R : Obs d w), EndConserved η V.T c Z L R m → edgeResponse η β (atLeft L) (V.act v) ≠ 0 → BetweenPowers η β 0 δ (V.act v) := by
  obtain ⟨u,hu⟩ := hV
  obtain ⟨δ,hδ,h⟩ := superdiffusion_powers ⟨ho,structure_span 𝔤⟩ (spin_charges hη hi β) (spin_independent hu)
  refine ⟨δ,hδ,fun v hv => ?_⟩
  obtain ⟨h₁,h₂⟩ := h v fun h₀ => hv (by rw [h₀,V.act_zero])
  exact ⟨h₁,fun w m c Z L R he hℓ => h₂ w m c Z L R he (Commute.zero_right _) (response_eventually (charge_zeroSpin (spin_charges hη hi β) v) hℓ)⟩

end Kpz.ThermalOrder
