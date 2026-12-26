import Kpz.ThermalCorrected.ProductErasure
import Kpz.ThermalCorrected.EndSusceptibility
import Kpz.ThermalCorrected.CorrectedAverage
import Kpz.ThermalCorrected.CorrectedLine

/-!
# Superdiffusion for a local correction to the spin Yangian

The averages of rows on arbitrarily many scales give the upper bound on the transport of the spin. With the response to a small twist of the registers they determine the powers of all
components of the spin.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m₀ r₀ : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {κ : ℝ} {γ : Type} [Fintype γ] [DecidableEq γ] {P₀ : Pattern S γ} {f : Completion S}

/-- The currents of the averages of rows are almost as small as the inverse of the length to the power one third. -/
theorem scaled_rows (hη : Isotropic η S) (hB : P₀.Boundary η f κ m₀) (h : (P₀.tagged κ).Passes r₀) (hw : ∀ c, (P₀.tagged κ).width c ≤ r₀) (β : ℝ)
    {ξ : Bond d} {f' : Completion S} {field : Option (One d)}
    (H : EquilibriumRows P₀ η f ξ f' β field) (hn : S 2 ≠ 0) :
    RowBounds η (S 2) β field := by
  have hξ := (H.flows hη).thermal
  have hp : 0 < (GibbsLimit.canonical ξ β).susceptibility (S 2) := (GibbsLimit.canonical ξ β).susceptibility_positive (S 2) (hη.basis_trace 2) hn
  have hχ : 0 < Kpz.ThermalState.susceptibility ξ (S 2) β := by rwa [static_eq _ (hη.herm 2) (hξ.basis_zero 2 β)] at hp
  intro ε hε
  obtain ⟨A,hA,hAε⟩ : ∃ A : ℕ, 10 ≤ A ∧ 5 ≤ A*ε := by
    obtain ⟨A,hA⟩ := exists_nat_ge (5/ε)
    refine ⟨max 10 A,le_max_left _ _,?_⟩
    rw [← div_le_iff₀ hε]
    exact hA.trans (by exact_mod_cast le_max_right _ _)
  have hA' : (10:ℝ) ≤ A := by exact_mod_cast hA
  have hG : (0:ℝ) < 3*(A:ℝ)^2 := by positivity
  obtain ⟨B,K,v,hB₀,hK,hr⟩ := exists_averages hη hB h hw β H hχ hn hA
  refine ⟨B,K*2^(2*A^2+8*A+5)+K*2^(3*A+4),4,v,hB₀,le_rfl,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with r ⟨b,hs,Q,hv,h₁,h₂⟩ hr₁
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr₁
  have hr₀ : (0:ℝ) < r := by linarith
  have hb := hs.one_le
  have k₁ : (b:ℝ)^(2*A^2+8*A+5) ≤ 2^(2*A^2+8*A+5)*(r:ℝ)^(2/3+ε) := by
    refine (hs.pow_le (by omega) _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr' ?_) (by positivity))
    rw [div_le_iff₀ hG]
    push_cast
    nlinarith
  have k₂ : (b:ℝ)^(2*A+4)*((b:ℝ)^A/(b:ℝ)^(A^2)) ≤ 2^(3*A+4)*(r:ℝ)^(-1/3+ε) := by
    have k₃ : (b:ℝ)^(3*A+4) ≤ 2^(3*A+4)*(r:ℝ)^ε := by
      refine (hs.pow_le (by omega) _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr' ?_) (by positivity))
      rw [div_le_iff₀ hG]
      push_cast
      nlinarith
    have k₄ : 0 < (r:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hr₀ _
    calc _ = (b:ℝ)^(3*A+4)/(b:ℝ)^(A^2) := by rw [show 3*A+4 = (2*A+4)+A by ring,pow_add]; ring
      _ ≤ (2^(3*A+4)*(r:ℝ)^ε)/(r:ℝ)^(1/3:ℝ) := div_le_div₀ (by positivity) k₃ k₄ (hs.root (by omega))
      _ = _ := by rw [mul_div_assoc,← Real.rpow_sub hr₀]; congr 2; ring
  refine ⟨Q,hv,fun j k => (h₁ j k).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)),fun k => (h₂ k).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
  · have : 0 ≤ K*2^(3*A+4)*(r:ℝ)^(2/3+ε) := by positivity
    calc _ ≤ K*(2^(2*A^2+8*A+5)*(r:ℝ)^(2/3+ε)) := mul_le_mul_of_nonneg_left k₁ hK
      _ ≤ _ := by linarith
  · have : 0 ≤ K*2^(2*A^2+8*A+5)*(r:ℝ)^(-1/3+ε) := by positivity
    calc _ ≤ K*(2^(3*A+4)*(r:ℝ)^(-1/3+ε)) := mul_le_mul_of_nonneg_left k₂ hK
      _ ≤ _ := by linarith

theorem corrected_waves (hη : Isotropic η S) (hB : P₀.Boundary η f κ m₀) (h : (P₀.tagged κ).Passes r₀) (hw : ∀ c, (P₀.tagged κ).width c ≤ r₀) (β : ℝ) (hn : S 2 ≠ 0) :
    SmallWaves η (S 2) β := by
  have hp : 0 < (GibbsLimit.canonical η β).susceptibility (S 2) := (GibbsLimit.canonical η β).susceptibility_positive (S 2) (hη.basis_trace 2) hn
  exact (scaled_rows hη hB h hw β (.thermal β) hn).thermal
    (GibbsLimit.canonical η β) (hη.conserves 2) hp (hη.herm 2)
/-- The spin and current bounds with zero physical inverse temperature and a fixed field. -/
theorem product_small (hη : Isotropic η S) (hB : P₀.Boundary η f κ m₀) (h : (P₀.tagged κ).Passes r₀) (hw : ∀ c, (P₀.tagged κ).width c ≤ r₀) {ψ : One d}
    (hc : η.Conserves ψ) (hp : P₀.Neutral ψ) (hf : Commute ψ f.first) (hn : S 2 ≠ 0) :
    SmallWaves η (S 2) 1 (some ψ) :=
  (scaled_rows hη hB h hw 1 (.product hp hc hf) hn).product (hη.conserves 2) (hη.herm 2)

/-- Superdiffusion of the spin for a local correction to the spin Yangian. The energy of an interval may contain complete terms at its first and
last site. The upper bound holds at every temperature. Where the overlap `L` is nonzero,
all three laws have exponent three halves. If the boundary coefficient is nonzero, the exceptional inverse temperatures form a locally finite set that excludes zero. -/
theorem corrected_transport (hη : Isotropic η S) (hB : P₀.Boundary η f κ m₀) (h : (P₀.tagged κ).Passes r₀) (hw : ∀ c, (P₀.tagged κ).width c ≤ r₀) (hn : S 2 ≠ 0) :
    let L := P₀.coupling f κ η
    AnalyticOnNhd ℝ L Set.univ ∧ L 0 = κ*(ntr (S 2*S 2)).re ∧
    (κ ≠ 0 → L 0 ≠ 0 ∧ ∀ K : Set ℝ, IsCompact K → {β ∈ K | L β = 0}.Finite) ∧
    (∀ β v, ∀ hv : FiniteRow.component S v ≠ 0, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → w ≤ 1 →
      (thermalCharge η β (FiniteRow.component S v) (hη.component_conserved v) (hη.component_trace v) hv).spectrum.symm.currentMass k w ≤ C*w^(2/3-ε)) ∧
    (∀ β, L β ≠ 0 → ∀ v, FiniteRow.component S v ≠ 0 → ThreeHalves η (FiniteRow.component S v) β) := by
  have he := hB.flux hη hw
  have hχ (β : ℝ) : 0 < Kpz.ThermalState.susceptibility η (S 2) β := by
    have hp := (GibbsLimit.canonical η β).susceptibility_positive (S 2) (hη.basis_trace 2) hn
    rwa [static_eq _ (hη.herm 2) (hη.basis_zero 2 β)] at hp
  obtain ⟨h₁,h₂,h₃,h₅,h₆⟩ := hη.thermal_line (fun n => (P₀.tagged κ).charge (n+1)) he
    (fun β => corrected_waves hη hB h hw β hn) fun β => SpinMoment.Pattern.linear_response hη hB h hw β (hχ β)
  rw [h₁] at h₂ h₃ h₆
  exact ⟨h₂,edgeResponse_trace η he.moment,fun hκ => h₃ (mul_ne_zero hκ (spin_trace_pos (hη.herm 2) hn).ne'),h₅,h₆⟩

end Kpz.ThermalCorrected
