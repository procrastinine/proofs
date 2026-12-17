import Kpz.ThermalCorrected.TransportedSpin

/-!
# From thermal matrix elements to a transport estimate

The finite data consist of an incoming Hamiltonian, a commuting
Gibbs exponent, and a current measured in that state. All inputs
are ordinary matrices. A real correlation estimate on a bounded
time interval permits comparison with the infinite chain.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Corrected.Window Weighted

namespace FiniteRow

variable [Nonempty ι] {μ : Measure ℝ} {T D : ℝ}

/-- Compare the two physical correlations in the normalization used
for the current spectrum. -/
def Signal (μ : Measure ℝ) (T D L β : ℝ) (H K J : M ι) : Prop :=
  ∀ t : ℝ, |t| ≤ T →
    |(symPair K β J (evo H t J)).re / L - (charFun μ t).re| ≤ (D/T)^2

theorem Signal.close {J : M ι} (hs : Signal μ T D L β H K J)
    (F : Realization μ) (hH : Hᴴ = H) (hK : Kᴴ = K) (hc : Commute H K) (hL : 0 < L) :
    Close T D (waveMotion H) (wave K β L J) F.V F.x := by
  intro t ht
  rw [wave_evo hH hc,wave_inner hK β hL,← F.spectral.charFun_sm,F.measure]
  exact hs t ht

variable {J Z B : M ι}

def Signal.probe (hs : Signal μ T D L β H K J) (F : Realization μ)
    (hH : Hᴴ = H) (hK : Kᴴ = K) (hc : Commute H K) (hL : 0 < L) : Probe F T D where
  H := waveSpace ι
  V := waveMotion H
  group := wave_group hH
  x := wave K β L J
  close := hs.close F hH hK hc hL

def Signal.change (hs : Signal μ T D L β H K J) (F : Realization μ)
    (hH : Hᴴ = H) (hK : Kᴴ = K) (hc : Commute H K) (hL : 0 < L)
    (B Z : M ι)
    (he : ‖spinDeriv H B - (Z-J)‖ ≤ D/T * Real.sqrt L) :
    Transported (hs.probe F hH hK hc hL) where
  b := wave K β L B
  y := wave K β L (spinDeriv H B)
  z := wave K β L Z
  derivative := wave_derivative hH hc β L B
  error := by
    change ‖wave K β L _ - (wave K β L _ - wave K β L _)‖ ≤ _
    rw [← map_sub,← map_sub]
    exact (wave_bound hK β hL _).trans ((div_le_iff₀ (by positivity)).mpr he)

/-- A single row that meets the algebraic and Gibbs estimates supplies
the lower response. The two charge matrices may already be sums
with complex Fourier weights. -/
theorem response {k s : ℝ} {X : Spectrum} (F : Realization (X.I k))
    {A₀ B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hH : Hᴴ = H) (hK : Kᴴ = K) (hc : Commute H K) (hL : 0 < L)
    (U : unitary (M ι)) (A B H' : M ι)
    (ha : spinDeriv H A = -J) (hb : spinDeriv H' B = -J)
    (he : 2*‖(U:M ι)*H-H'*U‖*‖B‖ ≤ D/T * Real.sqrt L)
    (hi : Signal (X.I k) T D L β H K J)
    (ho : Signal (X.I k) T D L β H K (conjugate U⁻¹ J))
    (hn : (symPair K β (carried U A B) (carried U A B)).re / L ≤ (B₀*s^2)^2)
    (hl : A₀*s ≤ |(symPair K β J (carried U A B)).re / L|) :
    ∃ (R : Probe F T D) (W : Transported R),
      Close T D R.V W.z F.V F.x ∧ ‖W.b‖ ≤ B₀*s^2 ∧ A₀*s ≤ ‖⟪R.x,W.b⟫_ℂ‖ := by
  have hh := (error U A B J J H H' ha hb).trans he
  refine ⟨_,hi.change F hH hK hc hL _ _ hh,ho.close F hH hK hc hL,?_,?_⟩
  · exact le_of_sq_le_sq ((wave_norm_sq hK β hL _).trans_le hn) (by positivity)
  · rw [← wave_inner hK β hL] at hl
    exact hl.trans (Complex.abs_re_le_norm _)

/-- A reduced current and its finite primitive supply the input to
the uniform upper arc. -/
theorem erasure {k : ℝ} {X : Spectrum} (F : Realization (X.I k)) (ε : ℝ) (hD : 0 ≤ D)
    (hH : Hᴴ = H) (hK : Kᴴ = K) (hc : Commute H K) (hL : 0 < L)
    (hi : Signal (X.I k) T D L β H K J)
    (he : ‖spinDeriv H B - (Z-J)‖ ≤ D/T * Real.sqrt L)
    (hb : (symPair K β B B).re / L ≤ (D*T^(2/3+ε))^2)
    (hz : (symPair K β Z Z).re / L ≤ (D*T^(-1/3+ε))^2) (ht : 0 < T) :
    ∃ (R : Probe F T D) (W : Transported R), ‖W.b‖ ≤ D*T^(2/3+ε) ∧ ‖W.z‖ ≤ D*T^(-1/3+ε) :=
  ⟨_,hi.change F hH hK hc hL _ _ he,
    le_of_sq_le_sq ((wave_norm_sq hK β hL _).trans_le hb) (by positivity),
    le_of_sq_le_sq ((wave_norm_sq hK β hL _).trans_le hz) (by positivity)⟩

end FiniteRow
end Kpz.ThermalTransport
