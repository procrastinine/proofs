module

public import Squeezing.HybridMatch
public import Squeezing.ThermalQuench

@[expose] public section


/-! A joint finite-volume certificate for the fixed collective XY plus
ferromagnetic exchange family. The same sign pattern and time witness the
energy match, contrast and noise bounds. The offset list is the exchange
spectrum in the coupled spin basis; identifying the two spin bases is the
standard angular-momentum decomposition. -/
noncomputable section
namespace Squeezing.HybridResult
open HybridMatch OAT ThermalQuench
variable {Edge : Type*} [Fintype Edge]

theorem ordered_thermal_quench (n : ℕ) (hn : 16≤n+2)
    (l r : Edge → Fin (n+2)) (J : Edge → ℝ) (hJ : ∀ i, 0≤J i)
    (κ D β : ℝ) (hκ : 0<κ) (hD : 0≤D) (hβ : 0<β)
    (hdegree : ∀ k<n+2, degree l r J k ≤ D) (hT : 8*Real.log 2 ≤ β*κ)
    (e : HybridOrder.Rows (n+2) → ℝ) (he : ∀ j, 0≤e j)
    (htop : ∀ j, (OATOrder.rows (n+2))[j]=n+2 → e j=0) :
    1/8 ≤ HybridOrder.planarOrder (n+2) e κ β ∧
    ∃ (b : Fin (n+2) → Bool) (p μ : ℝ), 1/2≤p ∧ p≤1 ∧
      (∑ i, sgn (b i))=p*particles n ∧
      |productEnergy l r J κ b - HybridOrder.gibbsEnergy (n+2) e κ β| ≤ D+κ ∧
      0≤μ ∧ particles n*μ ≤ Real.pi/2*Real.sqrt (Real.sqrt (particles n)) ∧
      1/8 ≤ signedTraceContrast n μ b ∧ witnessXiSq n μ p b ≤ 384/Real.sqrt (particles n) := by
  obtain ⟨ho,k,p,_,hp,hp1,hs,hm⟩ :=
    match_thermal_spectrum hn l r J hJ κ D β hκ hD hβ hdegree hT e he htop
  let b := spins (n+2) k
  have hsum : (∑ i, sgn (b i))=p*particles n := by simpa [b,sgn,particles] using! hs
  obtain ⟨μ,hμ,ht,hc,hξ⟩ := signed_scalable n (by omega) b p (by linarith) hp1 hsum
  have hp2 : (1/2:ℝ)^2 ≤ p^2 := sq_le_sq' (by linarith) hp
  have hp4 : 1/16 ≤ p^4 := by
    nlinarith only [mul_self_le_mul_self (sq_nonneg (1/2:ℝ)) hp2]
  have hN : 0 < particles n := by dsimp [particles]; positivity
  refine ⟨ho,b,p,μ,hp,hp1,hsum,hm,hμ,ht,by linarith, hξ.trans ?_⟩
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right hp4 (Real.sqrt_nonneg (particles n))]
end Squeezing.HybridResult
