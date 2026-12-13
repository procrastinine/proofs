module

public import Squeezing.GraphEnergyGaussianRotorLocal

@[expose] public section

/-!
# Thermal accuracy of the corrected spin

The raw raising observable obeys the charge-dependent equation of motion
up to the centered graph torque and a half-spacing shift. The corrected
observable obeys the same equation with an error of the same order.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum TowerIdentity Ward GraphDynamics
variable {N : ℕ} {P : Mat N} {J Jz m m' β c a M : ℝ} {σ X Y : Op N}

def rawCost (M m a : ℝ) := (2*M + |a|/2) * m⁻¹

theorem raw_estimate (d : Density σ) (hn : 0 < N) (hm : 0 < m)
    (hx : prepared σ X ≤ 2*(M * rate P)) (hy : ‖Y‖ ≤ m⁻¹) (a : ℝ) :
    prepared σ (((((m*N:ℝ)⁻¹:ℝ):ℂ)) • X + ((a/(2*N):ℝ):ℂ) • Y) ≤
      rawCost M m a * rate P/N := by
  apply (prepared_add d.positive).trans
  rw [prepared_smul d.positive,prepared_smul d.positive,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity :
      0 < ((m*N:ℝ)⁻¹)),abs_div,abs_of_pos (by positivity : 0 < 2*(N:ℝ))]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left ((prepared_le_norm d.positive d.trace).trans hy)
      (by positivity))).trans
  have hh := mul_le_mul_of_nonneg_right (rate_one hn P) (abs_nonneg a)
  unfold rawCost
  field_simp
  linarith only [hh]

theorem raw_pair (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m') (h₀ : 0 < m) :
    let ρ := base (xxz 0 J Jz P) β
    let T := driftError (probe J Jz m P) (J-Jz)
    let E := rawCost (torqueCost J Jz β c) m (J-Jz) * rate P/N
    prepared ρ T ≤ E ∧ prepared ρ (star T) ≤ E := by
  have d := gibbs_density (ferro_symm J Jz P) β
  have ht := WeightedTorque.thermal h hg hc hz hj hβ hm hn
  obtain ⟨hx,hy⟩ := WeightedTorque.cartesian d.positive ht.1 ht.2
  have hs : prepared (base (xxz 0 J Jz P) β) (star (residue J Jz P)) ≤
      2*(torqueCost J Jz β c * rate P) := by
    rw [residue_star,←neg_one_smul ℂ,prepared_smul d.positive,norm_neg,norm_one,one_mul]
    exact hy
  dsimp only
  rw [spin_error,Radius.star_plus,Radius.star_const,Radius.star_const]
  simp only [Complex.star_def, Complex.conj_ofReal]
  exact ⟨raw_estimate d hn h₀ hx (Spin.norm_plane hn h₀) _,
    raw_estimate d hn h₀ hs (by rw [Magnet.star_norm]; exact Spin.norm_plane hn h₀) _⟩

def correctedCost (J Jz β c m : ℝ) :=
  (2+3*m⁻¹^2) * rawCost (torqueCost J Jz β c) m (J-Jz) +
    10*driftCost J Jz m (J-Jz)*m⁻¹^2

theorem corrected_estimate (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m') (h₀ : 0 < m) :
    prepared (base (xxz 0 J Jz P) β) (driftError (probe J Jz m P).corrected (J-Jz)) ≤
      correctedCost J Jz β c m * rate P / N := by
  have d := gibbs_density (ferro_symm J Jz P) β
  obtain ⟨hr,hs⟩ := raw_pair h hg hn hc hβ hz hj hm h₀
  obtain ⟨ha,hb⟩ := Spin.plane_local hn h₀
  have hx := local_drift (J:=J) (Jz:=Jz) h hn h₀ (J-Jz)
  apply (correction_bound (w:=probe J Jz m P) d ha hb hx hr hs).trans
  have ht := mul_le_mul_of_nonneg_right (rate_one hn P)
    hx.positive
  rw [correctedCost]
  field_simp
  linarith only [ht]

end Squeezing.GraphEnergy.Gaussian
