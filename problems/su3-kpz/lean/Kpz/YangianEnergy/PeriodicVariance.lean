import Kpz.YangianEnergy.OpenVariance
import Kpz.ThermalTransport.Weighted

/-!
# Uniform periodic variance

The variance in a periodic state is at most the mean square around
any chosen scalar. Center at the open mean and compare Gibbs weights
at the cut. This reduces the periodic variance to the summable
open-chain estimate, even if the observable includes the cut bond.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.Setting Kpz.ThermalTransport

variable {d n : ℕ} [NeZero d] {h W : Two d} {K β : ℝ}

lemma variance_minimum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Mat ι} (hh : Hᴴ = H) (β : ℝ) (X : Mat ι) (z : ℂ) :
    (covariance H X X β).re ≤ (gibbs H β ((X - z • 1)ᴴ * (X - z • 1))).re := by
  rw [← Weighted.covariance_center H β X hh z, gibbs_norm_sq _ _ _ hh]
  exact Weighted.covariance_le H β _ hh

lemma variance_comparison (hL : 4 ≤ n+1) (hh : hᴴ = h) (hk : ‖h‖ ≤ K)
    (X : Obs d (n+1)) (hx : Xᴴ = X) :
    |(connected (hamiltonian hL h) β X X).re| ≤ Seam.factor K (β/2)^4 *
      ‖connected (bondEnergy (openBond hh) (univ : Finset (Fin n))) β X X‖ := by
  let H := hamiltonian hL h
  let O := bondEnergy (openBond hh) (univ : Finset (Fin n))
  have he := hamiltonian_star hL hh
  have ho : Oᴴ = O := bondEnergy_herm _ _
  have h₁ := variance_minimum he β X (gibbs O β X)
  have h₂ := ring_square hL hh (β := β) hk (ThermalState.centered O β X)
  have h₃ := covariance_nonneg H X β he
  have hv := centered_pair O X X β ho
  simp only [covariance, hx] at h₁ h₃ hv
  rw [abs_of_nonneg h₃]
  refine (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← hv]
  exact Complex.re_le_norm _

lemma factor_one (K t : ℝ) (hk : 0 ≤ K) : 1 ≤ Seam.factor K t := by
  have he : 1 ≤ Real.exp (2 * (4 * |t| * K) * Real.exp (4 * |t| * K)) :=
    Real.one_le_exp (by positivity)
  unfold Seam.factor
  linarith

lemma factor_mono (hh : hᴴ = h) (hk : ‖h‖ ≤ K) (t : ℝ) :
    correctionBound (openBond hh) t ≤ Seam.factor K t := by
  have h₁ : ‖(openBond hh).h‖ ≤ K := (toCfg_norm h).trans hk
  have hK := (norm_nonneg _).trans hk
  unfold correctionBound localityFactor Seam.factor
  gcongr

theorem ring_variance (K β : ℝ) (hK : 0 ≤ K) (hw : Wᴴ = W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L] (hL : 4 ≤ L) {h : Two d},
      hᴴ = h → ‖h‖ ≤ K →
      |(connected (hamiltonian hL h) β (hamiltonian hL W) (hamiltonian hL W)).re| ≤ C * L := by
  obtain ⟨B⟩ := buffer_exists (factor_one K (β/2) hK)
  refine ⟨Seam.factor K (β/2)^4 * linearCost B ‖W‖,
    mul_nonneg (by positivity) (linearCost_nonneg B _ (norm_nonneg _)), ?_⟩
  intro L _ hL h hh hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [mul_assoc]
  exact (variance_comparison hL hh hk _ (hamiltonian_star hL hw)).trans
    (mul_le_mul_of_nonneg_left (open_variance hL (openBond hh) B (factor_mono hh hk _) hw)
      (by positivity))

end Kpz.Yangian.Periodic
