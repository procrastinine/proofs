import Kpz.Hubbard.FreeCurrent

/-!
# Transfer across the cut in the Hubbard interval

At each fixed time the variance of charge lost by the left half
is the double integral of the central current correlation. Its limit
is unchanged by keeping the interaction on the last site.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard


open Kpz.Singlet (evo)
open Kpz.ThermalCurrent
open scoped InnerProductSpace

variable (U z β : ℝ)

def freeTransfer (p q : One 4) (t : ℝ) (n : ℕ) :=
  transferVariance (energy U 0 (edges n)) (chainQ q n) 1 t (freeExponent U β p (edges n))

theorem spin_transfer_difference {q : One 4} (hq : qᴴ = q) (hc : (hubbard U 0).Conserves q)
    (t : ℝ) :
    Tendsto (fun n => freeTransfer U β (chemical z) q t n -
      polarTransfer (hubbard U 0) β (chemical z) q t n) atTop (𝓝 0) := by
  let G := GibbsLimit.polar (hubbard U 0) β (chemical_conserved U 0 z) (chemical_real z)
  let v := Kpz.ThermalTransport.spinCurrent (hubbard U 0) q
  have hP (u : ℝ) : Tendsto (fun n => (freePair U z β q n u).re) atTop
      (𝓝 (⟪G.form.embed v,G.form.U u (G.form.embed v)⟫_ℂ).re) := by
    have hz := free_current_difference U z β hq hc u
    have hl := (Complex.continuous_re.tendsto _).comp (G.tendsto_field_pair v v u)
    simpa only [v,Function.comp_def,sub_add_cancel,zero_add] using hz.add hl
  have hC (n : ℕ) : Continuous (fun u => (freePair U z β q n u).re) := by
    have h : Continuous (freePair U z β q n) := continuous_iff_continuousAt.mpr
      fun u => (covariance_deriv _ _ _ _ _ u).continuousAt
    exact Complex.continuous_re.comp h
  have he := squareIntegral_tendsto hC hP
    (Eventually.of_forall (free_current_bound U z β hq hc)) t
  have ha := he.sub (G.integrated_field_limit v t)
  rw [sub_self] at ha
  apply ha.congr'
  filter_upwards with n
  have hJ := (free_cut U hc n).trans (bond_cut U hc n).symm
  rw [freeTransfer,polarTransfer,
    transferVariance_integral_of_commute _ _ _ (energy_star U _) (free_star U z β _) (free_commutes U z β _),
    transferVariance_integral_of_commute _ _ _ (chain_Hermitian _ _) (G.field_herm _) (G.field_commute _),
    hJ,open_current hc]
  simp only [v,freePair,fieldPair,inBox_current hc]

theorem exchange_polar_transfer (t : ℝ) (n : ℕ) :
    polarTransfer (hubbard U 0) β (magnetic z) number t n =
      polarTransfer (hubbard (-U) 0) β (chemical z) (spin 2) t n := by
  let D := chainQ (spin 2) n - evo (chainH (hubbard (-U) 0) n) t (chainQ (spin 2) n)
  have h : chainQ number n - evo (chainH (hubbard U 0) n) t (chainQ number n) =
      exchangeAll _ * D * (exchangeAll _)ᴴ := by
    unfold D chainQ chainH
    rw [← exchange_left,(exchange_zero U).energy,evo_turned (exchange_unitary _) t]
    rw [Matrix.mul_sub,Matrix.sub_mul]
  simp only [polarTransfer,transferVariance,h]
  rw [(exchange_zero U).field_energy (fun _ i => exchange_chemical z i),
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ Dᴴ,mul_turned (exchange_unitary _),gibbs_turned (exchange_unitary _)]

theorem number_transfer_difference (t : ℝ) :
    Tendsto (fun n => freeTransfer U β (magnetic z) number t n -
      polarTransfer (hubbard U 0) β (magnetic z) number t n) atTop (𝓝 0) := by
  have h := hubbard_isotropic (-U) 0
  apply (spin_transfer_difference (-U) z β (h.herm 2) (h.conserves 2) t).congr'
  filter_upwards with n
  have he := exchange_transfer (-U) z β (ThermalState.cut n) t
  rw [neg_neg] at he
  rw [exchange_polar_transfer,freeTransfer,freeTransfer,chainQ,chainQ,he]


end Kpz.Hubbard
