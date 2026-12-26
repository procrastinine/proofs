import Kpz.ThermalCorrected.BulkField
import Kpz.ThermalRegister.ChargeSpectra

/-!
# Equality of the correlations for two realizations of a field

For a spin with zero mean, the estimate on finite open chains
identifies the infinite-volume correlations. Symmetry under simultaneous
reversal of time and separation extends the comparison to negative
times. The current spectrum is then fixed even at zero momentum.
-/

noncomputable section
open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalTransport.FiniteRow

variable {d n r : ℕ} [NeZero d] {η : Bond d} {p q : One d} {β t : ℝ}

theorem correlation_reverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : Equilibrium H} (A : Charge E) (t : ℝ) (x : ℤ) :
    A.correlation.C t x = A.correlation.C (-t) (-x) := by
  change (⟪A.q,E.T x (E.U t A.q)⟫_ℂ).re = (⟪A.q,E.T (-x) (E.U (-t) A.q)⟫_ℂ).re
  rw [← Complex.conj_re (⟪A.q,E.T x (E.U t A.q)⟫_ℂ),inner_conj_symm,E.inner_T,E.inner_U,E.commute]

theorem field_correlation (hp : pᴴ = p) (hc : η.Conserves p) (hq : Commute p q)
    (hb : β ≠ 0) (hs : η.Conserves q) (hh : qᴴ = q) (ht : trace q = 0) (hn : q ≠ 0)
    (hz : ∀ n, gibbs (fieldEnergy η β p (edges n)) 1 (loc (middle n).castSucc q) = 0)
    (h₀ : ZeroSpin (affineBond η (fieldBond hp) (-β⁻¹)) β q) :
    (polarCharge η β hc hp q hs ht hn).correlation =
      (thermalCharge (affineBond η (fieldBond hp) (-β⁻¹)) β q
        (affineBond_conserves hs (fieldBond_conserves hp hq) _) ht hn).correlation := by
  let θ := affineBond η (fieldBond hp) (-β⁻¹)
  let A := polarCharge η β hc hp q hs ht hn
  let B := thermalCharge θ β q (affineBond_conserves hs (fieldBond_conserves hp hq) _) ht hn
  have hp' : (((-β⁻¹:ℝ):ℂ) • p)ᴴ = ((-β⁻¹:ℝ):ℂ) • p := by
    rw [conjTranspose_smul,hp,Complex.star_def,Complex.conj_ofReal]
  have he (t : ℝ) (h : 0 ≤ t) (x : ℤ) : A.correlation.C t x = B.correlation.C t x := by
    have ha := (GibbsLimit.polar η β hc hp).polarSpin_limit q hs
      ((GibbsLimit.polar η β hc hp).susceptibility_positive q ht hn) hh hz t x
    have hb' := (GibbsLimit.canonical θ β).finiteSpin_limit q
      (affineBond_conserves hs (fieldBond_conserves hp hq) _)
      ((GibbsLimit.canonical θ β).susceptibility_positive q ht hn) hh (fun n => h₀ _ _) t x
    have h₁ := (ha.congr' (polar_completed hc hp hq hb t x)).sub hb'
    exact sub_eq_zero.mp (tendsto_nhds_unique h₁ (lastField_limit θ hp' q β h x))
  suffices he' : A.correlation.C = B.correlation.C by
    change A.correlation = B.correlation
    generalize A.correlation = X at *
    generalize B.correlation = Y at *
    cases X; cases Y; congr
  funext t x
  rcases le_total 0 t with h|h
  · exact he t h x
  · rw [correlation_reverse,correlation_reverse B]
    exact he _ (neg_nonneg.mpr h) _

end Kpz.ThermalTransport.FiniteRow
