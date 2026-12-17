import Kpz.ThermalCurrent.VertexQuadraticDelayed
import Kpz.ThermalRegister.CurrentResolvent

/-!
# A uniform bound for the current from incomplete marks

The stationary Fourier series splits into a complete-mark functional
applied to the suffix resolvent and an absolutely summable remainder.
After subtracting the constant register inside each incomplete mark,
the cost depends on the second length moment, the current and the
physical charge, independently of the auxiliary dimension.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}


open Filter Topology Kpz.Rows.Finite
variable [Nonempty α] {D : ∀ n : ℕ, Joint α d n} {C : ℝ} {δ : ℕ → ℝ}

variable {G : GibbsLimit η β} {Q : Mat α} {q : One d} {b : G.form.H}

theorem current_estimate (hp : 0 < G.susceptibility q) (hc : CurrentSymmetry η q R)
    (hq : qᴴ = q) (S : Scale (Z η β)) (hr : ‖ρ‖ ≤ 2)
    (he : ∀ {j n : ℕ}, j ≤ n →
      ‖prefixRegister R Q n j - auxHom α _ Q‖ ≤ j * (2 * ‖q‖))
    (hs : Summable (suffix η β R Q))
    (hj : ∀ j : ℤ, (G.susceptibility q:ℂ) * ⟪G.normalizedCurrent q,G.form.T j b⟫_ℂ =
      pairSeries η β (law η β S) R Q ρ (.current (η.jcur2 q)) j) :
    Summable (fun m => ⟪G.normalizedCurrent q,G.form.T m b⟫_ℂ) ∧
    ∀ k, ‖Response.marked η β (law η β S) R ρ (η.jcur2 q) k
        (outputSeries η β R Q (ph k 1)) -
        (G.susceptibility q:ℂ) * G.equilibrium.phi (G.normalizedCurrent q) b k 0‖ ≤
      currentCost η q (law η β S) := by
  let L := law η β S
  let O := Insertion.current (η.jcur2 q)
  let M := complete η β R Q ρ O L
  let y := (G.susceptibility q:ℂ) • G.normalizedCurrent q
  have h (j : ℤ) : ⟪y,G.equilibrium.T j b⟫_ℂ =
      L.early (partialPair η β R Q ρ O) j + M.signal (suffix η β R Q) j := by
    unfold y
    rw [inner_smul_left,Complex.conj_ofReal]
    exact (hj j).trans (decompose η β R Q ρ O L hs j)
  obtain ⟨ha,hb⟩ := L.early_bound (by positivity) (short_cost (β:=β) hc hq hr he)
  have ht := M.pairing (E:=G.equilibrium) (x:=y) (b:=b) hs.norm ha h
  constructor
  · refine ((ht 0).1.mul_left (G.susceptibility q:ℂ)⁻¹).congr fun j => ?_
    unfold y
    rw [inner_smul_left,Complex.conj_ofReal,inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr hp.ne')]
    rfl
  intro k
  have hy : G.equilibrium.phi y b k 0 =
      (G.susceptibility q:ℂ) * G.equilibrium.phi (G.normalizedCurrent q) b k 0 := by
    unfold ThermalTransport.Equilibrium.phi y
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [inner_smul_left,Complex.conj_ofReal,mul_left_comm]
  rw [← hy,← current_fourier (Q:=Q) hq]
  exact (ht k).2.trans hb

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
