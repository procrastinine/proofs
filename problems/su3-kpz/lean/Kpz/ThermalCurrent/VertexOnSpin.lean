import Kpz.ThermalCurrent.SparseLift
import Kpz.ThermalCurrent.VertexStable
import Kpz.ThermalRegister.MarkCurrent

/-!
# An approximate spin rotation with open registers

When a current is close to the image of a spin under the adjoint
multiplet map, contraction against a two-site dual basis controls
the entire multiplet in the presence of spectator registers.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

open Sparse Kpz.ThermalState.Block Kpz.ThermalRegister
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {R : Gate α d} {P : Obs d n}
    {η : Bond d} {x : ℕ} {δ ξ : ℝ} {T : Fin N → Obs d 2}

omit [NeZero d] in
theorem amplify_multiplet (V : Rep G (Fin d)) (Q : Fin N → Obs d n) (Y : Local α d) :
    Multiplet Q (amplify V Q Y) := by
  rw [amplify_apply]
  exact Multiplet.smul ⟨fun a => contract (V.T a) Y,rfl⟩ _

theorem current_stable (ht : CurrentDual η V T) (hx : x+2 ≤ n)
    (hδ : 0 ≤ δ) (Y : Fin N → Local α d)
    (h : ∀ b, ‖path (R.Rg (r:=n)) univ (Real.pi/2) (siteHom α _ (currents η V n x b)) -
      amplify V (currents η V n x) (Y b)‖ ≤ δ) :
    Stable R (currents η V n x) (δ * ∑ b, ‖T b‖) := by
  intro γ _ _ X hh
  have hh' (b : Fin N) : ∃ M : Joint α d n, Multiplet (currents η V n x) M ∧
      ‖R.Ugᴴ * siteHom α _ (currents η V n x b) * R.Ug - M‖ ≤ δ := by
    refine ⟨_,amplify_multiplet V _ (Y b),?_⟩
    simpa only [path,product,Fin.sort_univ,at_half,Gate.Ug,lI] using h b
  obtain ⟨M,hM,he⟩ := Multiplet.scatter (ht.pad hx) hh hh'
  refine ⟨M,hM,he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_comm δ]
  exact mul_le_mul_of_nonneg_right (Kpz.Experiment.norm_padL_le hx 0 (T b)) hδ

theorem stack_current [Nonempty α] {h : Two d}
    (he : η.h = toCfg h) (hi : Invariant V h)
    (hw : SpinInvariant V P) (hx : x+2 ≤ n)
    (hz : ∀ v, currentOut η R P x (V.act v) = 0)
    (ha : Averaged R P ξ) (hs : Stable R (currents η V n x) δ)
    (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ) (v : Fin N → ℝ) (k : ℕ)
    (hsize : 2 * (k:ℝ) * δ ≤ 1) :
    ‖contract P (stackValue R k (padL d 0 n x 2 (η.jcur2 (V.act v))))‖ ≤
      (k:ℝ)^2 * ξ * δ * ‖η.jcur2 (V.act v)‖ := by
  have hq := current_span (η:=η) (n:=n) (x:=x) (Regs α 0) V v
  refine le_trans (iterate ?_ ?_ ha hs hδ hξ hq k hsize)
    (mul_le_mul_of_nonneg_left (Kpz.Experiment.norm_padL_le hx _ _) (by positivity))
  · intro a
    simpa only [currents,V.act_single] using
      SpinInvariant.current he hi hw (Pi.single a 1) hx
  · intro a
    simpa only [currentOut_apply,currents,V.act_single] using hz (Pi.single a 1)

end Turn
end Kpz.ThermalCurrent
