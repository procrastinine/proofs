import Kpz.ThermalDefect.CutChargeMean

/-!
# The physical pair formula for real rows

The thermodynamic overlap of transported spins is computed by
a single product in the Gibbs state at the cut. Only the individual
rows need buffer estimates. The combined row only needs a train.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
    {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty γ] {R : Gate α d} {S : Gate γ d}

namespace Train

variable {T : Train η R} {W : Train η S} {A B : CutSeries α d} {x y : G.form.H}

lemma Approximates.raw_pairing (h : T.Approximates G A x 0) (g : T.Approximates G B y 0)
    (ha : LocalCut A)
    (hb : Tendsto (fun n => gibbs (T.centre n) β (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => gibbs (T.centre n) β ((A n)ᴴ * B n)) atTop (𝓝 ⟪x,y⟫_ℂ) := by
  have hm : IsBoundedUnder (· ≤ ·) atTop (Norm.norm ∘ fun n => gibbs (T.centre n) β (A n)ᴴ) := by
    obtain ⟨C,hC⟩ := ha.adjoint.bound
    refine ⟨C,?_⟩
    rw [eventually_map]
    filter_upwards [hC] with n hn
    exact (norm_gibbs_le _ _ _ (T.centre_herm n)).trans hn
  have ht := (h.pairing g).add (isBoundedUnder_le_mul_tendsto_zero hm hb)
  rw [add_zero] at ht
  simpa only [covariance,connected,sub_add_cancel] using ht

end Train

namespace GibbsLimit.PhysicalCut

open Laurent

variable {N : ℕ} {q r : One d} {C : G.PhysicalCut q} {D : G.PhysicalCut r}
    {P : Matrix α α ℂ} {Q : Matrix γ γ ℂ} {M : PairM α γ}

theorem pair (T : Train η (joinGate R S)) (h : Swaps M R.R S.R)
    (hu : Mᴴ * M = 1) (hP : Pᴴ = P)
    (hf : Fresh η β R) (hg : Fresh η β S)
    (hp : 0 < G.susceptibility q) (hq : 0 < G.susceptibility r)
    (hc : Realizes R P C) (hd : Realizes S Q D)
    {V : Fin N → One d} {L : Fin N → Matrix γ γ ℂ}
    (hs : ConservedRotations η S V L) (he : CommutatorDirection L Q) :
    Tendsto (fun n => gibbs (T.centre n) β (Train.register d
      (turnBy Mᴴ (auxHom α γ P) * siteHom α γ Q) n))
      atTop (𝓝 ⟪C.transported,D.transported⟫_ℂ) := by
  have hA := T.register_left h hu hf (limit_transported hp hc)
  have hB := T.register_right hg (limit_transported hq hd)
  have hZ := T.inner_register_mean hg hs he
  have hv := hA.raw_pairing hB (Train.register_local _) hZ
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  simp only [Train.register,conjTranspose_auxHom,← turnBy_star,hP,map_mul]

end GibbsLimit.PhysicalCut
end Kpz.ThermalTransport
