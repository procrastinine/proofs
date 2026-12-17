import Kpz.ThermalCurrent.VertexQuadraticJetProduct
import Kpz.ThermalCells.EndpointRotation

/-!
# Moving a controlled source across a finite probe

The probe acts on the physical spins and therefore commutes with all
auxiliary generators. When its walk is used to transport a source, the
commutator bounds are retained. Projecting back to the first register
recovers the Taylor coefficients of the actual endpoint.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic




open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}



open Kpz.ThermalRegister.Response Kpz.ThermalHierarchy Kpz.ThermalTransport
open Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a b : ℝ} {m n : ℕ}


variable [NeZero d] [NeZero m] [Nonempty α]
  {Q : RationalSquare V} {R : Gate α d} {K : ℝ → PairM α (Fin d)}

omit [NeZero d] [NeZero m] [Nonempty α] in
lemma lifted_herm {γ : Type} [Fintype γ] [DecidableEq γ]
    (hl : ∀ i, (L i)ᴴ = L i) (j : I) :
    (lift L γ j)ᴴ = lift L γ j := by
  rw [lift,conjTranspose_auxHom,hl]

omit [NeZero d] [Nonempty α] in
lemma walk_jets (Q : RationalSquare V) (he : 0 ≤ ε) :
    Jets (lift (lift L (Fin d)) (Cfg d m)) ε m
      (fun z => eB2 α (walk Q (0:Fin m) m z)) (walkBound Q m) := by
  intro i hi
  rw [jet_map (eB2 α) (walk_smooth Q _ _)]
  have hn := (norm_eB2 α _).trans (walkBound_spec (Q:=Q) (m:=m) i hi)
  have hp := (norm_nonneg _).trans hn
  have hc (X : Joint (Fin d) d m) (j : I) :
      adM (lift (lift L (Fin d)) (Cfg d m) j) (eB2 α X) = 0 := by
    rw [lift,lift,ad_apply,(commute_eB2 X (L j)).eq,sub_self]
  refine Smooth.of_bounds hn (fun j => ?_) (fun j k => ?_)
  · rw [hc,norm_zero]
    exact mul_nonneg he hp
  · rw [hc,map_zero,norm_zero]
    exact mul_nonneg (sq_nonneg _) hp

omit [NeZero d] [Nonempty α] in
theorem moved_jets {X : ℝ → PairM α (Fin d)} (Q : RationalSquare V)
    (hl : ∀ i, (L i)ᴴ = L i) (he : 0 ≤ ε) (hx : Periodic.Smooth X)
    (hj : Jets (lift L (Fin d)) ε m X a) :
    Jets (lift (lift L (Fin d)) (Cfg d m)) ε m
      (Probe.moved Q (0 : Fin m) m X) (16*factor Q m*a) := by
  have h₁ := walk_jets (L:=L) (m:=m) Q he
  have h₂ : Jets (lift (lift L (Fin d)) (Cfg d m)) ε m
      (fun z => auxHom _ _ (X z)) a := by
    intro i hi
    rw [jet_map (auxHom _ (Cfg d m)) hx]
    exact smooth_map _ norm_register (hj i hi)
  have hr := h₁.ad h₂
    (Periodic.smooth_linear ((eB2 α).toLinearMap.restrictScalars ℝ) (walk_smooth Q _ _))
    (Periodic.smooth_linear ((auxHom _ _).toLinearMap.restrictScalars ℝ) hx)
    he (lifted_herm (lifted_herm hl))
  rw [show 16*factor Q m*a = 2^m * (4 * (2^m * (4*walkBound Q m*a)) *
    walkBound Q m) by unfold Displacement.factor; ring]
  exact hr

theorem end_jets (Q : RationalSquare V) (hl : ∀ i, (L i)ᴴ = L i)
    (he : 0 ≤ ε) (hk : Periodic.Smooth K)
    (hj : Jets (lift L (Fin d)) ε m (Displacement.source K) a) (hn : n ≤ m-1) :
    Smooth (lift L (Cfg d m)) ε (cellEnd Q K m n) (16*factor Q m*a) := by
  have hs := smooth_source hk
  have hm := moved_jets Q hl he hs hj n (le_trans hn (Nat.sub_le _ _))
  have hjet : BoundaryRow.jet (Probe.moved Q (0:Fin m) m (Displacement.source K)) n =
      eA2 (Fin d) (cellEnd Q K m n) :=
    (Probe.same_endpoint Q hs n hn).trans (jet_map _ (Probe.smooth_endpoint Q hs) n)
  rw [hjet] at hm
  refine smooth_pull (eA2 (Fin d)) norm_first ?_
  have hd : (fun i => eA2 (Fin d) (lift L (Cfg d m) i)) =
      lift (lift L (Fin d)) (Cfg d m) := by
    funext i
    rw [lift,eA2_aux]
    rfl
  rwa [hd]

theorem correction_smooth {c : Flows} (Q : RationalSquare V) (hc : Periodic.width c ≤ m)
    (hl : ∀ i, (L i)ᴴ = L i) (he : 0 ≤ ε) (hk : Periodic.Smooth K)
    (hj : Jets (lift L (Fin d)) ε m (Displacement.source K) a) :
    Smooth (lift L (Cfg d m)) ε (endCorrection Q K m c) (16*chargeCost Q m c*a) := by
  have h (i : ℕ) (hi : i ∈ c.support) :
      Smooth (lift L (Cfg d m)) ε (c i • (Complex.I • cellEnd Q K m i))
        (|c i| * (16*factor Q m*a)) := by
    have hn := Periodic.width_le.mp hc i hi
    have he' := (end_jets Q hl he hk hj (n:=i) (by omega)).smul Complex.I
    rw [Complex.norm_I,one_mul] at he'
    exact real_scale he' _
  refine (smooth_sum h).mono he ?_
  rw [← Finset.sum_mul,chargeCost]
  exact le_of_eq (by ring)

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
