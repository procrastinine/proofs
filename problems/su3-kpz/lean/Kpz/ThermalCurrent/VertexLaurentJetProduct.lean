import Kpz.ThermalCurrent.VertexLaurentJetSlide

/-!
# The product rule for the incoming boundary of a cell
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}



namespace Dressing

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport

variable {R : Gate α d} {S : Gate β d} {K : ℝ → PairM α (Fin d)}
    {J : ℝ → PairM β (Fin d)} {c : Flows} [NeZero m]


lemma pass_jet {ι : Type} [Fintype ι] [DecidableEq ι] {F X Y P Z : ℝ → Mat ι}
    {U : Mat ι} (hX : Smooth X) (hY : Smooth Y) (hP : Smooth P) (hZ : Smooth Z)
    (hu : ∀ z, (P z)ᴴ * P z = 1) (hc : ∀ z, Commute (P z) (Y z))
    (h : Same n X Y) (he : ∀ z, F z = Z z + Ad U (Ad (P z)ᴴ (X z))) :
    iteratedDeriv n F 0 = iteratedDeriv n Z 0 + Ad U (iteratedDeriv n Y 0) := by
  have hp := smooth_star hP
  have hs := (same_Ad hp hX hY h).trans (Same.of_eq (fun z =>
    Ad_fixed (IsUnitary.adj (hu z)).right ((IsUnitary.commute_adjoint (hu z)) (hc z))))
  have hr : Smooth (fun _ : ℝ => U) := contDiff_const
  have hj := same_Ad hr (smooth_Ad hp hX) hY hs
  have hk := (Same.refl Z).add hj hZ hZ (smooth_Ad hr (smooth_Ad hp hX)) (smooth_Ad hr hY)
  have ht := ((Same.of_eq he).trans hk) n le_rfl
  rw [ht,iteratedDeriv_fun_add (smooth_at hZ n _) (smooth_at (smooth_Ad hr hY) n _),
    Ad_derivative U hY]

variable {f : Emb α γ} {g : Emb β γ}

lemma cellEnd_product (hk : Smooth K) (hu : ∀ z, (K z)ᴴ * K z = 1)
    (hj : Intertwines Q S J) (hc : ∀ X Y, Commute (f X) (g Y)) (hn : n ≤ m-1) :
    cellEnd Q (lift f K * lift g J) m n = extendStar _ g (cellEnd Q J m n) +
      Ad (extendStar _ g S.Ug)ᴴ (extendStar _ f (cellEnd Q K m n)) := by
  let p := (0 : Fin m)
  let E := (spectator f d m).toAlgHom.toLinearMap.restrictScalars ℝ
  let F := ((eA2 (Fin d) (α:=α) (r:=m) (d:=d)).toLinearMap.restrictScalars ℝ)
  let X := fun z => spectator f d m (Probe.moved Q p m (source K) z)
  let Y := fun z => spectator f d m (eA2 (Fin d) (Probe.endpoint Q m (source K) z))
  let P := fun z => auxHom _ (Cfg d m) (lift g J z)
  have hx := Probe.smooth_moved Q (smooth_source hk) p m
  have hy := smooth_linear F (Probe.smooth_endpoint (m:=m) Q (smooth_source hk))
  have hx' : Smooth X := smooth_linear E hx
  have hy' : Smooth Y := smooth_linear E hy
  have hxy : Same n X Y := ((Probe.same_endpoint Q (smooth_source hk)).mono hn).linear hx hy E
  have hp : Smooth P :=
    smooth_linear ((auxHom _ _).toLinearMap.restrictScalars ℝ) (smooth_lift g hj.smooth)
  have hp' : ∀ z, (P z)ᴴ * P z = 1 := fun z =>
    IsUnitary.map (IsUnitary.map (hj.unitary z) (extendStar _ g)) (auxStar _ _)
  have hd (z : ℝ) : Commute (P z) (Y z) := by
    unfold Y
    rw [spectator_left]
    exact (disjoint g f (fun A B => (hc B A).symm) _ _).symm
  have hz := Probe.smooth_moved Q (smooth_source (smooth_lift g hj.smooth)) p m
  have he := pass_jet hx' hy' hp hz hp' hd hxy (release_moved hk hu hj hc)
  have hk' : Smooth (lift f K * lift g J) :=
    smooth_product (smooth_lift f hk) (smooth_lift g hj.smooth)
  have hv : iteratedDeriv n Y 0 = eA2 (Fin d) (extendStar _ f (cellEnd Q K m n)) := by
    rw [←hxy n le_rfl,←spectator_left,←moved_jet Q hk hn]
    exact iterated_linear E hx n 0
  dsimp only [p] at he
  rw [hv,moved_jet Q hk' hn,moved_jet Q (smooth_lift g hj.smooth) hn,
    cellEnd_map Q g hj.smooth hn] at he
  apply Probe.first_injective (β:=Fin d)
  simp only [map_add,Ad,map_mul,eA2_conjTranspose]
  exact he


lemma correction_product (hk : Smooth K) (hu : ∀ z, (K z)ᴴ * K z = 1)
    (hj : Intertwines Q S J) (hc : ∀ X Y, Commute (f X) (g Y))
    (hw : width c ≤ m) :
    endCorrection Q (lift f K * lift g J) m c = extendStar _ g (endCorrection Q J m c) +
      Ad (extendStar _ g S.Ug)ᴴ (extendStar _ f (endCorrection Q K m c)) := by
  simp only [endCorrection,←Complex.coe_smul,map_sum,map_smul,Ad,Finset.sum_mul,
    Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,←Finset.sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' := width_le.mp hw n hn
  rw [cellEnd_product hk hu hj hc (by omega),smul_add,smul_add]
  rfl

end Dressing
end Laurent
end Kpz.ThermalCurrent
