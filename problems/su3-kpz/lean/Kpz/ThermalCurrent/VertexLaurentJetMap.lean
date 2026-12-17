import Kpz.ThermalCurrent.VertexLaurentPartial
import Kpz.ThermalCells.EndpointBound
import Kpz.ThermalCells.QuadraticBraid

/-!
# Transporting a cell endpoint by a register homomorphism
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

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


namespace Dressing

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport

variable {R : Gate α d} {S : Gate β d} {K : ℝ → PairM α (Fin d)}
    {J : ℝ → PairM β (Fin d)} {c : Flows} [NeZero m]


def lift (f : Emb α β) (K : ℝ → PairM α (Fin d)) (z : ℝ) :=
  extendStar (Fin d) f (K z)

lemma smooth_lift (f : Emb α β) (hk : Smooth K) : Smooth (lift f K) :=
  smooth_linear ((extendStar (Fin d) f).toAlgHom.toLinearMap.restrictScalars ℝ) hk

lemma source_lift (f : Emb α β) (hk : Smooth K) (z : ℝ) :
    source (lift f K) z = extendStar (Fin d) f (source K z) :=
  source_map (extendStar _ f).toAlgHom (star_adj _) hk z

lemma source_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ℝ → Mat ι}
    (hx : Smooth X) (hy : Smooth Y) (hu : ∀ z, (X z)ᴴ * X z = 1) (z : ℝ) :
    source (X*Y) z = source Y z + Ad (Y z)ᴴ (source X z) := by
  have he := ((smooth_diff hx z).mul (smooth_diff hy z)).deriv
  change deriv (X*Y) z = _ at he
  rw [Displacement.source,he,Pi.mul_apply,conjTranspose_mul,Matrix.mul_add,
    Matrix.mul_assoc _ (X z)ᴴ (X z * _), ← Matrix.mul_assoc (X z)ᴴ (X z),hu,one_mul,
    neg_add_rev]
  simp only [Displacement.source,Ad,conjTranspose_conjTranspose,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]

lemma Ad_map (f : Emb α β) (X Y : Mat α) : f (Ad X Y) = Ad (f X) (f Y) :=
  turn_map _ _ _

def spectator (f : Emb α β) (d m : ℕ) :=
  extendStar (Cfg d m) (extendStar (Fin d) f)

lemma spectator_left (f : Emb α β) (X : PairM α (Cfg d m)) :
    spectator f d m (eA2 (Fin d) X) = eA2 (Fin d) (extendStar _ f X) := by
  rw [eA2_left,eA2_left]
  exact left_extend _ _

lemma spectator_right (f : Emb α β) (X : PairM (Fin d) (Cfg d m)) :
    spectator f d m (eB2 α X) = eB2 β X := by
  rw [eB2_right,eB2_right]
  exact right_extend _ _

lemma spectator_moved (Q : RationalSquare V) (f : Emb α β) (hk : Smooth K) (z : ℝ) :
    spectator f d m (Probe.moved Q (0:Fin m) m (source K) z) =
      Probe.moved Q (0:Fin m) m (source (lift f K)) z := by
  rw [Probe.moved,Ad_map,spectator_right,Probe.moved,source_lift f hk]
  exact congrArg _ (extendStar_aux _ _ _)

lemma moved_jet (Q : RationalSquare V) (hk : Smooth K) (hn : n ≤ m-1) :
    iteratedDeriv n (Probe.moved Q (0:Fin m) m (source K)) 0 =
      eA2 (Fin d) (cellEnd Q K m n) :=
  (Probe.same_endpoint Q (smooth_source hk) n hn).trans
    (jet_map (eA2 (Fin d)) (Probe.smooth_endpoint Q (smooth_source hk)) _)

lemma cellEnd_map (Q : RationalSquare V) (f : Emb α β) (hk : Smooth K) (hn : n ≤ m-1) :
    cellEnd Q (lift f K) m n = extendStar _ f (cellEnd Q K m n) := by
  apply Probe.first_injective (β:=Fin d)
  rw [←spectator_left,←moved_jet Q hk hn,←moved_jet Q (smooth_lift f hk) hn,
    ←funext (spectator_moved (m:=m) Q f hk)]
  exact iterated_linear ((spectator f d m).toAlgHom.toLinearMap.restrictScalars ℝ)
    (Probe.smooth_moved Q (smooth_source hk) (0:Fin m) m) n 0

lemma correction_map (Q : RationalSquare V) (f : Emb α β) (hk : Smooth K)
    (hc : width c ≤ m) :
    endCorrection Q (lift f K) m c = extendStar _ f (endCorrection Q K m c) := by
  simp only [endCorrection,map_sum,←Complex.coe_smul,map_smul]
  refine sum_congr rfl fun n hn => ?_
  have := width_le.mp hc n hn
  rw [cellEnd_map Q f hk (by omega)]

end Dressing
end Laurent
end Kpz.ThermalCurrent
