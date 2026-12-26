import Kpz.ThermalCurrent.VertexLaurentJetProduct
import Kpz.ThermalCurrent.VertexLaurentProbeList

/-!
# The ordered edge correction in cell coordinates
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


omit [NeZero d] [NeZero m] in
lemma encode_extend (f : Emb α β) (X : PairM α (Cfg d m)) :
    extendStar _ f (encodeRegister α d m X) = encodeRegister β d m (extendStar _ f X) := by
  rw [kron_decomp X]
  simp only [encodeRegister,map_sum,map_smul,map_mul,Cells.extend_aux,Cells.extend_site,
    extendStar_aux,extendStar_site]

lemma herm_map (f : Emb α β) (X : Mat α) : f (Train.herm X) = Train.herm (f X) := by
  rw [Train.herm,Train.herm,map_smul,map_add,star_adj]

def start (Q : RationalSquare V) (K : ℝ → PairM α (Fin d)) (m : ℕ) [NeZero m] (c : Flows) :=
  Train.herm (encodeRegister α d m (endCorrection Q K m c))

lemma start_unit (Q : RationalSquare V) (hw : width c ≤ m) :
    start (α:=α) Q (fun _ => 1) m c = 0 := by
  have hk : Smooth (fun _ : ℝ => (1 : PairM α (Fin d))) := contDiff_const
  have hx (n : ℕ) (hn : n ≤ m - 1) : cellEnd (α:=α) Q (fun _ => 1) m n = 0 := by
    apply Probe.first_injective (β:=Fin d)
    rw [←moved_jet Q hk hn,map_zero]
    have hz : Probe.moved Q (0:Fin m) m (source (fun _ => (1 : PairM α (Fin d)))) =
        fun _ => 0 := by
      funext z
      have hd : deriv (fun _ : ℝ => (1 : PairM α (Fin d))) z = 0 := deriv_const z _
      rw [Probe.moved,Displacement.source,hd,Matrix.mul_zero,neg_zero,
        map_zero,Ad,Matrix.mul_zero,Matrix.zero_mul]
    rw [hz,iteratedDeriv_fun_const_zero]
  have he : endCorrection (α:=α) Q (fun _ => 1) m c = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have := width_le.mp hw n hn
    rw [hx n (by omega),smul_zero,smul_zero]
  rw [start,he,map_zero,Train.herm,conjTranspose_zero,add_zero,smul_zero]

lemma start_map (Q : RationalSquare V) (f : Emb α β) (hk : Smooth K)
    (hw : width c ≤ m) :
    start Q (lift f K) m c = extendStar _ f (start Q K m c) := by
  rw [start,start,herm_map,correction_map Q _ hk hw,encode_extend]

lemma start_product {f : Emb α γ} {g : Emb β γ}
    (hk : Smooth K) (hu : ∀ z, (K z)ᴴ * K z = 1)
    (hj : Intertwines Q S J) (hc : ∀ X Y, Commute (f X) (g Y))
    (hw : width c ≤ m) :
    start Q (lift f K * lift g J) m c = extendStar _ g (start Q J m c) +
      turnBy (extendStar _ g (cellGate S m).R)ᴴ (extendStar _ f (start Q K m c)) := by
  have he (A B U : Mat (γ × Fin (d^m))) :
      Train.herm (A + (U * B * Uᴴ)) = Train.herm A + turnBy U (Train.herm B) := by
    simp only [Train.herm,turnBy,conjTranspose_add,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_assoc,smul_add]
    abel
  simp only [start,correction_product hk hu hj hc hw,Ad,map_add,map_mul,encodeRegister_star,
    herm_map,show (cellGate S m).R = encodeRegister β d m S.Ug from rfl,encode_extend]
  apply he

end Dressing
end Laurent
end Kpz.ThermalCurrent
