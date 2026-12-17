import Kpz.YangianCorrected.UnitaryTransfer
import Kpz.YangianCorrected.ConsistentWindows

/-!
# The two interaction terms of a finite row

The operators are defined once on windows of fixed length. Their
norms and the cost of replacing a full end derivative are uniform
over the physical Hilbert space.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {c : ℂ} {j : ℕ}

open Window Complex
variable {x : ℂ} {u b D : ℝ} {w d : ℕ} {H : Mat α} {o : ι}

def entrance (F : Family ι (Mat α)) (t : Finset ι) (p s w m : ℕ) (x : ℂ) (i : ι) :=
  herm (F.incoming t p s m (m+w) x i (-I))

def exitTerm (F : Family ι (Mat α)) (t : Finset ι) (p s w n : ℕ) (x : ℂ) (o : ι) :=
  herm (-F.outgoing t p s (n-w) n x o I)

structure Placed (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ)
    (H : Mat α) (i o : ι) : Prop extends F.EndEquation t m n H i o where
  selfadjoint : Hᴴ = H
  left : F.lo i = m
  left_width : F.hi i = m+1
  right : F.lo o + 1 = n
  right_width : F.hi o = n

variable [Nonempty α]

lemma Tested.placement_size (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hwL : w ≤ L) (hx : ‖x‖ < b)
    (m n : ℕ) (i o : ι) :
    ‖F.entrance t p s w m x i‖ + ‖F.exitTerm t p s w n x o‖ ≤ 4 * variationCost L K / s := by
  have h₁ := (h.end_cost hw hR hs (m:=m) (n:=m+w) (by omega) (by omega)
    i (c:=-I) (by simp) hx).1
  have h₂ := (h.end_cost hw hR hs (m:=n-w) (n:=n) (by omega) (by omega)
    o (c:=I) (by simp) hx).2
  unfold entrance exitTerm
  refine (add_le_add (herm_norm _) (herm_norm _)).trans ?_
  rw [norm_neg]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma Placed.locality (a : F.Placed t m n H i o) (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : ‖x‖ ≤ b/2)
    (ht : 2*p*r+1 ≤ w) (hw' : m+w ≤ n) (hL : n-m ≤ L) :
    ‖F.incoming t p s m n x i (-I) - F.incoming t p s m (m+w) x i (-I)‖ ≤
      (8 + 480 * p) / (s:ℝ)^p ∧
    ‖-F.outgoing t p s m n x o I - -F.outgoing t p s (n-w) n x o I‖ ≤
      (8 + 480 * p) / (s:ℝ)^p := by
  have hm := a.left
  have hm' := a.left_width
  have hn := a.right
  have hn' := a.right_width
  constructor
  · exact h.incoming_local hw hR hs hx (by omega) (by simp) (by omega) (by omega) hw' hL
  rw [neg_sub_neg,norm_sub_rev]
  exact h.outgoing_local hw hR hs hx (by omega) (by simp) (by omega) (by omega) (by omega) hL

lemma Tested.full_cost (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : ‖x‖ < b)
    (hm : m ≤ n) (hL : n-m ≤ L) (hD : ‖H‖ ≤ D) :
    let T := siteHom (SymIdx 2 s) α H
    ‖T + F.incoming t p s m n x i (-I)‖ + ‖T + -F.outgoing t p s m n x o I‖ ≤
      2*D + 4*variationCost L K := by
  intro T
  have hv := variationCost_nonneg L K
  have he : 2 * variationCost L K / s ≤ 2 * variationCost L K :=
    div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ s by omega))
  have h₁ := ((h.end_cost hw hR hs hm hL i (c:=-I) (by simp) hx).1).trans he
  have h₂ := ((h.end_cost hw hR hs hm hL o (c:=I) (by simp) hx).2).trans he
  have h₃ : ‖T‖ ≤ D := (norm_siteHom _ _).trans hD
  refine (add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_
  rw [norm_neg]
  linarith only [h₁,h₂,h₃]

end Cartesian.Family
end Kpz.Yangian.Corrected

