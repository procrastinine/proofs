import Kpz.YangianBoundary.Homogeneous
import Kpz.Yangian.Cut

/-!
# The level-one relation on an embedded pair

A physical gate interchanges the two adjacent factors in an ordered
spin sum. A third spin site contributes equally before and after this
interchange.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {p i j : Fin L}
    (Q : RationalSquare V) (t : ℝ) (b : Fin N)

def wedge (V : Rep G (Fin d)) (b : Fin N) (i j : Fin L) :=
  twist G (fun a => loc i (V.T a)) (fun a => loc j (V.T a)) b

lemma wedge_neg (h : i ≠ j) : wedge V b i j = -wedge V b j i :=
  twist_flip (fun _ _ => loc_comm h _ _) b

lemma wedge_away {M : ChainOp d L} (hi : ∀ a, Commute M (loc i (V.T a)))
    (hj : ∀ a, Commute M (loc j (V.T a))) :
    Commute M (wedge V b i j) := by
  unfold wedge twist
  exact Commute.sum_right _ _ _ fun c _ => Commute.sum_right _ _ _ fun a _ =>
    ((hi a).mul_right (hj c)).smul_right _

lemma embedded_wedge (h : i ≠ j) :
    pair h (twist G (siteL V) (siteR V) b) = wedge V b i j := by
  rw [twist_map]
  simp only [siteL,siteR,pair_kron,loc_one,mul_one,one_mul,wedge]

lemma wedge_sites (h : i ≠ j) :
    wedge V b i j = (-Complex.I/2) • adM (sites V i j) (loc i (V.T b)) := by
  have hh := congrArg (fun A => pair h A) (pair_ad_left V V b)
  simp only [ad_apply,map_sub,map_mul,map_sum,map_smul,pairX,pair_kron,siteL,
    loc_one,mul_one] at hh
  rw [ad_apply,sites,hh]
  simp only [wedge,twist,Finset.smul_sum,smul_smul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
  congr 1
  linear_combination -(G.f b c a : ℂ) / 2 * Complex.I_mul_I

lemma gate_basis (a : Letter p) :
    Commute (gate Q a t) (loc p (V.T b) + loc a.site (V.T b)) := by
  have h := ((Q.labels.gate (t-a.shift)).total b).map (pair a.fresh)
  simp only [map_add,siteL,siteR,pair_kron,loc_one,mul_one,one_mul] at h
  exact h

lemma gate_free (a : Letter p) (hp : i ≠ p) (hi : i ≠ a.site) :
    Commute (gate Q a t) (loc i (V.T b)) :=
  (loc_pair a.fresh hp hi _ _).symm

lemma gate_wedge (a : Letter p) (hp : i ≠ p) (hi : i ≠ a.site) :
    Commute (gate Q a t) (wedge V b p i + wedge V b a.site i) :=
  commute_twist_sum (L:=fun z => loc p (V.T z)) (R:=fun z => loc a.site (V.T z))
    (T:=fun z => loc i (V.T z)) (fun z => gate_basis Q t z a)
    (fun z => gate_free Q t z a hp hi) b

lemma gate_exchange {a : Letter p} (ha : a.shift = 0) :
    gate Q a t * ((t:ℂ) • loc p (V.T b) + wedge V b p a.site) =
      ((t:ℂ) • loc p (V.T b) - wedge V b p a.site) * gate Q a t := by
  have hu : GateAt V V (t-0) (Q.R (t-a.shift)) := by
    rw [ha]
    exact Q.labels.gate _
  have h := congrArg (fun A => pair a.fresh A) (hu.exchange b)
  simpa only [map_mul,map_add,map_smul,map_sub,Complex.ofReal_zero,zero_smul,
    add_zero,embedded_wedge,siteL,pair_kron,loc_one,mul_one,gate] using h

end Kpz.Yangian.BoundaryRow
