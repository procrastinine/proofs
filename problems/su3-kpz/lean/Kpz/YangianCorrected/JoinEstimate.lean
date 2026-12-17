import Kpz.YangianCorrected.ShortGluing
import Kpz.YangianCorrected.CellBound

/-!
# Size of joins and connected cell contributions

One short-interval inequality gives a bound for any number of
adjacent links, with no dependence on the length of a cell.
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
variable [DecidableEq ι] [Nonempty α] {b : ℝ} {z : ℂ}

open Window CellWord
variable {d : ℕ} {u : ℝ}

def joinCost (L p d : ℕ) (K : ℝ) :=
  glueCost L p K + (6 * (d:ℝ) + 3) * cost L p K

lemma joinCost_nonneg (L p d : ℕ) (K : ℝ) : 0 ≤ joinCost L p d K := by
  have := glueCost_nonneg L p K
  have := cost_nonneg L p K
  unfold joinCost
  positivity

theorem Intervals.join_bound (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s)
    (hs : 4 ≤ s) (hp : 0 < p) (hd : 0 < d) (hl : 2*p*r ≤ d) (hL : 2*d+1 ≤ L)
    (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (h₁ : l+d ≤ k) (h₂ : k+d ≤ n) :
    ‖(join (truncate (U.realRows hu) d) l k n : PairM (SymIdx 2 s) α) - 1‖ ≤
      joinCost L p d K / s := by
  have hc := U.consistent h hw hR hd hl hL hu ha
  have hg (m j : ℕ) (hm : m+d = j) :
      ‖(U.realRows hu m (j+d) : PairM (SymIdx 2 s) α) -
        (U.realRows hu j (j+d) : PairM (SymIdx 2 s) α) * U.realRows hu m j‖ ≤
        glueCost L p K / s := by
    have he : ‖(U.realRows hu m j : PairM (SymIdx 2 s) α)‖ ≤ 3 := by
      rw [CStarRing.norm_coe_unitary]
      norm_num
    exact U.short_glue h hw hR hs hp (m:=m) (k:=j) (n:=j+d) (by omega) (by omega)
      (by omega) (by simpa using ha) he
  have h₀ := cost_nonneg L p K
  refine (hc.join_near_one (by positivity) hg h₁ h₂).trans ?_
  rw [joinCost,add_div,mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_power_le h₀ (by omega) hp) (by positivity))

theorem Intervals.linked_bound (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s)
    (hs : 4 ≤ s) (hp : 0 < p) (hd : 0 < d) (hl : 2*p*r ≤ d) (hL : 2*d+1 ≤ L)
    (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hk : d ≤ k)
    (c : List ℕ) (ht : ∀ j ∈ c, d ≤ j) (X : PairM (SymIdx 2 s) α) :
    ‖linked (CellWord.rotate _) (cells (truncate (U.realRows hu) d) d k c) X‖ ≤
      (2 * (joinCost L p d K / s))^c.length * ‖X‖ := by
  refine real_bound (div_nonneg (joinCost_nonneg ..) (by positivity)) c ?_ ht X
  intro i hi _
  rw [inverse_edge]
  exact U.join_bound h hw hR hs hp hd hl hL hu ha (by omega) le_rfl

end Cartesian.Family
end Kpz.Yangian.Corrected

