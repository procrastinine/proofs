import Kpz.YangianCorrected.DisjointIntervals
import Kpz.YangianCorrected.WindowEmbedding

/-!
# Commutation across an arbitrary physical gap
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
variable {a b w : ℕ}

private lemma before (F : Family ι (Mat α)) (t : Finset ι) (hle : n ≤ a) :
    let A := F.encoded
    let q := total A.site m n
    let j := A.parameter m n (F.active t m n) (fun _ => 1)
    let p := total A.site a b
    let l := A.parameter a b (F.active t a b) (fun _ => 1)
    Apart q p ∧ Apart q l ∧ Apart j p ∧ Apart j l := by
  let C := F.encoded.vary (fun _ => (1 : ℂ))
  let f := F.active t m n
  let g := F.active t a b
  have hf : C.Inside m n f := F.inside_active t m n
  have hg : C.Inside a b g := F.inside_active t a b
  have ha : Apart (total C.site m n) (total C.site a b) :=
    apart_total fun y hy _ => (apart_total fun x _ hx =>
      (C.separate x y (hx.trans_le (hle.trans hy))).symm).symm
  have hb : Apart (total C.site a b) (-C.charge m n f) :=
    apart_neg (apart_total fun _ hy _ => C.apart_right hf (hle.trans hy)).symm
  have he : Apart (total C.site m n) (-C.charge a b g) :=
    apart_neg (apart_total fun _ _ hx => (C.apart_left hg (hx.trans_le hle)).symm).symm
  have hl : Apart (C.charge m n f) (C.charge a b g) :=
    C.outside_charge (fun _ hx _ => C.apart_right hf (hle.trans hx)) fun i hi =>
      (C.outside_charge
        (fun _ _ hx => C.local_site i _ (.inl (hx.trans_le (hle.trans (hg i hi).1))))
        fun j hj => (C.local_term j i ((hf j hj).2.trans (hle.trans (hg i hi).1))).symm).symm
  exact ⟨ha,he,hb.symm,apart_neg (apart_neg hl.symm).symm⟩

theorem Intervals.disjoint (U : F.Intervals t L K p s) (V : F.Intervals t L K p w)
    (h : F.Tested t r) (hle : n ≤ a ∨ b ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    Commute (Mixed.left (SymIdx 2 s) (SymIdx 2 w) α (U.value m n z))
      (Mixed.right (SymIdx 2 s) (SymIdx 2 w) α (V.value a b z)) := by
  by_cases hu : m < n ∧ n-m ≤ L
  · by_cases hv : a < b ∧ b-a ≤ L
    · apply Pair.disjoint (h.solution hu.1.le _) (h.solution hv.1.le _)
        (h.compact m n) (h.compact a b) _ _ _ _ (U.valid m n hu.1 hu.2) (V.valid a b hv.1 hv.2) hz
      · exact hle.elim (fun h₁ => (before F t h₁).1) (fun h₁ => (before F t h₁).1.symm)
      · exact hle.elim (fun h₁ => (before F t h₁).2.1) (fun h₁ => (before F t h₁).2.2.1.symm)
      · exact hle.elim (fun h₁ => (before F t h₁).2.2.1) (fun h₁ => (before F t h₁).2.1.symm)
      · exact hle.elim (fun h₁ => (before F t h₁).2.2.2) (fun h₁ => (before F t h₁).2.2.2.symm)
    rw [V.elsewhere a b hv,map_one]
    exact Commute.one_right _
  rw [U.elsewhere m n hu,map_one]
  exact Commute.one_left _

end Cartesian.Family
end Kpz.Yangian.Corrected

