import Kpz.YangianCorrected.CoefficientEnds
import Kpz.YangianCorrected.TrialSymmetry

/-!
# Differentiating the finite symmetric register

The exact commutator identity of the truncated matrix needs no
control of derivatives of a polar decomposition.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


variable {H : Mat α} {F G : ℂ → ℕ → Block (Mat α)}

lemma ends_put (i : Fin s) {X Y : ℂ → Block (Mat α)} (h : EndPair H X Y) :
    TwoEnds ((register α s).physical H)
      (fun z => (register α s).put i (X z)) (fun z => (register α s).put i (Y z)) := by
  let R := register α s
  change TwoEnds (R.physical H)
    (fun z => ∑ j, ∑ k, R.physical (X z j k) * (R.U i).E j k)
    (fun z => ∑ j, ∑ k, R.physical (Y z j k) * (R.U i).E j k)
  refine TwoEnds.sum (fun j _ => TwoEnds.sum (fun k _ => ?_))
  have hu : Commute (R.physical H) ((R.U i).E j k) := R.commute i H _ _
  exact ((h j k).map R.physical.toLinearMap.toContinuousLinearMap
    (fun Z => by change R.physical _ = _; rw [map_sub,map_mul,map_mul]; rfl)).mul
    (TwoEnds.fixed hu)

lemma ends_trunc (h : ∀ n, EndPair H (fun z => F z n) (fun z => G z n))
    (i : Fin s) (p : ℕ) (x : ℂ) :
    TwoEnds ((register α s).physical H)
      (fun z => Doublet.trunc (coefficients (F z) s i) p x)
      (fun z => Doublet.trunc (coefficients (G z) s i) p x) := by
  apply TwoEnds.sum
  intro n _
  have he := ends_put i (h n)
  simp only [Slots.put,place] at he
  simp only [coefficients,physical,dilate,Function.comp_apply,map_smul]
  exact (he.smul _).smul _

lemma ends_fuse (h : ∀ n, EndPair H (fun z => F z n) (fun z => G z n))
    (p s : ℕ) (x : ℂ) :
    TwoEnds ((register α s).physical H)
      (fun z => Doublet.fuse (coefficients (F z) s) label p x)
      (fun z => Doublet.fuse (coefficients (G z) s) label p x) := by
  unfold Doublet.fuse
  generalize List.finRange s = l
  induction l with
  | nil => simp only [List.map_nil,List.prod_nil]; exact TwoEnds.one
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (ends_trunc h i _ _).mul ih

lemma ends_trial (h : ∀ n, EndPair H (fun z => F z n) (fun z => G z n))
    (p s : ℕ) (x : ℂ) :
    TwoEnds (siteHom (SymIdx 2 s) α H)
      (fun z => trial (F z) p s x) (fun z => trial (G z) p s x) := by
  apply (ends_fuse h (Doublet.order p s) s x).map (contraction α s)
  intro X
  have he := (projects α s).left_action projection_star (compatible α s)
    (corner α s) 0 H X
  have hf := (projects α s).right_action (corner α s) 0 H X
  simp only [Slots.diagonal,map_zero,sum_const_zero,zero_add,physical_diagonal] at he hf
  rw [map_sub]
  exact congrArg₂ (· - ·) he hf

lemma ends_series {j l : ℂ → Triple (Mat α)} (hq : ∀ a, Commute H (q a))
    (hj : ∀ a, TwoEnds H (fun z => j z a) (fun z => l z a))
    (p s : ℕ) (x : ℂ) :
    TwoEnds (siteHom (SymIdx 2 s) α H)
      (fun z => trial (series q (j z)) p s x) (fun z => trial (series q (l z)) p s x) :=
  ends_trial (EndPair.coefficients hq hj) _ _ _

end Kpz.Yangian.Corrected.Symmetric

