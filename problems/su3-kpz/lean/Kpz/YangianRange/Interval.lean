import Kpz.YangianRange.Coboundary

/-!
# Translation sums on a finite interval

We place one fixed density at every position where it is fully
supported. A change by a difference of translates changes the open
sum by one left and one right endpoint term. Both are fixed matrices
independent of the total interval length.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def interval (A : Obs d (m+1)) (L : ℕ) : Obs d L :=
  ∑ i ∈ range (L-m), padL d 0 L i (m+1) A

def Ends (Y : ∀ L, Obs d L) : Prop :=
  ∃ (k : ℕ) (U W : Obs d k), ∀ᶠ L in atTop,
    Y L = padL d 0 L 0 k U + padL d 0 L (L-k) k W

def InteriorCommutes (F G : ∀ L, Obs d L) : Prop :=
  ∃ k : ℕ, ∀ᶠ L in atTop, ∀ i : Fin L, k ≤ i.val → i.val + k < L →
    ∀ X : One d, Commute (adM (F L) (G L)) (loc i X)

lemma interval_zero (m L : ℕ) :
    interval (0:Obs d (m+1)) L = 0 := by simp [interval]

lemma interval_add (A B : Obs d (m+1)) (L : ℕ) :
    interval (A+B) L = interval A L + interval B L := by simp [interval,sum_add_distrib]

lemma interval_sub (A B : Obs d (m+1)) (L : ℕ) :
    interval (A-B) L = interval A L - interval B L := by simp [interval,sum_sub_distrib]

lemma interval_smul (A : Obs d (m+1)) (z : ℂ) (L : ℕ) :
    interval (z • A) L = z • interval A L := by simp [interval,Finset.smul_sum]

lemma interval_coboundary (B : Obs d m) (L : ℕ) :
    interval (coboundary d m B) L =
      padL d 0 L (L-m) m B - padL d 0 L 0 m B := by
  rw [interval,← Finset.sum_range_sub (fun i => padL d 0 L i m B) (L-m)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [coboundary_apply,map_sub,prefixPad,suffixPad,pad_nested (by omega) (by omega),
    pad_nested (by omega) (by omega),add_zero]

lemma prefix_interval (A : Obs d (m+1)) (h : m+1 ≤ L) :
    interval A L = interval (prefixPad A) L + padL d 0 L (L-(m+1)) (m+1) A := by
  rw [interval,interval,show L-m = L-(m+1)+1 by omega,sum_range_succ]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [prefixPad,pad_nested (by omega) (by omega),add_zero]

lemma suffix_interval (A : Obs d (m+1)) (h : m+1 ≤ L) :
    interval A L = interval (suffixPad A) L + padL d 0 L 0 (m+1) A := by
  rw [interval,interval,show L-m = L-(m+1)+1 by omega,sum_range_succ']
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [suffixPad,pad_nested (by omega) (by omega)]

lemma coboundary_ends (B : Obs d m) : Ends (interval (coboundary d m B)) := by
  refine ⟨m,-B,B,Eventually.of_forall fun L => ?_⟩
  rw [interval_coboundary,map_neg]
  abel

end Kpz.Yangian.Range
