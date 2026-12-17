import Kpz.YangianCorrected.RegisterSeries
import Kpz.YangianCorrected.SeparatedSlots

/-!
# Exact factorization when corrections across a cut vanish
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

theorem formal_product {N : ℕ → Block (Mat α)}
    (hm : Separate M N) (hn : Solution q j N) (hs : 0 < s) :
    formal (Fundamental.convolution M N) s = formal M s * formal N s := by
  rw [formal_eq,formal_eq,formal_eq]
  exact (register α s).compressed_product (projects α s) (corner α s) hm hn hs

variable {ι : Type} {m k n : ℕ} {l r : Finset ι} {c : ι → ℂ}

lemma independent_passages (C : Chain ι (Mat α))
    (hl : C.Inside m k l) (hr : C.Inside k n r)
    (h₁ : Solution (Corrected.total C.site m k) (C.parameter m k l c) (C.passage m k l c))
    (h₂ : Solution (Corrected.total C.site k n) (C.parameter k n r c) (C.passage k n r c)) :
    Separate (C.passage k n r c) (C.passage m k l c) := by
  let D := C.vary c
  have ha : Apart (Corrected.total D.site m k) (Corrected.total D.site k n) :=
    apart_total fun y hy _ => (apart_total fun x _ hx =>
      (D.separate x y (hx.trans_le hy)).symm).symm
  have hb : Apart (Corrected.total D.site k n) (-D.charge m k l) :=
    apart_neg (apart_total fun _ hy _ => D.apart_right hl hy).symm
  have he : Apart (Corrected.total D.site m k) (-D.charge k n r) :=
    apart_neg (apart_total fun _ _ hx => (D.apart_left hr hx).symm).symm
  have hf := apart_neg (apart_neg (D.apart_charge hl hr)).symm
  exact h₂.separated h₁ ha.symm hb he.symm hf

theorem split [DecidableEq ι] (C : Chain ι (Mat α))
    (hm : m ≤ k) (hn : k ≤ n) (hl : C.Inside m k l) (hr : C.Inside k n r)
    (h₀ : Solution (Corrected.total C.site m n)
      (C.parameter m n (l ∪ r) c) (C.passage m n (l ∪ r) c))
    (h₁ : Solution (Corrected.total C.site m k) (C.parameter m k l c) (C.passage m k l c))
    (h₂ : Solution (Corrected.total C.site k n) (C.parameter k n r c) (C.passage k n r c))
    (hs : 0 < s) :
    formal (C.passage m n (l ∪ r) c) s =
      formal (C.passage k n r c) s * formal (C.passage m k l c) s := by
  rw [C.passage_cut hm hn hl hr h₀ h₁ h₂]
  exact formal_product (independent_passages C hl hr h₁ h₂) h₁ hs

end Kpz.Yangian.Corrected.Symmetric
