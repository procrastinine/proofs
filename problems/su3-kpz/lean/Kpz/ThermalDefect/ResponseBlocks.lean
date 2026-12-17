import Kpz.ThermalDefect.Select
import Kpz.ThermalDefect.ResponseBound

/-!
# Tensor and partial trace formulas for the finite response

A register of any dimension only indexes matrix blocks. In particular,
a vanishing partial trace stays zero, also for the largest representations.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


omit [NeZero d] [NeZero m] in
lemma select_encode (a b : ι) (U : PairM ι (Cfg d m)) :
    select a b (encodeRegister ι d m U) = encodeRegister Unit d m (select a b U) := by
  ext ⟨u,x⟩ ⟨v,y⟩
  rw [select_apply, encode_entry, encode_entry, select_apply]

lemma select_response (a b : ι) (Q : RationalSquare V) (hf : Smooth F)
    (hc : width c ≤ m) :
    select a b (response Q m F c) = response Q m (fun t => select a b (F t)) c := by
  rw [response, response, select_encode,map_sum]
  refine congrArg (encodeRegister Unit d m) (Finset.sum_congr rfl fun n hn => ?_)
  rw [← Complex.coe_smul (c n), map_smul,map_smul,
    select_coefficient a b Q hf (show n < m from by have := width_le.mp hc n hn; omega)]
  rw [Complex.coe_smul]

omit [NeZero d] [NeZero m] [DecidableEq ι] in
lemma select_polynomial (a b : ι) (X : Fin m → Term ι d) :
    (fun t => select a b (polynomial X t)) =
      polynomial (fun j => siteHom Unit _ (registerBlock a b (X j))) := by
  funext t
  simp only [polynomial, ← Complex.coe_smul, map_smul, map_sum]
  rfl

theorem registerMap_block (Q : RationalSquare V) (hc : width c ≤ m)
    (X : Fin m → Term ι d) (a b : ι) :
    registerBlock a b (registerMap ι Q m c X) =
    bareMap Q m c (fun j => registerBlock a b (X j)) := by
  have he := select_response a b Q (polynomial_smooth X) hc
  rw [select_polynomial] at he
  ext x y
  have hh := congrFun (congrFun he ((),x)) ((),y)
  rw [select_apply] at hh
  exact hh

theorem registerMap_tensor (Q : RationalSquare V) (hc : width c ≤ m)
    (T : Mat ι) (X : Fin m → One d) :
    registerMap ι Q m c (fun j => T ⊗ₖ X j) = T ⊗ₖ bareMap Q m c X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have he : (fun j => registerBlock a b (T ⊗ₖ X j)) = T a b • X := rfl
  have h := registerMap_block Q hc (fun j => T ⊗ₖ X j) a b
  rw [he, map_smul] at h
  exact congrFun (congrFun h x) y

def atEntrance (m : ℕ) [NeZero m] {A : Type} [Zero A] (X : A) : Fin m → A :=
  Pi.single 0 X

theorem registerMap_first (Q : RationalSquare V) (hc : width c ≤ m)
    (T : Mat ι) (X : One d) :
    registerMap ι Q m c (atEntrance m (T ⊗ₖ X)) = T ⊗ₖ firstMap Q m c X := by
  have he : atEntrance m (T ⊗ₖ X) = fun j => T ⊗ₖ atEntrance m X j := by
    funext j
    by_cases hj : j = 0
    · subst j; simp [atEntrance]
    · simp [atEntrance,Pi.single_eq_of_ne hj]
  rw [he, registerMap_tensor Q hc]
  rfl

omit [DecidableEq ι] in
lemma trace_blocks {A : Type} (U : PairM ι A) :
    ptrA U = (Fintype.card ι:ℂ)⁻¹ • ∑ a, registerBlock a a U := by
  ext x y
  rw [Matrix.smul_apply, Matrix.sum_apply]
  rfl

theorem registerMap_trace (Q : RationalSquare V) (hc : width c ≤ m)
    (X : Fin m → Term ι d) :
    ptrA (registerMap ι Q m c X) = bareMap Q m c (fun j => ptrA (X j)) := by
  have he : (fun j => ptrA (X j)) = (Fintype.card ι:ℂ)⁻¹ •
      ∑ a, (fun j => registerBlock a a (X j)) := by
    funext j
    rw [Pi.smul_apply, Finset.sum_apply, trace_blocks]
  rw [he, map_smul, map_sum, trace_blocks]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun a _ => registerMap_block Q hc X a a)

theorem registerMap_traceless (Q : RationalSquare V) (hc : width c ≤ m)
    (X : Fin m → Term ι d) (hx : ∀ j, ptrA (X j) = 0) :
    ptrA (registerMap ι Q m c X) = 0 := by
  rw [registerMap_trace Q hc, show (fun j => ptrA (X j)) = 0 from funext hx, map_zero]

end Kpz.ThermalDefect
