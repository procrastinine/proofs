import Kpz.ThermalDefect.WireJet

/-!
# Adding an unused register

Naturality for rectangular matrices makes these identities
independent of the dimensions of the two factors.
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


def incLeft (ι : Type) [DecidableEq ι] (b : κ) : Matrix (ι × κ) ι ℂ :=
  fun x a => if x.1 = a ∧ x.2 = b then 1 else 0

def incRight (κ : Type) [DecidableEq κ] (a : ι) : Matrix (ι × κ) κ ℂ :=
  fun x b => if x.1 = a ∧ x.2 = b then 1 else 0

omit [NeZero d] in
lemma left_iff {U : Term (ι × κ) d} :
    (∀ b : κ, Wire (incLeft ι b) U X) ↔ U = gA κ X := by
  constructor
  · intro h
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
    simpa [gA_apply,incLeft,Fintype.sum_prod_type,ite_and] using
      Wire.entry_iff.mp (h b') (a,b) a' i j
  · rintro rfl b
    apply Wire.entry_iff.mpr
    rintro ⟨a,b'⟩ a' i j
    simp [gA_apply,incLeft,Fintype.sum_prod_type,ite_and]

omit [NeZero d] in
lemma right_iff {U : Term (ι × κ) d} :
    (∀ a : ι, Wire (incRight κ a) U Y) ↔ U = gB ι Y := by
  constructor
  · intro h
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
    simpa [gB_apply,incRight,Fintype.sum_prod_type,ite_and] using
      Wire.entry_iff.mp (h a') (a,b) b' i j
  · rintro rfl a
    apply Wire.entry_iff.mpr
    rintro ⟨a',b⟩ b' i j
    simp [gB_apply,incRight,Fintype.sum_prod_type,ite_and]

lemma response_left (κ : Type) [Fintype κ] [DecidableEq κ] (Q : RationalSquare V)
    (hf : Smooth F) (hc : width c ≤ m) :
    response Q m (fun z => gA κ (F z)) c = gA κ (response Q m F c) := by
  apply left_iff.mp
  intro b
  exact Wire.response_map (fun z => left_iff.mpr rfl b) Q
    (smooth_linear ((gA κ).toLinearMap.restrictScalars ℝ) hf) hf hc

lemma response_right (ι : Type) [Fintype ι] [DecidableEq ι] (Q : RationalSquare V)
    (hh : Smooth H) (hc : width c ≤ m) :
    response Q m (fun z => gB ι (H z)) c = gB ι (response Q m H c) := by
  apply right_iff.mp
  intro a
  exact Wire.response_map (fun z => right_iff.mpr rfl a) Q
    (smooth_linear ((gB ι).toLinearMap.restrictScalars ℝ) hh) hh hc

end Kpz.ThermalDefect
