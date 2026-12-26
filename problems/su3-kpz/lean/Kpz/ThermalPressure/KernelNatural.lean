import Kpz.ThermalPressure.KernelDouble
import Kpz.ThermalPressure.KernelWide
import Kpz.ThermalDefect.PartitionTrace
import Kpz.ThermalDefect.LogarithmicTrace

/-!
# Splitting an expectation at the cut

The energy at a cut and the observables near it are natural in the
register: a linear map that intertwines two gates, their inverses and
their entering terms also intertwines the weighted observables. When the
normalized traces of a register split into those of two others, the
expectations at the cut split in the same proportion, on every finite
interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff

namespace Kpz.ThermalPressure.Kernel

section Wires
variable {d n r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {J : Matrix ι κ ℂ}

lemma wire_site {E : Type} [Fintype E] [DecidableEq E] (J : Matrix ι κ ℂ) (X : Mat E) :
    Wire J (siteHom ι E X) (siteHom κ E X) := by
  rw [Wire,siteHom_apply,siteHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

lemma wire_one {E : Type} [Fintype E] [DecidableEq E] (J : Matrix ι κ ℂ) :
    Wire J (1 : PairM ι E) (1 : PairM κ E) := by
  rw [Wire,Matrix.one_mul,Matrix.mul_one]

lemma wire_term {A : Term ι d} {D : Term κ d} (h : Wire J A D) (i : Fin n) :
    Wire J (thA i A) (thA i D) := intertwine_site h i

lemma wire_run {A : Term ι d} {D : Term κ d} (h : Wire J A D) (l : List (Fin n)) :
    Wire J (run l A) (run l D) := by
  induction l with
  | nil => exact wire_one J
  | cons i l ih => rw [run_cons,run_cons]; exact (wire_term h i).mul ih

variable [NeZero d] {η : Bond d}

lemma wire_energy {A B Y : Term ι d} {A' B' Y' : Term κ d} (ha : Wire J A A') (hb : Wire J B B')
    (hy : Wire J Y Y') (n : ℕ) : Wire J (energy η A B Y n) (energy η A' B' Y' n) := by
  have h := ((wire_term ha (centreSite n)).mul (wire_site J (η.bondF 0 (edges n+1)
    (0+((n+1:ℕ) : ℤ))))).mul (wire_term hb (centreSite n))
  have hs := (wire_site J (η.bondF 0 (edges n+1) (0+((n+1:ℕ) : ℤ)))).smul (-1)
  rw [energy,energy,defect,defect,sub_eq_add_neg,sub_eq_add_neg,← neg_one_smul ℂ (bridgeBond η ι n),
    ← neg_one_smul ℂ (bridgeBond η κ n)]
  exact (wire_site J _).add ((wire_term hy _).add (h.add hs))

lemma wire_carried {A B : Term ι d} {A' B' : Term κ d}
    (ha : Wire J A A') (hb : Wire J B B') (x y : Loc d) (n : ℕ) :
    Wire J (carried η 1 r x y A B n) (carried η 1 r x y A' B' n) := by
  unfold carried
  rw [conjTranspose_siteHom,conjTranspose_siteHom]
  exact (((wire_run ha _).mul (wire_site J _)).mul (wire_run hb _)).mul
    (((wire_run hb _).mul (wire_site J _)).mul (wire_run ha _))

end Wires

section Tests
variable {d r : ℕ} [NeZero d] {η : Bond d}

/-- The gate of a register, its inverse, and a third matrix that enters linearly. -/
inductive Part | gate | back | input

/-- Either the constant one or two local observables next to the cut. -/
def near (η : Bond d) (r : ℕ) (o : Option (Loc d × Loc d)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Term ι d) (n : ℕ) : Joint ι d (edges n+1) :=
  match o with
  | none => 1
  | some (x,y) => carried η 1 r x y A B n

/-- The weighted observable at the cut, as a function of the register. -/
def weighted (η : Bond d) (r : ℕ) (o : Option (Loc d × Loc d)) (n : ℕ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Part → Term ι d) : Joint ι d (edges n+1) :=
  weight (energy η (A .gate) (A .back) (A .gate * A .input * A .back) n) 1 *
    near η r o (A .gate) (A .back) n

omit [NeZero d] in
lemma continuous_term {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (i : Fin n) :
    Continuous (thA (α:=ι) (d:=d) i) :=
  (thA (α:=ι) (d:=d) i).toLinearMap.toContinuousLinearMap.continuous

omit [NeZero d] in
lemma continuous_run {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (l : List (Fin n)) :
    Continuous (run (α:=ι) (d:=d) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    rw [show run (α:=ι) (i::l) = fun X => thA i X * run l X from funext (run_cons i l)]
    exact (continuous_term i).mul ih

lemma continuous_near (o : Option (Loc d × Loc d)) {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Continuous fun A : Part → Term ι d => near η r o (A .gate) (A .back) n := by
  cases o with
  | none => exact continuous_const
  | some o =>
    have hg (l : List (Fin (edges n+1))) :
        Continuous fun A : Part → Term ι d => run l (A .gate) :=
      (continuous_run l).comp (continuous_apply _)
    have hb (l : List (Fin (edges n+1))) :
        Continuous fun A : Part → Term ι d => run l (A .back) :=
      (continuous_run l).comp (continuous_apply _)
    exact (((hg _).mul continuous_const).mul (hb _)).mul
      (((hb _).mul continuous_const).mul (hg _))

/-- Weighted observables at the cut are natural in the register. -/
def cutTest (η : Bond d) (r : ℕ) (o : Option (Loc d × Loc d)) (n : ℕ) :
    TraceTest Part d (Cfg d (edges n+1)) where
  eval A := weighted η r o n A
  continuous ι := by
    intro _ _
    have he : Continuous (NormedSpace.exp (𝔸:=Joint ι d (edges n+1))) :=
      (show Differentiable ℂ (NormedSpace.exp (𝔸:=Joint ι d (edges n+1))) from fun z =>
        (NormedSpace.exp_analytic z).differentiableAt).continuous
    have hg : Continuous fun A : Part → Term ι d => A .gate := continuous_apply _
    have hb : Continuous fun A : Part → Term ι d => A .back := continuous_apply _
    have hi : Continuous fun A : Part → Term ι d => A .input := continuous_apply _
    have h : Continuous fun A : Part → Term ι d =>
        energy η (A .gate) (A .back) (A .gate * A .input * A .back) n := by
      unfold energy defect
      exact continuous_const.add (((continuous_term _).comp ((hg.mul hi).mul hb)).add
        ((((continuous_term _).comp hg).mul continuous_const).mul ((continuous_term _).comp hb)
          |>.sub continuous_const))
    simp only [weighted,ThermalState.weight,one_smul]
    exact (he.comp h.neg).mul (continuous_near o n)
  natural {ι κ} _ _ _ _ {A D J} h := by
    refine Wire.mul (intertwine_weight (wire_energy (h _) (h _)
      (((h _).mul (h _)).mul (h _)) n)) ?_
    cases o with
    | none => exact wire_one J
    | some o => exact wire_carried (h _) (h _) o.1 o.2 n

lemma raw_weighted (o : Option (Loc d × Loc d)) (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Part → Term ι d) :
    raw η 1 (energy η (A .gate) (A .back) (A .gate * A .input * A .back) n)
        (near η r o (A .gate) (A .back) n) =
      (Fintype.card (Cfg d (edges n+1)):ℂ) / partition (η.HZ 0 (edges n+1)) 1 *
        ntr ((cutTest η r o n).eval A) := by
  have ha : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (Fintype.card (Cfg d (edges n+1)):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := partition_ne_zero _ 1 (η.HZ_conjTranspose 0 (edges n+1))
  change _ / partition (free η ι (edges n)) 1 =
    _ * ((Fintype.card (ι × Cfg d (edges n+1)):ℂ)⁻¹ * Matrix.trace _)
  rw [free_partition,Fintype.card_prod,Nat.cast_mul]
  change Matrix.trace (weighted η r o n A) / _ = _ * (_ * Matrix.trace (weighted η r o n A))
  field_simp

/-- When the traces of a register split, so do the expectations at the cut. -/
theorem raw_split {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] [Fintype μ] [DecidableEq μ] [Nonempty μ]
    {A : Part → Term ι d} {D : Part → Term κ d} {H : Part → Term μ d} {p : ℝ}
    (h : TraceSplit A D H p) (o : Option (Loc d × Loc d)) (n : ℕ) :
    raw η 1 (energy η (A .gate) (A .back) (A .gate * A .input * A .back) n)
        (near η r o (A .gate) (A .back) n) =
      p * raw η 1 (energy η (D .gate) (D .back) (D .gate * D .input * D .back) n)
        (near η r o (D .gate) (D .back) n) +
      (1-(p:ℂ)) * raw η 1 (energy η (H .gate) (H .back) (H .gate * H .input * H .back) n)
        (near η r o (H .gate) (H .back) n) := by
  simp only [raw_weighted,h (cutTest η r o n)]
  ring

end Tests

end Kpz.ThermalPressure.Kernel
