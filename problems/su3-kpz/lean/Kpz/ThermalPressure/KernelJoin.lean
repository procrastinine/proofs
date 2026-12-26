import Kpz.ThermalPressure.KernelCarry

/-!
# The energy of several rows at one cut

The data describing the energy at a cut can be combined when one group of
rows follows another. Both groups may depend holomorphically on two
rapidities or be constant. The overlap of a vector transported by the
first group with a vector transported by the second then continues to
complex rapidities, with a bound that depends only on the local data.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {d : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype γ] [DecidableEq γ] [Nonempty γ] {η : Bond d} {β : ℝ}

namespace CutField

/-- Data that do not depend on the rapidities. -/
def constant (R S Y : Term α d) : CutField d α where
  R _ _ := R
  S _ _ := S
  Y _ _ := Y
  gate := .const _
  inverse := .const _
  out := .const _

/-- One group of rows followed by another. -/
def join (D : CutField d α) (E : CutField d γ) : CutField d (α × γ) where
  R w z := gA γ (D.R w z) * gB α (E.R w z)
  S w z := gB α (E.S w z) * gA γ (D.S w z)
  Y w z := leaving (D.R w z) (D.S w z) (D.Y w z) (E.Y w z)
  gate := (D.gate.hom (gA γ)).mul (E.gate.hom (gB α))
  inverse := (E.inverse.hom (gB α)).mul (D.inverse.hom (gA γ))
  out := (D.out.hom (gA γ)).add
    (((D.gate.hom (gA γ)).mul (E.out.hom (gB α))).mul (D.inverse.hom (gA γ)))

/-- At two real rapidities the data come from a unitary gate `Z` and a Hermitian incoming
term `X` that the gate moves through every interval. -/
structure At (η : Bond d) (D : CutField d α) (u v : ℝ) (Z : Gate α d) (X : Term α d) : Prop where
  gate : D.R u v = Z.R
  inverse : D.S u v = Z.Rᴴ
  through : Through η Z.R X
  herm : Xᴴ = X
  out : D.Y u v = exitTerm Z.R X

variable {D : CutField d α} {E : CutField d γ} {u v : ℝ} {Z : Gate α d} {W : Gate γ d}
  {X : Term α d} {Y : Term γ d}

/-- The train of the gate at two real rapidities. -/
def At.train (h : D.At η u v Z X) : Train η Z := trainOf h.through h.herm

lemma At.energy (h : D.At η u v Z X) (n : ℕ) : h.train.centre n = D.energy η n u v := by
  rw [At.train,trainOf_centre,CutField.energy,h.gate,h.inverse,h.out]

/-- The partition ratio at the cut is that of the incoming term. -/
lemma At.ratio (h : D.At η u v Z X) :
    Tendsto (fun n => raw η 1 (D.energy η n u v) 1) atTop (𝓝 (limit η 1 X)) := by
  have he : Tendsto edges atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro n; unfold edges; simp; omega) tendsto_id
  refine ((single_limit _ _ _).comp he).congr fun n => ?_
  rw [← h.energy]
  exact (raw_one h.train (fun n => rfl) n).symm

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma incoming_star (hx : Xᴴ = X) (hy : Yᴴ = Y) (W : Gate γ d) :
    (incoming X W.R Y)ᴴ = incoming X W.R Y := by
  rw [incoming,unit_inverse W.unit_left]
  simp only [conjTranspose_add,conjTranspose_mul,gB_conjTranspose,gA_conjTranspose,hx,hy,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Nonempty α] [Nonempty γ] in
lemma At.join (h : D.At η u v Z X) (h' : E.At η u v W Y) :
    (D.join E).At η u v (joinGate Z W) (incoming X W.R Y) where
  gate := by rw [join_gate,← h.gate,← h'.gate]; rfl
  inverse := by
    rw [join_gate,conjTranspose_mul,gA_conjTranspose,gB_conjTranspose,← h.inverse,← h'.inverse]
    rfl
  through := by rw [join_gate]; exact through_join h.through h'.through
  herm := incoming_star h.herm h'.herm W
  out := by
    have hz : Ring.inverse Z.R = Z.Rᴴ := unit_inverse Z.unit_left
    have hw : Ring.inverse W.R = W.Rᴴ := unit_inverse W.unit_left
    have he := leaving_eq (U:=Z.R) h'.through.invertible X Y
    change leaving (D.R u v) (D.S u v) (D.Y u v) (E.Y u v) = _
    rw [h.gate,h.inverse,h.out,h'.out,← hz,he,exitTerm,unit_inverse (joinGate Z W).unit_left,
      join_gate,conjTranspose_mul,gA_conjTranspose,gB_conjTranspose,hz,hw]

/-- The partition ratios of two groups of rows are multiplied. -/
lemma At.mass (h' : E.At η u v W Y) (X : Term α d) :
    limit η 1 (incoming X W.R Y) = limit η 1 X * limit η 1 Y := h'.through.passage.product X

end CutField

end Kpz.ThermalPressure.Kernel
