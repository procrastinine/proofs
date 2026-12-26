import Kpz.ThermalPressure.KernelRow

/-!
# The kernel of a pair of rows

Two rows act one after the other at the same cut. Their joint energy is
holomorphic in both rapidities, and its partition ratio is the product
of the two single ratios. An expectation in the joint state, known for
real rapidities, therefore has a continuation to the bistrip.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure.Kernel

section
variable {d : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype γ] [DecidableEq γ] [Nonempty γ] {η : Bond d} {R : Gate α d} {S : Gate γ d}

/-- The outgoing term of two rows. -/
def leaving (R R' X : Term α d) (Y : Term γ d) : Term (α × γ) d :=
  gA γ X + gA γ R * gB α Y * gA γ R'

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma swapped_first (X : Term γ d) :
    relabel (Equiv.prodComm γ α) (gA α X) = gB α X := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩
  rw [relabel_apply,gB_apply]
  exact gA_apply X b b' a a' x y

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma swapped_second (X : Term α d) :
    relabel (Equiv.prodComm γ α) (gB γ X) = gA γ X := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩
  rw [relabel_apply,gA_apply]
  exact gB_apply X b b' a a' x y

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma relabel_term {n : ℕ} (i : Fin n) (X : Term (γ × α) d) :
    relabel (Equiv.prodComm γ α) (thA i X) = thA i (relabel (Equiv.prodComm γ α) X) := by
  rw [relabel_extend,relabel_extend]
  exact Kpz.Profile.Cut.extend_thA (slotChange (Equiv.prodComm γ α)).toAlgHom _ _

lemma append_input (T : Train η R) (W : Train η S) {X : Term α d} {Y : Term γ d} {n : ℕ}
    (hx : T.C n false = thA (endSite false n) X) (hy : W.C n false = thA (endSite false n) Y) :
    (T.append W).C n false = thA (endSite false n) (incoming X S.R Y) := by
  have h : (T.append W).C n false =
      relabel (Equiv.prodComm γ α) ((W.combine T).C n false) := (relabel_extend _ _).symm
  rw [h]
  simp only [Train.combine,Bool.false_eq_true,ite_false,hx,hy,Gate.Rg,← thA_gA,← thA_gB,
    ← thA_conjTranspose,← map_mul,← map_add]
  rw [relabel_term]
  simp only [map_add,map_mul,relabel_star,swapped_first,swapped_second]
  rw [incoming,unit_inverse S.unit_left,gB_conjTranspose]
  simp only [map_add,map_mul]

lemma append_output (T : Train η R) (W : Train η S) {X : Term α d} {Y : Term γ d} {n : ℕ}
    (hx : T.C n true = thA (endSite true n) X) (hy : W.C n true = thA (endSite true n) Y) :
    (T.append W).C n true = thA (endSite true n) (leaving R.R R.Rᴴ X Y) := by
  have h : (T.append W).C n true =
      relabel (Equiv.prodComm γ α) ((W.combine T).C n true) := (relabel_extend _ _).symm
  rw [h]
  simp only [Train.combine,ite_true,hx,hy,Gate.Rg,← thA_gA,← thA_gB,
    ← thA_conjTranspose,← map_mul,← map_add]
  rw [relabel_term]
  simp only [map_add,map_mul,relabel_star,swapped_first,swapped_second]
  rw [leaving,gA_conjTranspose]
  simp only [map_add,map_mul]
  exact add_comm _ _

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma join_gate (R : Gate α d) (S : Gate γ d) :
    (joinGate R S).R = gA γ R.R * gB α S.R := by
  change relabel _ (S.stack R).R = _
  rw [Gate.stack_R,map_mul,swapped_first,swapped_second]

omit [Nonempty α] in
/-- The partition ratio at the cut is the one at the entrance. -/
lemma raw_one (T : Train η R) {X : Term α d} (hx : ∀ n, T.C n false = thA 0 X) (n : ℕ) :
    raw η 1 (T.centre n) 1 = single η 1 X (edges n) := by
  have hu : IsUnit (R.Uk (r:=edges n+1) (n+2)) :=
    isUnit_iff_exists_inv.mpr ⟨_,mul_eq_one_comm.mp (R.Uk_unitary _).1⟩
  have hs : SemiconjBy (R.Uk (n+2)) (free η α (edges n) + T.C (edges n) false) (T.centre n) := by
    change _ = turnBy _ _ * _
    rw [turnBy,Matrix.mul_assoc,(R.Uk_unitary _).1,Matrix.mul_one]
  rw [raw,Matrix.mul_one,← partition,← partition_intertwine hu hs,hx]
  rfl

end

section
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} (R S : SpectralRow Q) {c : Flows} (hc : width c + 1 ≤ m)

/-- The two real rows as a single train. -/
def pairTrain (u v : ℝ) := (rowTrain R hc u).append (rowTrain S hc v)

/-- The joint energy of two rows. -/
def pairField (m : ℕ) [NeZero m] (c : Flows) : CutField (d^m) (R.Aux × S.Aux) where
  R w z := gA S.Aux (blockGate m (R.U w)) * gB R.Aux (blockGate m (S.U z))
  S w z := gB R.Aux (Ring.inverse (blockGate m (S.U z))) *
    gA S.Aux (Ring.inverse (blockGate m (R.U w)))
  Y w z := leaving (blockGate m (R.U w)) (Ring.inverse (blockGate m (R.U w)))
    (exitTerm (blockGate m (R.U w)) (entrance Q m R.U c w))
    (exitTerm (blockGate m (S.U z)) (entrance Q m S.U c z))
  gate := ((StripField.first (analytic_strip (row_gate R m))).hom (gA S.Aux)).mul
    ((StripField.second (analytic_strip (row_gate S m))).hom (gB R.Aux))
  inverse := ((StripField.second (analytic_strip (row_inverse S m))).hom (gB R.Aux)).mul
    ((StripField.first (analytic_strip (row_inverse R m))).hom (gA S.Aux))
  out := ((StripField.first (analytic_strip (row_exit R m c))).hom (gA S.Aux)).add
    ((((StripField.first (analytic_strip (row_gate R m))).hom (gA S.Aux)).mul
      ((StripField.second (analytic_strip (row_exit S m c))).hom (gB R.Aux))).mul
      ((StripField.first (analytic_strip (row_inverse R m))).hom (gA S.Aux)))

lemma pair_energy (u v : ℝ) (n : ℕ) :
    (pairTrain R S hc u v).centre n = (pairField R S m c).energy (Q.cellEnergy hc) n u v := by
  have hr : Ring.inverse (blockGate m (R.U u)) = (cellGate (rowGate R u) m).Rᴴ :=
    unit_inverse (cellGate (rowGate R u) m).unit_left
  have hs : Ring.inverse (blockGate m (S.U v)) = (cellGate (rowGate S v) m).Rᴴ :=
    unit_inverse (cellGate (rowGate S v) m).unit_left
  have hh := energy_train (Q.cellEnergy hc) (T:=pairTrain R S hc u v) (X:=fun b => if b then
      leaving (cellGate (rowGate R u) m).R (cellGate (rowGate R u) m).Rᴴ
        (exitTerm (blockGate m (R.U u)) (entrance Q m R.U c u))
        (exitTerm (blockGate m (S.U v)) (entrance Q m S.U c v))
      else incoming (entrance Q m R.U c u) (cellGate (rowGate S v) m).R (entrance Q m S.U c v))
    (fun n b => by
      cases b
      · exact append_input _ _ rfl rfl
      · exact append_output _ _ rfl rfl) n
  rw [hh,CutField.energy]
  simp only [pairField,hr,hs,join_gate,conjTranspose_mul,gA_conjTranspose,gB_conjTranspose]
  rfl

lemma pair_ratio (u v : ℝ) :
    Tendsto (fun n => raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n u v) 1)
      atTop (𝓝 (ratio R hc u * ratio S hc v)) := by
  have hp := (S.gate.through hc (real_inside v)).passage.product (entrance Q m R.U c u)
  unfold ratio
  rw [← hp]
  have he : Tendsto edges atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro n; unfold edges; simp; omega) tendsto_id
  refine ((single_limit _ _ _).comp he).congr fun n => ?_
  rw [← pair_energy]
  exact (raw_one (pairTrain R S hc u v) (fun n => append_input _ _ rfl rfl) n).symm

/-- The limiting expectation at the cut, continued to complex rapidities. -/
theorem pair_kernel (hr : Reflective R) (hs : Reflective S)
    {A : ∀ n, ℂ → ℂ → Joint (R.Aux × S.Aux) (d^m) (edges n+1)} (hA : Observables A)
    {f : ℝ → ℝ → ℂ} (hf : ∀ u v : ℝ, Tendsto (fun n =>
      gibbs ((pairTrain R S hc u v).centre n) 1 (A n u v)) atTop (𝓝 (f u v))) :
    ∃ K : StripKernel f, ∀ w ∈ strip, ∀ z ∈ strip, Tendsto (fun n =>
      raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z) (A n w z) /
        (ratio R hc w * ratio S hc z)) atTop (𝓝 (K.K w z)) := by
  obtain ⟨K,hK⟩ := (pairField R S m c).kernel (Q.cellEnergy hc) 1 hA
    (f:=fun u v => f u v * (ratio R hc u * ratio S hc v)) (fun u v => by
      refine ((hf u v).mul (pair_ratio R S hc u v)).congr fun n => ?_
      rw [← pair_energy]
      exact (raw_gibbs _ _ ((pairTrain R S hc u v).centre_herm n) _).symm)
  have hd := (StripField.first (ratio_differentiable R hc)).mul_scalar
    (StripField.second (ratio_differentiable S hc))
  let D : StripKernel (fun u v => ratio R hc u * ratio S hc v) :=
    ⟨fun w z => ratio R hc w * ratio S hc z,fun _ _ => rfl,hd.left,hd.right,hd.continuous⟩
  obtain ⟨P,hP⟩ := divide K D (fun w hw z hz => mul_ne_zero (ratio_ne R hr hc hw)
    (ratio_ne S hs hc hz)) (fun _ _ => rfl)
  exact ⟨P,fun w hw z hz => by rw [hP]; exact (hK w hw z hz).div_const _⟩

end
end Kpz.ThermalPressure.Kernel
