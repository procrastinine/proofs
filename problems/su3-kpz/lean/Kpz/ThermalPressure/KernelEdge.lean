import Kpz.ThermalPressure.KernelNatural
import Kpz.ThermalPressure.KernelMetric
import Kpz.ThermalDefect.RectangleBeam

/-!
# A pair of rows at the fusion point

At rapidities that differ by `i`, the product of two equal rows splits
into a product of two rows of the neighbouring lengths and one of the
neighbouring heights. The split holds for the normalized traces of every
polynomial in the gate, its inverse and its derivatives. It therefore
passes to the expectations at a cut of a finite interval, for the
partition ratio and for two local observables alike.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff

namespace Kpz.ThermalPressure.Kernel

section Gates
variable {d : ℕ} {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- A gate, its inverse and the first derivatives of its rate. -/
def gateJets (m : ℕ) (G : Term ι d) (F : ℝ → Term ι d) : Option (Option (Fin m)) → Term ι d
  | none => G
  | some none => Ring.inverse G
  | some (some j) => ThermalDefect.inputs m F j

lemma inverse_mem {P : ℝ → Term ι d} {R : ℝ → Term κ d} {S : ℝ → Term μ d} {A : Term ι d}
    {D : Term κ d} {H : Term μ d} (h : (A,D,H) ∈ testAlgebra P R S) (ha : IsUnit A)
    (hd : IsUnit D) (hh : IsUnit H) :
    (Ring.inverse A,Ring.inverse D,Ring.inverse H) ∈ testAlgebra P R S := by
  refine solve_left h (Prod.isUnit_iff.mpr ⟨ha,Prod.isUnit_iff.mpr ⟨hd,hh⟩⟩) ?_
  have he : (A,D,H) * (Ring.inverse A,Ring.inverse D,Ring.inverse H) = 1 := by
    rw [Prod.mk_mul_mk,Prod.mk_mul_mk,Ring.mul_inverse_cancel _ ha,Ring.mul_inverse_cancel _ hd,
      Ring.mul_inverse_cancel _ hh]
    rfl
  rw [he]
  exact Subalgebra.one_mem _

/-- The traces of a gate with its inverse and its derivatives split when those of the gates
at all shifts do. -/
theorem gates_split {M W T : Beam d} {P : ℝ → Term M.Aux d} {R : ℝ → Term W.Aux d}
    {S : ℝ → Term T.Aux d} {p u : ℝ} (hs : TraceSplit P R S p)
    (h : ∀ t, t ≠ u → ∃ a, HasRateAt P M.F a t ∧ HasRateAt R W.F a t ∧ HasRateAt S T.F a t)
    (hu : u ≠ 0) (m : ℕ) :
    TraceSplit (gateJets m (P 0) M.F) (gateJets m (R 0) W.F) (gateJets m (S 0) T.F) p := by
  obtain ⟨a,hp,hr,ht⟩ := h 0 hu.symm
  refine hs.apply fun j => ?_
  rcases j with _ | _ | j
  · exact test_sample P R S 0
  · exact inverse_mem (test_sample P R S 0) hp.unit hr.unit ht.unit
  · exact jets_mem M.smooth W.smooth T.smooth
      (rates_everywhere M.smooth W.smooth T.smooth h) _ _

end Gates

section Cells
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows}

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

section Jets
open scoped Matrix.Norms.Operator

/-- The three matrices of a cell as functions of those of a site. -/
def cellTest (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows) (hc : width c ≤ m) :
    Part → TraceTest (Option (Option (Fin m))) d (Fin (d^m))
  | .gate => {
      eval := fun A => blockGate m (A none)
      continuous := fun ι _ _ => (encodeRegister ι d m).toLinearMap.toContinuousLinearMap.continuous.comp
        ((continuous_run (lI m)).comp (continuous_apply _))
      natural := fun h => (wire_run (h _) _).encode }
  | .back => {
      eval := fun {ι} _ _ A => encodeRegister ι d m (run (lI m).reverse (A (some none)))
      continuous := fun ι _ _ => (encodeRegister ι d m).toLinearMap.toContinuousLinearMap.continuous.comp
        ((continuous_run (lI m).reverse).comp (continuous_apply _))
      natural := fun h => (wire_run (h _) _).encode }
  | .input => {
      eval := fun {ι} _ _ A => registerMap ι Q m c fun j => A (some (some j))
      continuous := fun ι _ _ => (registerMap ι Q m c).toContinuousLinearMap.continuous.comp
        (continuous_pi fun _ => continuous_apply _)
      natural := fun h => Wire.response_map
        (Wire.polynomial fun j => h (some (some j))) Q (polynomial_smooth _) (polynomial_smooth _) hc }

lemma cell_parts (hc : width c ≤ m) {A : Term ι d} (ha : IsUnit A) {F : ℝ → Term ι d}
    (hf : Smooth F) (j : Part) : (cellTest Q m c hc j).eval (gateJets m A F) =
      match j with
      | .gate => blockGate m A
      | .back => Ring.inverse (blockGate m A)
      | .input => response Q m F c := by
  cases j with
  | gate => rfl
  | back => exact (block_inverse ha).symm
  | input => exact registerMap_inputs Q hf hc

end Jets

/-- The expectation at the cut for a gate and an entering term. -/
def cutValue (η : Bond (d^m)) (r : ℕ) (o : Option (Loc (d^m) × Loc (d^m))) (n : ℕ)
    (Z X : Term ι (d^m)) : ℂ :=
  raw η 1 (energy η Z (Ring.inverse Z) (exitTerm Z X) n) (near η r o Z (Ring.inverse Z) n)

section Invariance
variable {k : ℕ} [NeZero k] {η : Bond k} {r : ℕ} {o : Option (Loc k × Loc k)} {n : ℕ}

omit [NeZero k] in
lemma run_smul (z : ℂ) (l : List (Fin n)) (X : Term ι k) :
    run l (z • X) = z^l.length • run l X := by
  induction l with
  | nil => simp [run]
  | cons i l ih =>
    rw [run_cons,run_cons,ih,map_smul,smul_mul_smul_comm,List.length_cons,pow_succ']

omit [NeZero k] in
lemma inverse_smul {z : ℂ} (hz : z ≠ 0) {Z : Term ι k} (hu : IsUnit Z) :
    Ring.inverse (z • Z) = z⁻¹ • Ring.inverse Z := by
  have h : (z • Z) * (z⁻¹ • Ring.inverse Z) = 1 := by
    rw [smul_mul_smul_comm,mul_inv_cancel₀ hz,one_smul,Ring.mul_inverse_cancel _ hu]
  have hi : IsUnit (z • Z) := isUnit_iff_exists_inv.mpr ⟨_,h⟩
  calc
    _ = Ring.inverse (z • Z) * ((z • Z) * (z⁻¹ • Ring.inverse Z)) := by rw [h,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ hi,Matrix.one_mul]

/-- A scalar factor of the gate is not seen at the cut. -/
lemma scaled_energy {z : ℂ} (hz : z ≠ 0) (Z S X : Term ι k) :
    energy η (z • Z) (z⁻¹ • S) ((z • Z) * X * (z⁻¹ • S)) n = energy η Z S (Z * X * S) n := by
  have h₁ : (z • Z) * X * (z⁻¹ • S) = Z * X * S := by
    rw [Matrix.smul_mul,smul_mul_smul_comm,mul_inv_cancel₀ hz,one_smul]
  have h₂ : thA (centreSite n) (z • Z) * bridgeBond η ι n * thA (centreSite n) (z⁻¹ • S) =
      thA (centreSite n) Z * bridgeBond η ι n * thA (centreSite n) S := by
    rw [map_smul,map_smul,Matrix.smul_mul,smul_mul_smul_comm,mul_inv_cancel₀ hz,one_smul]
  rw [energy,energy,defect,defect,h₁,h₂]

lemma scaled_near {z : ℂ} (hz : z ≠ 0) (Z S : Term ι k) :
    near η r o (z • Z) (z⁻¹ • S) n = near η r o Z S n := by
  cases o with
  | none => rfl
  | some o =>
    have hc (a : ℕ) : z^a * (z⁻¹)^a = 1 := by rw [← mul_pow,mul_inv_cancel₀ hz,one_pow]
    simp only [near,carried,run_smul,List.length_reverse,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      hc,one_smul]
    rw [mul_comm,hc,one_smul]

end Invariance

variable [Nonempty ι] [Nonempty κ] [Nonempty μ]

open scoped Matrix.Norms.Operator in
theorem cells_split (hc : width c ≤ m) {A : Term ι d} {B : Term κ d} {C : Term μ d}
    (ha : IsUnit A) (hb : IsUnit B) (hc' : IsUnit C) {F : ℝ → Term ι d} {H : ℝ → Term κ d}
    {K : ℝ → Term μ d} (hf : Smooth F) (hh : Smooth H) (hk : Smooth K) {p : ℝ}
    (h : TraceSplit (gateJets m A F) (gateJets m B H) (gateJets m C K) p)
    (η : Bond (d^m)) (r : ℕ) (o : Option (Loc (d^m) × Loc (d^m))) (n : ℕ) :
    cutValue η r o n (blockGate m A) (response Q m F c) =
      p * cutValue η r o n (blockGate m B) (response Q m H c) +
      (1-(p:ℂ)) * cutValue η r o n (blockGate m C) (response Q m K c) := by
  have he := raw_split (η:=η) (r:=r) (h.substitute (cellTest Q m c hc)) o n
  have h₁ := cell_parts (Q:=Q) (c:=c) hc ha hf
  have h₂ := cell_parts (Q:=Q) (c:=c) hc hb hh
  have h₃ := cell_parts (Q:=Q) (c:=c) hc hc' hk
  simp only [h₁,h₂,h₃] at he
  exact he

omit [NeZero m] [Nonempty ι] in
lemma cut_scaled {η : Bond (d^m)} {r n : ℕ} {o : Option (Loc (d^m) × Loc (d^m))} {z : ℂ}
    (hz : z ≠ 0) {Z : Term ι (d^m)} (hu : IsUnit Z) (X : Term ι (d^m)) :
    cutValue η r o n (z • Z) X = cutValue η r o n Z X := by
  rw [cutValue,cutValue,exitTerm,exitTerm,inverse_smul hz hu,scaled_energy hz,scaled_near hz]

omit [NeZero m] [Nonempty ι] in
omit [NeZero d] in
lemma block_smul (z : ℂ) (Z : Term ι d) : blockGate m (z • Z) = z^m • blockGate m Z := by
  rw [blockGate,blockGate,← map_smul]
  refine congrArg _ ((run_smul z (lI m) Z).trans ?_)
  rw [length_lI]
  rfl

omit [NeZero m] [Nonempty ι] in
/-- A constant entering term multiplies the expectation by its exponential. -/
lemma cut_shift {η : Bond (d^m)} {r n : ℕ} {o : Option (Loc (d^m) × Loc (d^m))}
    {Z : Term ι (d^m)} (hu : IsUnit Z) (X : Term ι (d^m)) (s : ℂ) :
    cutValue η r o n Z (X + s • 1) = Complex.exp (-s) * cutValue η r o n Z X := by
  have h₁ : exitTerm Z (X + s • 1) = exitTerm Z X + s • 1 := by
    rw [exitTerm,exitTerm,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Ring.mul_inverse_cancel _ hu]
  have h₂ : energy η Z (Ring.inverse Z) (exitTerm Z X + s • 1) n =
      energy η Z (Ring.inverse Z) (exitTerm Z X) n - (-s) • 1 := by
    rw [energy,energy,defect,defect,map_add,map_smul,map_one,neg_smul,sub_neg_eq_add]
    abel
  rw [cutValue,cutValue,h₁,h₂,raw,raw,Periodic.scalar_weight,Matrix.smul_mul,trace_smul,
    smul_eq_mul,mul_div_assoc]

lemma offset_value {η : Bond (d^m)} {r n : ℕ} {o : Option (Loc (d^m) × Loc (d^m))} (M : Beam d)
    {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hc : width c ≤ m) {Z : Term M.Aux (d^m)}
    (hu : IsUnit Z) :
    cutValue (ι:=M.Aux) η r o n Z (ThermalDefect.response Q m (M.offset a ha).F c) =
      Complex.exp (-shiftMean c a) * cutValue η r o n Z (ThermalDefect.response Q m M.F c) := by
  have h : ThermalDefect.response (ι:=M.Aux) Q m (M.offset a ha).F c =
      ThermalDefect.response Q m M.F c + shiftMean c a • 1 :=
    (response_add Q m c M.smooth (scalar_smooth _ _ ha)).trans
      (congrArg _ (scalar_response _ Q ha hc))
  rw [h,cut_shift hu]

/-- The split of the traces of three gates, taken to the cut. -/
theorem beams_split {M W T : Beam d} {P : ℝ → Term M.Aux d} {R : ℝ → Term W.Aux d}
    {S : ℝ → Term T.Aux d} {p u : ℝ} (hs : TraceSplit P R S p)
    (h : ∀ t, t ≠ u → ∃ a, HasRateAt P M.F a t ∧ HasRateAt R W.F a t ∧ HasRateAt S T.F a t)
    (hu : u ≠ 0) (hc : width c ≤ m) (η : Bond (d^m)) (r : ℕ)
    (o : Option (Loc (d^m) × Loc (d^m))) (n : ℕ) :
    cutValue η r o n (blockGate m (P 0)) (response Q m M.F c) =
      p * cutValue η r o n (blockGate m (R 0)) (response Q m W.F c) +
      (1-(p:ℂ)) * cutValue η r o n (blockGate m (S 0)) (response Q m T.F c) := by
  obtain ⟨_,hp,hr,ht⟩ := h 0 hu.symm
  exact cells_split hc hp.unit hr.unit ht.unit M.smooth W.smooth T.smooth
    (gates_split hs h hu m) η r o n

end Cells

section Pairs
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows} (R S : SpectralRow Q)

/-- The expectation of an observable at the cut below two rows. -/
def pairValue (c : Flows) (η : Bond (d^m)) (r : ℕ) (o : Option (Loc (d^m) × Loc (d^m))) (n : ℕ)
    (a b : ℂ) : ℂ :=
  raw η 1 ((pairField R S m c).energy η n a b)
    (near η r o ((pairField R S m c).R a b) ((pairField R S m c).S a b) n)

variable {R S}

lemma value_pair {a b : ℂ} (ha : IsUnit (R.U a)) (hb : IsUnit (S.U b)) (η : Bond (d^m)) (r : ℕ)
    (o : Option (Loc (d^m) × Loc (d^m))) (n : ℕ) :
    cutValue η r o n (blockGate m (ordered R.U S.U a b))
      (incoming (entrance Q m R.U c a) (blockGate m (S.U b)) (entrance Q m S.U c b)) =
      pairValue R S c η r o n a b := by
  have ha' := block_unit m ha
  have hb' := block_unit m hb
  have h₁ : blockGate m (ordered R.U S.U a b) =
      gA S.Aux (blockGate m (R.U a)) * gB R.Aux (blockGate m (S.U b)) := block_split m _ _
  have h₂ : Ring.inverse (gA S.Aux (blockGate m (R.U a)) * gB R.Aux (blockGate m (S.U b))) =
      gB R.Aux (Ring.inverse (blockGate m (S.U b))) *
        gA S.Aux (Ring.inverse (blockGate m (R.U a))) := by
    have hp : (gA S.Aux (blockGate m (R.U a)) * gB R.Aux (blockGate m (S.U b))) *
        (gB R.Aux (Ring.inverse (blockGate m (S.U b))) *
          gA S.Aux (Ring.inverse (blockGate m (R.U a)))) = 1 := by
      calc
        _ = gA S.Aux (blockGate m (R.U a)) * gB R.Aux (blockGate m (S.U b) *
            Ring.inverse (blockGate m (S.U b))) * gA S.Aux (Ring.inverse (blockGate m (R.U a))) := by
          rw [map_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Ring.mul_inverse_cancel _ hb',map_one,Matrix.mul_one,← map_mul,
          Ring.mul_inverse_cancel _ ha',map_one]
    have hi := isUnit_iff_exists_inv.mpr ⟨_,hp⟩
    rw [← Matrix.one_mul (gB R.Aux (Ring.inverse _) * _),← Ring.inverse_mul_cancel _ hi,
      Matrix.mul_assoc,hp,Matrix.mul_one]
  rw [cutValue,h₁,exitTerm,h₂,← leaving_eq hb']
  rfl

/-- Two rows in the closed strip, given by a multiple of the product of their gates. -/
lemma pair_value {z : ℂ} (hz : z ≠ 0) (hc : width c ≤ m) {a b : ℂ} (ha : Strip.inside a)
    (hb : Strip.inside b) (η : Bond (d^m)) (r : ℕ) (o : Option (Loc (d^m) × Loc (d^m))) (n : ℕ) :
    cutValue η r o n (blockGate m (z • ordered R.U S.U a b))
      (response Q m ((R.atPoint a ha).follow S b hb).F c) = pairValue R S c η r o n a b := by
  have ha' := R.gate.unit a ha
  have hb' := S.gate.unit b hb
  have hu : IsUnit (blockGate m (ordered R.U S.U a b)) := block_unit m (by
    exact (ha'.map (gA S.Aux)).mul (hb'.map (gB R.Aux)))
  rw [block_smul,cut_scaled (pow_ne_zero m hz) hu]
  refine Eq.trans ?_ (value_pair ha' hb' η r o n)
  exact congrArg _ (S.gate.complex_product (R.atPoint a ha).smooth hc hb)

end Pairs

section Physical
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
variable {k d N m : ℕ} [NeZero k] [NeZero d] [NeZero m] {G : LieAlg N}
  {V : LaxFamily.Rep G (Fin d)} {Q : RationalSquare V} {c : Flows} {site : RowIndex k}
  {D : PhysicalFamily Q site} {T : AtomTable}

/-- The constant by which the entering term of the vertical pair is shifted. -/
def edgeShift (site : RowIndex k) (c : Flows) (i : RowIndex k) (u : ℝ) : ℂ :=
  shiftMean c (Slots.offset (site.1.val+1) (site.2+1) i.1.val i.2 u)

/-- At the fusion point the expectation below two equal rows is a combination of the
expectations below the rows of the neighbouring heights and of the neighbouring lengths. -/
theorem edge_split (h : D.spectrum T) (hc : width c ≤ m) (i : RowIndex k) {u : ℝ} (hu : u ≠ 0)
    (η : Bond (d^m)) (r : ℕ) (o : Option (Loc (d^m) × Loc (d^m))) (n : ℕ) :
    pairValue (D.rows i) (D.rows i) c η r o n (u+tip) (u-tip) =
      base i * (Complex.exp (-edgeShift site c i u) *
        pairValue (D.row (i.1.val+2) (i.2+1)) (D.row i.1.val (i.2+1)) c η r o n u u) +
      (1-(base i:ℂ)) *
        pairValue (D.row (i.1.val+1) (i.2+2)) (D.row (i.1.val+1) i.2) c η r o n u u := by
  have hz : (u:ℂ).re ≠ 0 := hu
  have ht : ((u:ℂ)+tip).re ≠ 0 := by simpa [tip] using hu
  have hb : ((u:ℂ)-tip).re ≠ 0 := by simpa [tip] using hu
  have ho : (u:ℂ) - ((0:ℝ):ℂ) = u := by rw [Complex.ofReal_zero,sub_zero]
  have he := beams_split (Q:=Q) (M:=(D.rows i).edge u) (W:=D.verticalBeam i u)
    (T:=D.horizontalBeam i u) (TraceSplit.displaced (D.decomposition i) u)
    (fun _ ht => h.rates i u ht) hu hc η r o n
  have h₁ : displaced (D.same i) u 0 = _ := (congrArg (D.same i) ho).trans
    ((D.restriction _ _ (Cell.height_lt i.1).le).edge hz)
  have h₂ : displaced (D.verticalPair i) u 0 = _ := (congrArg (D.verticalPair i) ho).trans
    ((D.restriction _ _ (Cell.height_lt i.1)).centre
      (D.restriction _ _ (Nat.le_trans (Nat.le_succ _) (Cell.height_lt i.1).le)) hz)
  have h₃ : displaced (D.horizontalPair i) u 0 = _ := (congrArg (D.horizontalPair i) ho).trans
    ((D.restriction _ _ (Cell.height_lt i.1).le).centre
      (D.restriction _ _ (Cell.height_lt i.1).le) hz)
  have hn {a s b m : ℕ} {z : ℂ} (hz : z.re ≠ 0) : topPolynomial a s b m z ≠ 0 :=
    topPolynomial_regular hz
  have e₁ {z : ℂ} (hw : z ≠ 0) := pair_value (Q:=Q) (R:=D.rows i) (S:=D.rows i) hw hc
    (inside_top u) (inside_bottom u) η r o n
  have e₂ {z : ℂ} (hw : z ≠ 0) := pair_value (Q:=Q) (R:=D.row (i.1.val+2) (i.2+1))
    (S:=D.row i.1.val (i.2+1)) hw hc (real_inside u) (real_inside u) η r o n
  have e₃ {z : ℂ} (hw : z ≠ 0) := pair_value (Q:=Q) (R:=D.row (i.1.val+1) (i.2+2))
    (S:=D.row (i.1.val+1) i.2) hw hc (real_inside u) (real_inside u) η r o n
  have hu₂ : IsUnit (blockGate m (displaced (D.verticalPair i) u 0)) := by
    obtain ⟨_,_,hr,_⟩ := h.rates i u hu.symm
    exact block_unit m hr.unit
  have e₄ := offset_value (Q:=Q) (o:=o) (r:=r) (n:=n) (η:=η)
    (PhysicalFamily.productBeam (D.row (i.1.val+2) (i.2+1)) (D.row i.1.val (i.2+1)) u)
    (Slots.offset_smooth (site.1.val+1) (site.2+1) i.1.val i.2 u) hc hu₂
  have f₁ := (congrArg (fun Z => cutValue η r o n (blockGate m Z)
    (ThermalDefect.response Q m ((D.rows i).edge u).F c)) h₁).trans
    (e₁ (mul_ne_zero (hn ht) (hn hb)))
  have f₂ := (congrArg (fun Z => cutValue η r o n (blockGate m Z)
    (ThermalDefect.response Q m (PhysicalFamily.productBeam (D.row (i.1.val+2) (i.2+1))
      (D.row i.1.val (i.2+1)) u).F c)) h₂).trans (e₂ (mul_ne_zero (hn hz) (hn hz)))
  have f₃ := (congrArg (fun Z => cutValue η r o n (blockGate m Z)
    (ThermalDefect.response Q m (D.horizontalBeam i u).F c)) h₃).trans
    (e₃ (mul_ne_zero (hn hz) (hn hz)))
  have f₄ := e₄.trans (congrArg (fun z => Complex.exp (-edgeShift site c i u) * z) f₂)
  exact f₁.symm.trans (he.trans (congrArg₂ (fun x y => (base i:ℂ) * x + (1-(base i:ℂ)) * y) f₄ f₃))

end Physical

end Kpz.ThermalPressure.Kernel
