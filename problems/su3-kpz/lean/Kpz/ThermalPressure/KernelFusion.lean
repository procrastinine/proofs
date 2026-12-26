import Kpz.ThermalPressure.KernelEdge
import Kpz.ThermalPressure.KernelContinue

/-!
# The rows at the fusion point

The product of two equal rows, read at two rapidities whose difference
approaches `i`, converges to a convex combination of two products of
commuting rows: those of the two neighbouring heights and those of the
two neighbouring lengths. The weights are the partition ratios. A row on
the boundary of the table of rectangles is the identity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Free
variable {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {η : Bond d}
  {β : ℝ}

/-- A gate equal to the identity acts trivially. -/
theorem compresses_free {Z : Gate α d} (hz : Z.R = 1) (T : Train η Z) (G : GibbsLimit η β) :
    T.Compresses G (ContinuousLinearMap.id ℂ G.form.H) := by
  refine ⟨fun _ => rfl,fun v w => ?_⟩
  refine (T.centre_left G v w).congr' (Eventually.of_forall fun n => ?_)
  have hu : Z.Ug (r:=edges n+1) = 1 := List.prod_eq_one fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [Gate.Rg,hz]
    exact map_one _
  have he : physicalRight Z v n = physicalLeft Z v n := by
    have hr := physical_incoming Z v n
    rw [fullSweep,hu,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at hr
    rw [physicalLeft,← hr,turnBy_restore (Gate.Uk_unitary _ _).2]
  dsimp only
  rw [he]

end Free

section Values
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {R S : SpectralRow Q} {c : Flows} {hc : width c + 1 ≤ m}
  {g : GibbsLimit (Q.cellEnergy hc) 1} {U W : g.form.H →L[ℂ] g.form.H} {r : ℕ}
  {o : Option (Loc (d^m) × Loc (d^m))}

lemma compresses_trivial (h : R.U = fun _ => 1) (g : GibbsLimit (Q.cellEnergy hc) 1) (u : ℝ) :
    (rowTrain R hc u).Compresses g (ContinuousLinearMap.id ℂ g.form.H) := by
  refine compresses_free ?_ _ g
  change blockGate m (R.U u) = 1
  rw [h]
  exact (congrArg (encodeRegister _ d m) (List.prod_eq_one fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact map_one _)).trans (map_one _)

/-- The matrix element of an operator between two local vectors, or the constant one. -/
def element' (g : GibbsLimit (Q.cellEnergy hc) 1) (o : Option (Loc (d^m) × Loc (d^m)))
    (U : g.form.H →L[ℂ] g.form.H) : ℂ :=
  match o with
  | none => 1
  | some (x,y) => ⟪g.form.embed x,U (g.form.embed y)⟫_ℂ

/-- Both observables are supported on `2r+1` cells. -/
def Fits (r : ℕ) (o : Option (Loc (d^m) × Loc (d^m))) : Prop :=
  match o with
  | none => True
  | some (x,y) => Supported x r ∧ Supported y r

omit [NeZero m] in
lemma fits_exists (o : Option (Loc (d^m) × Loc (d^m))) : ∃ r, Fits r o := by
  cases o with
  | none => exact ⟨0,trivial⟩
  | some o => exact common_support o.1 o.2

/-- The expectation below two rows at real rapidities. -/
lemma pair_real {u v : ℝ} (hu : (rowTrain R hc u).Compresses g U)
    (hw : (rowTrain S hc v).Compresses g W) (ho : Fits r o) :
    Tendsto (fun n => pairValue R S c (Q.cellEnergy hc) r o n u v) atTop
      (𝓝 (element' g o (W ∘L U) * (ratio R hc u * ratio S hc v))) := by
  cases o with
  | none =>
    simp only [element',one_mul]
    exact pair_ratio R S hc u v
  | some o =>
    refine ((pair_carried hu hw ho.1 ho.2).mul (pair_ratio R S hc u v)).congr fun n => ?_
    rw [pairValue,← pair_energy]
    exact (raw_gibbs _ _ ((pairTrain R S hc u v).centre_herm n) _).symm

/-- The expectation below two rows inside the strip. -/
lemma pair_inner {w z : ℂ} {L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ}
    (h : Metric R S w z L D) (hr : Reflective R) (hs : Reflective S)
    (hP : (h.train hc).Compresses g U) (hw : w ∈ strip) (hz : z ∈ strip) (ho : Fits r o) :
    Tendsto (fun n => pairValue R S c (Q.cellEnergy hc) r o n w z) atTop
      (𝓝 (element' g o U * (ratio R hc w * ratio S hc z))) := by
  cases o with
  | none =>
    have hn := mul_ne_zero (ratio_ne R hr hc hw) (ratio_ne S hs hc hz)
    refine ((pair_mass hr hs hc hw hz).mul_const (ratio R hc w * ratio S hc z)).congr fun n => ?_
    exact div_mul_cancel₀ _ hn
  | some o => exact h.inner_value hr hs hc hP hw hz ho.1 ho.2

end Values

section Edge
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
variable {k d N m : ℕ} [NeZero k] [NeZero d] [NeZero m] {G : LieAlg N}
  {V : LaxFamily.Rep G (Fin d)} {Q : RationalSquare V} {c : Flows} {site : RowIndex k}
  {D : PhysicalFamily Q site} {T : AtomTable} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit (Q.cellEnergy hc) 1} {r : ℕ} {o : Option (Loc (d^m) × Loc (d^m))}

variable (D hc) in
/-- The unnormalized weight of the pair of neighbouring heights. -/
def verticalMass (i : RowIndex k) (u : ℝ) : ℂ :=
  base i * (Complex.exp (-edgeShift site c i u) *
    (ratio (D.row (i.1.val+2) (i.2+1)) hc u * ratio (D.row i.1.val (i.2+1)) hc u))

variable (D hc) in
/-- The unnormalized weight of the pair of neighbouring lengths. -/
def horizontalMass (i : RowIndex k) (u : ℝ) : ℂ :=
  (1-(base i:ℂ)) *
    (ratio (D.row (i.1.val+1) (i.2+2)) hc u * ratio (D.row (i.1.val+1) i.2) hc u)

/-- Below two equal rows at the fusion point the expectation is a combination of the
expectations below the neighbouring pairs, in infinite volume. -/
theorem edge_limit (h : D.spectrum T) {O : ℕ → ℕ → ℝ → g.form.H →L[ℂ] g.form.H}
    (hO : ∀ a s u, (rowTrain (D.row a s) hc u).Compresses g (O a s u)) (i : RowIndex k) {u : ℝ}
    (hu : u ≠ 0) (ho : Fits r o) :
    Tendsto (fun n => pairValue (D.rows i) (D.rows i) c (Q.cellEnergy hc) r o n (u+tip) (u-tip))
      atTop (𝓝 (element' g o (O i.1.val (i.2+1) u ∘L O (i.1.val+2) (i.2+1) u) *
          verticalMass D hc i u +
        element' g o (O (i.1.val+1) i.2 u ∘L O (i.1.val+1) (i.2+2) u) *
          horizontalMass D hc i u)) := by
  have hv := pair_real (hO (i.1.val+2) (i.2+1) u) (hO i.1.val (i.2+1) u) ho
  have hh := pair_real (hO (i.1.val+1) (i.2+2) u) (hO (i.1.val+1) i.2 u) ho
  have ht := ((hv.const_mul (Complex.exp (-edgeShift site c i u))).const_mul (base i:ℂ)).add
    (hh.const_mul (1-(base i:ℂ)))
  have he : (base i:ℂ) * (Complex.exp (-edgeShift site c i u) *
      (element' g o (O i.1.val (i.2+1) u ∘L O (i.1.val+2) (i.2+1) u) *
        (ratio (D.row (i.1.val+2) (i.2+1)) hc u * ratio (D.row i.1.val (i.2+1)) hc u))) +
      (1-(base i:ℂ)) * (element' g o (O (i.1.val+1) i.2 u ∘L O (i.1.val+1) (i.2+2) u) *
        (ratio (D.row (i.1.val+1) (i.2+2)) hc u * ratio (D.row (i.1.val+1) i.2) hc u)) =
      element' g o (O i.1.val (i.2+1) u ∘L O (i.1.val+2) (i.2+1) u) * verticalMass D hc i u +
        element' g o (O (i.1.val+1) i.2 u ∘L O (i.1.val+1) (i.2+2) u) * horizontalMass D hc i u := by
    rw [verticalMass,horizontalMass]; ring
  rw [he] at ht
  exact ht.congr fun n => (edge_split h (Nat.le_of_succ_le hc) i hu _ r o n).symm

end Edge

section Wide
variable {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {η : Bond d}

lemma Observables.near {F B : ℂ → ℂ → Term α d} (hf : StripField F) (hb : StripField B) (r : ℕ)
    (o : Option (Loc d × Loc d)) :
    Observables (fun n w z => Kernel.near η r o (F w z) (B w z) n) := by
  cases o with
  | none => exact ⟨fun _ => StripField.const _,fun _ _ _ _ =>
      ⟨_,univ_mem,_,univ_mem,1,fun _ _ _ _ _ => norm_one.le⟩⟩
  | some o => exact Observables.carried η 1 hf hb o.1 o.2

variable {k N m : ℕ} [NeZero k] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin k)}
  {Q : RationalSquare V} {R : SpectralRow Q} {c : Flows} {hc : width c + 1 ≤ m}
  {g : GibbsLimit (Q.cellEnergy hc) 1} {M : ℝ} {T : ℝ → g.form.H →L[ℂ] g.form.H}

/-- The expectation below two equal rows, continued beyond the strip of one row. -/
theorem wide_pair (h : Extended R.U M) (hm : ∀ u, Moves g (cellGate (rowGate R u) m) (T u))
    (hT : ∀ u, (rowTrain R hc u).Compresses g (T u)) {r : ℕ}
    {o : Option (Loc (k^m) × Loc (k^m))} (ho : Fits r o) :
    ∃ K : StripKernel (fun a b => element' g o (T (3/2*b) ∘L T (3/2*a)) *
        (ratio R hc (3/2*a : ℝ) * ratio R hc (3/2*b : ℝ))),
      ∀ w ∈ strip, ∀ z ∈ strip, Tendsto (fun n => pairValue R R c (Q.cellEnergy hc) r o n
        (((3/2:ℝ):ℂ)*w) (((3/2:ℝ):ℂ)*z)) atTop (𝓝 (K.K w z)) := by
  let A := (rowStrand R h T hm .first).join (rowStrand R h T hm .second)
  let s : ℂ := ((3/2:ℝ):ℂ)
  have hR (w z : ℂ) : A.field.R w z = (pairField R R m c).R (s*w) (s*z) := rfl
  have hS (w z : ℂ) : A.field.S w z = (pairField R R m c).S (s*w) (s*z) := rfl
  have hY (w z : ℂ) : A.field.Y w z = (pairField R R m c).Y (s*w) (s*z) := rfl
  have hE (n : ℕ) (w z : ℂ) : A.field.energy (Q.cellEnergy hc) n w z =
      (pairField R R m c).energy (Q.cellEnergy hc) n (s*w) (s*z) := by
    rw [CutField.energy,CutField.energy,hR,hS,hY]; rfl
  have hV (n : ℕ) (w z : ℂ) : raw (Q.cellEnergy hc) 1 (A.field.energy (Q.cellEnergy hc) n w z)
      (near (Q.cellEnergy hc) r o (A.field.R w z) (A.field.S w z) n) =
      pairValue R R c (Q.cellEnergy hc) r o n (s*w) (s*z) := by
    rw [hE,hR,hS]; rfl
  have hA := Observables.near (η:=Q.cellEnergy hc) A.field.gate A.field.inverse r o
  obtain ⟨K,hK⟩ := A.field.kernel (Q.cellEnergy hc) 1 hA
    (f:=fun a b => element' g o (T (3/2*b) ∘L T (3/2*a)) *
        (ratio R hc (3/2*a : ℝ) * ratio R hc (3/2*b : ℝ))) fun a b => by
      have ht := pair_real (hT (3/2*a)) (hT (3/2*b)) ho
      refine ht.congr fun n => ?_
      rw [hV,Complex.ofReal_mul,Complex.ofReal_mul]
  refine ⟨K,fun w hw z hz => ?_⟩
  refine (hK w hw z hz).congr fun n => ?_
  exact hV n w z

/-- The bound on the cut data of two stretched rows. -/
def pairSize (Q : RationalSquare V) (m : ℕ) [NeZero m] (c : Flows) (M : ℝ) (η : Bond (k^m)) :
    ℝ :=
  (cellCost Q m c M + M^m * cellCost Q m c M * M^m) + (M^m*M^m)*‖η.h‖*(M^m*M^m) + ‖η.h‖

/-- The partition ratio of two stretched rows is bounded uniformly in the row. -/
lemma wide_mass (h : Extended R.U M) (hm : ∀ u, Moves g (cellGate (rowGate R u) m) (T u))
    {r : ℕ} {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) (n : ℕ) :
    ‖pairValue R R c (Q.cellEnergy hc) r none n (((3/2:ℝ):ℂ)*w) (((3/2:ℝ):ℂ)*z)‖ ≤
      2 * centrePrice (Q.cellEnergy hc) (-1) (pairSize Q m c M (Q.cellEnergy hc)) 2 := by
  let A := (rowStrand R h T hm .first).join (rowStrand R h T hm .second)
  have hs := (rowStrand_sized (R:=R) (h:=h) (T:=T) (hT:=hm) (p:=.first) (c:=c) (hc:=hc)).join
    (rowStrand_sized (R:=R) (h:=h) (T:=T) (hT:=hm) (p:=.second) (c:=c) (hc:=hc))
  have h₀ : 0 ≤ M^m*M^m := zero_le_one.trans hs.large
  have hsize : size (Q.cellEnergy hc) (A.field.R w z) (A.field.S w z) (A.field.Y w z) ≤
      pairSize Q m c M (Q.cellEnergy hc) := by
    refine add_le_add (add_le_add (hs.out w hw z hz) ?_) le_rfl
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hs.gate w hw z hz) (norm_nonneg _))
      (hs.inverse w hw z hz) (norm_nonneg _) (by positivity)
  have hE : A.field.energy (Q.cellEnergy hc) n w z =
      (pairField R R m c).energy (Q.cellEnergy hc) n (((3/2:ℝ):ℂ)*w) (((3/2:ℝ):ℂ)*z) := by
    rw [CutField.energy,CutField.energy]; rfl
  change ‖raw (Q.cellEnergy hc) 1 ((pairField R R m c).energy (Q.cellEnergy hc) n
    (((3/2:ℝ):ℂ)*w) (((3/2:ℝ):ℂ)*z)) 1‖ ≤ _
  rw [← hE]
  refine (raw_bound (Q.cellEnergy hc) 1 _ _ _ _ hsize).trans ?_
  exact mul_le_of_le_one_right (by unfold centrePrice; positivity) Strand.one_size

end Wide

section Table
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

variable (F) in
/-- The registers of the rows of a family of rectangles. -/
abbrev registers (i : RowIndex d) : RectangleModule (F.rows i).Aux d (i.1.val+1) (i.2+1) :=
  F.rep (i.1.val+1) (i.2+1) (Kernel.height_lt i).le

omit [NeZero d] in
/-- A row is determined by its gate. -/
lemma row_eq {N : ℕ} {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)} {Q : RationalSquare V}
    (R : SpectralRow Q) {U : ℂ → Term R.Aux d} (h : R.U = U) (hU : ProbeGate Q U) :
    R = { Aux := R.Aux, U := U, gate := hU } := by
  subst h
  rfl

lemma canonical_row (hF : Canonical hS D F) (i : RowIndex d) :
    F.rows i = rectangleRow hS D (registers F i) :=
  row_eq _ (hF (i.1.val+1) (i.2+1) (Kernel.height_lt i).le) _

variable (hS D hc g v F) in
/-- Rows whose registers are those of the family `F`. -/
abbrev FamilyRows := Rows hS D (registers F) hc g v

namespace Rows
variable (X : FamilyRows hS D F hc g v)

/-- The operator of the row of height `a` and length `s`. It is the identity on the boundary
of the table of rectangles. -/
def table (a s : ℕ) (u : ℝ) : g.form.H →L[ℂ] g.form.H :=
  if h : 1 ≤ a ∧ a < d ∧ 1 ≤ s then (X.cut (⟨a-1,by omega⟩,s-1) u).T
  else ContinuousLinearMap.id ℂ _

lemma table_inside (i : RowIndex d) (u : ℝ) :
    X.table (i.1.val+1) (i.2+1) u = (X.cut i u).T :=
  dite_eq_left (⟨by omega,Kernel.height_lt i,by omega⟩ : _ ∧ _ ∧ _)

lemma table_boundary {a s : ℕ} (h : a = 0 ∨ d ≤ a ∨ s = 0) (u : ℝ) :
    X.table a s u = ContinuousLinearMap.id ℂ _ := dite_eq_right (by omega)

lemma table_compresses (hF : Canonical hS D F) (a s : ℕ) (u : ℝ) :
    (rowTrain (F.row a s) hc u).Compresses g (X.table a s u) := by
  by_cases h : a = 0 ∨ d ≤ a ∨ s = 0
  · rw [X.table_boundary h]
    exact compresses_trivial (F.trivial a s h) g u
  obtain ⟨i,rfl,rfl⟩ : ∃ i : RowIndex d, a = i.1.val+1 ∧ s = i.2+1 :=
    ⟨(⟨a-1,by omega⟩,s-1),by simp; omega,by simp; omega⟩
  rw [table_inside]
  have ht := X.compresses i u
  rw [← canonical_row hF i] at ht
  exact ht

/-- The expectation below two equal rows, continued beyond the strip of one row. -/
theorem wide_kernel (i : RowIndex d) {r : ℕ} {o : Option (Loc (p^m) × Loc (p^m))}
    (ho : Fits r o) : ∃ K : StripKernel (fun a b =>
        element' g o ((X.cut i (3/2*b)).T ∘L (X.cut i (3/2*a)).T) *
          (rowRatio hS D (registers F) hc i (3/2*a : ℝ) *
            rowRatio hS D (registers F) hc i (3/2*b : ℝ))),
      ∀ w ∈ strip, ∀ z ∈ strip, Tendsto (fun n => pairValue (rectangleRow hS D (registers F i))
        (rectangleRow hS D (registers F i)) c ((square D hS (rank_bound site)).cellEnergy hc) r o n
        (((3/2:ℝ):ℂ)*w) (((3/2:ℝ):ℂ)*z)) atTop (𝓝 (K.K w z)) := by
  have h₁ := row_extended (hS:=hS) (D:=D) (ι:=fun j => (F.rows j).Aux) (i:=i) (registers F i)
  exact wide_pair (c:=c) h₁ (X.moves i) (X.compresses i) ho

end Rows
end Table

section Masses
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
variable {k d N m : ℕ} [NeZero k] [NeZero d] [NeZero m] {G : LieAlg N}
  {V : LaxFamily.Rep G (Fin d)} {Q : RationalSquare V} {c : Flows} {site : RowIndex k}
  {D : PhysicalFamily Q site} {hc : Periodic.width c + 1 ≤ m}

lemma ratio_positive (R : SpectralRow Q) (hc : width c + 1 ≤ m) (u : ℝ) :
    Positive (ratio R hc u) := by
  obtain ⟨h₁,h₂⟩ := limit_pos (Q.cellEnergy hc) 1 (input_herm R m hc u)
  exact ⟨_,h₁,Complex.ext rfl h₂⟩

omit [NeZero k] in
lemma edgeShift_star (Q : RationalSquare V) (hc : Periodic.width c + 1 ≤ m) (i : RowIndex k)
    (u : ℝ) : star (edgeShift site c i u) = edgeShift site c i u := by
  have hs : Skew (scalarInput Unit d (Slots.offset (site.1.val+1) (site.2+1) i.1.val i.2 u)) := by
    intro t
    have hr : star (Slots.offset (site.1.val+1) (site.2+1) i.1.val i.2 u t) =
        -Slots.offset (site.1.val+1) (site.2+1) i.1.val i.2 u t := by
      have h₁ := residue_real (site.1.val+1) (site.2+1) i.1.val i.2 (u-t)
      rw [Slots.offset,← Complex.ofReal_sub,star_mul',Complex.star_def,Complex.conj_I,
        Complex.conj_eq_iff_im.mpr h₁,neg_mul]
    rw [scalarInput,conjTranspose_smul,conjTranspose_one,hr,neg_smul]
  have h := hs.response Q (scalar_smooth _ _ (Slots.offset_smooth _ _ _ _ u)) (m:=m) (c:=c)
    (Nat.le_of_succ_le hc)
  rw [scalar_response _ Q (Slots.offset_smooth _ _ _ _ u) (Nat.le_of_succ_le hc),
    conjTranspose_smul,conjTranspose_one] at h
  have h₂ := congrFun (congrFun h ((),0)) ((),0)
  simpa [edgeShift] using h₂

omit [NeZero k] in
lemma vertical_positive (D : PhysicalFamily Q site) (hc : Periodic.width c + 1 ≤ m)
    (i : RowIndex k) (u : ℝ) : Positive (verticalMass D hc i u) := by
  have hs := Complex.conj_eq_iff_real.mp (edgeShift_star (site:=site) Q hc i u)
  obtain ⟨s,hs⟩ := hs
  refine Positive.mul ⟨_,(base_mem i).1,rfl⟩ (Positive.mul ⟨Real.exp (-s),Real.exp_pos _,?_⟩
    ((ratio_positive _ hc u).mul (ratio_positive _ hc u)))
  rw [hs]
  push_cast
  rfl

omit [NeZero k] in
lemma horizontal_positive (D : PhysicalFamily Q site) (hc : Periodic.width c + 1 ≤ m)
    (i : RowIndex k) (u : ℝ) : Positive (horizontalMass D hc i u) := by
  refine Positive.mul ⟨1-base i,sub_pos.mpr (base_mem i).2,by push_cast; rfl⟩
    ((ratio_positive _ hc u).mul (ratio_positive _ hc u))

variable (D hc) in
/-- The weight of the neighbouring heights at the fusion point. -/
def fusionWeight (i : RowIndex k) (u : ℝ) : ℂ :=
  verticalMass D hc i u / (verticalMass D hc i u + horizontalMass D hc i u)

omit [NeZero k] in
lemma mass_ne (i : RowIndex k) (u : ℝ) :
    verticalMass D hc i u + horizontalMass D hc i u ≠ 0 :=
  ((vertical_positive D hc i u).add (horizontal_positive D hc i u)).ne

end Masses

section Weak
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site} {T : AtomTable}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

namespace Rows
variable (X : FamilyRows hS D F hc g v)

/-- The combination of neighbouring rows that replaces a pair at the fusion point, applied to
the charge of a cell. -/
def fused (i : RowIndex d) (u : ℝ) : g.form.H :=
  fusionWeight F hc i u • X.table i.1.val (i.2+1) u (X.table (i.1.val+2) (i.2+1) u
      (cellCharge hS D hc g v)) +
    (1-fusionWeight F hc i u) • X.table (i.1.val+1) i.2 u (X.table (i.1.val+1) (i.2+2) u
      (cellCharge hS D hc g v))

lemma table_isometry (a s : ℕ) (u : ℝ) (y : g.form.H) : ‖X.table a s u y‖ = ‖y‖ := by
  unfold table
  split
  · exact (X.realizes _ u).isometry y
  · rfl

lemma fusionWeight_real (i : RowIndex d) (u : ℝ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ fusionWeight F hc i u = q := by
  obtain ⟨a,ha,hae⟩ := vertical_positive F hc i u
  obtain ⟨b,hb,hbe⟩ := horizontal_positive F hc i u
  refine ⟨a/(a+b),by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  rw [fusionWeight,hae,hbe]
  push_cast
  rfl

lemma fused_norm (i : RowIndex d) (u : ℝ) : ‖X.fused i u‖ ≤ ‖cellCharge hS D hc g v‖ := by
  obtain ⟨q,hq,hq',he⟩ := fusionWeight_real (F:=F) (hc:=hc) i u
  rw [fused,he]
  have h₁ : (1 - (q:ℂ)) = ((1-q:ℝ):ℂ) := by push_cast; ring
  rw [h₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hq,abs_of_pos (by linarith),X.table_isometry,X.table_isometry,X.table_isometry,
    X.table_isometry]
  linarith

lemma stretch_shrink (z : ℂ) : ((3/2:ℝ):ℂ) * shrink z = z := by
  rw [shrink,← mul_assoc,← Complex.ofReal_mul]
  norm_num

/-- Inside the strip the stretched kernel of the pair is the matrix element of the double row,
weighted by the two partition ratios. -/
lemma wide_inner (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) {r : ℕ}
    {o : Option (Loc (p^m) × Loc (p^m))} (ho : Fits r o) {f : ℝ → ℝ → ℂ} (K : StripKernel f)
    (hK : ∀ w ∈ Profile.Cut.strip, ∀ z ∈ Profile.Cut.strip, Tendsto (fun n => pairValue
      (rectangleRow hS D (registers F i)) (rectangleRow hS D (registers F i)) c
      ((square D hS (rank_bound site)).cellEnergy hc) r o n (((3/2:ℝ):ℂ)*w) (((3/2:ℝ):ℂ)*z))
      atTop (𝓝 (K.K w z))) {z : ℂ} (hz : z ∈ Profile.Cut.strip) :
    K.K (shrink z) (shrink (conj z)) = element' g o (Y.cut i z hz).T *
      (rowRatio hS D (registers F) hc i z * rowRatio hS D (registers F) hc i (conj z)) := by
  have hr := rectangle_reflective hS D (registers F i)
  have h₃ := hK _ (strip_shrink hz) _ (strip_shrink (strip_conj hz))
  rw [stretch_shrink,stretch_shrink] at h₃
  exact tendsto_nhds_unique h₃ (pair_inner (Y.metric i z hz) hr hr (Y.compresses i z hz) hz
    (strip_conj hz) ho)

/-- At the fusion point the stretched kernel of the pair is the combination of the
neighbouring pairs. -/
lemma wide_edge (hF : Canonical hS D F) (hT : F.spectrum T) (i : RowIndex d) {u : ℝ}
    (hu : u ≠ 0) {r : ℕ} {o : Option (Loc (p^m) × Loc (p^m))} (ho : Fits r o) {f : ℝ → ℝ → ℂ}
    (K : StripKernel f)
    (hK : ∀ w ∈ Profile.Cut.strip, ∀ z ∈ Profile.Cut.strip, Tendsto (fun n => pairValue
      (rectangleRow hS D (registers F i)) (rectangleRow hS D (registers F i)) c
      ((square D hS (rank_bound site)).cellEnergy hc) r o n (((3/2:ℝ):ℂ)*w) (((3/2:ℝ):ℂ)*z))
      atTop (𝓝 (K.K w z))) :
    K.K (shrink (u+tip)) (shrink (u-tip)) =
      element' g o (X.table i.1.val (i.2+1) u ∘L X.table (i.1.val+2) (i.2+1) u) *
        verticalMass F hc i u +
      element' g o (X.table (i.1.val+1) i.2 u ∘L X.table (i.1.val+1) (i.2+2) u) *
        horizontalMass F hc i u := by
  have h₃ := hK (shrink (u+tip)) (shrink_strip (by norm_num [tip])) (shrink (u-tip))
    (shrink_strip (by norm_num [tip]))
  rw [stretch_shrink,stretch_shrink] at h₃
  have h₄ := edge_limit hT (X.table_compresses hF) i hu ho
  rw [canonical_row hF i] at h₄
  exact tendsto_nhds_unique h₃ h₄

lemma edge_local (hF : Canonical hS D F) (hT : F.spectrum T)
    (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) {u : ℝ} (hu : u ≠ 0)
    (x : Loc (p^m)) :
    Tendsto (fun t : ℝ => ⟪g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ) (𝓝[<] 1)
      (𝓝 ⟪g.form.embed x,X.fused i u⟫_ℂ) := by
  let q := spinDensity (cellSpin ((spin hS D).act v) m)
  obtain ⟨r,ho⟩ := fits_exists (some (x,q))
  have h₀ : Fits r (none : Option (Loc (p^m) × Loc (p^m))) := trivial
  obtain ⟨K₁,h₁⟩ := X.wide_kernel i ho
  obtain ⟨K₀,h₂⟩ := X.wide_kernel i h₀
  let ρ := rowRatio hS D (registers F) hc i
  have hr := rectangle_reflective hS D (registers F i)
  have hρ (z : ℂ) (hz : z ∈ Profile.Cut.strip) : ρ z ≠ 0 := ratio_ne _ hr hc hz
  have hk₁ (z : ℂ) (hz : z ∈ Profile.Cut.strip) := wide_inner Y i ho K₁ h₁ hz
  have hk₀ (z : ℂ) (hz : z ∈ Profile.Cut.strip) := wide_inner Y i h₀ K₀ h₂ hz
  have he₁ := X.wide_edge hF hT i hu ho K₁ h₁
  have he₀ := X.wide_edge hF hT i hu h₀ K₀ h₂
  let E := fun t : ℝ => Profile.Cut.Jet.Strip.edge u (t/2)
  let γ : ℝ → ℂ × ℂ := fun t => (shrink (E t),shrink (conj (E t)))
  have hE : E 1 = (u:ℂ) + tip := by
    simp only [E,Profile.Cut.Jet.Strip.edge,tip]; push_cast; ring
  have hE' : conj ((u:ℂ) + tip) = (u:ℂ) - tip := by
    rw [map_add,Complex.conj_ofReal,tip,map_div₀,Complex.conj_I,map_ofNat]; ring
  have hγ : Tendsto γ (𝓝[<] 1) (𝓝 (shrink ((u:ℂ)+tip),shrink ((u:ℂ)-tip))) := by
    have hc : Continuous γ := by
      simp only [γ,E,shrink,Profile.Cut.Jet.Strip.edge]
      fun_prop
    have := hc.tendsto 1
    simp only [γ] at this ⊢
    rw [hE,hE'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hs₁ : shrink ((u:ℂ)+tip) ∈ Profile.Cut.strip := shrink_strip (by norm_num [tip])
  have hs₂ : shrink ((u:ℂ)-tip) ∈ Profile.Cut.strip := shrink_strip (by norm_num [tip])
  have hn := prod_mem_nhds (strip_open.mem_nhds hs₁) (strip_open.mem_nhds hs₂)
  have hl₁ := ((K₁.continuous.continuousAt hn).tendsto.comp hγ)
  have hl₀ := ((K₀.continuous.continuousAt hn).tendsto.comp hγ)
  have hm := mass_ne (D:=F) (hc:=hc) i u
  have hv : Function.uncurry K₀.K (shrink ((u:ℂ)+tip),shrink ((u:ℂ)-tip)) ≠ 0 := by
    change K₀.K _ _ ≠ 0
    rw [he₀]
    simpa only [element',one_mul] using hm
  have hq := hl₁.div hl₀ hv
  have hlim : Function.uncurry K₁.K (shrink ((u:ℂ)+tip),shrink ((u:ℂ)-tip)) /
      Function.uncurry K₀.K (shrink ((u:ℂ)+tip),shrink ((u:ℂ)-tip)) =
      ⟪g.form.embed x,X.fused i u⟫_ℂ := by
    change K₁.K _ _ / K₀.K _ _ = _
    rw [he₁,he₀,fused,inner_add_right,inner_smul_right,inner_smul_right,fusionWeight]
    simp only [element',one_mul,ContinuousLinearMap.comp_apply]
    change _ = _ * ⟪g.form.embed x,X.table i.1.val (i.2+1) u (X.table (i.1.val+2) (i.2+1) u
      (g.form.embed q))⟫_ℂ + _ * ⟪g.form.embed x,X.table (i.1.val+1) i.2 u
      (X.table (i.1.val+1) (i.2+2) u (g.form.embed q))⟫_ℂ
    field_simp
    ring
  rw [← hlim]
  refine hq.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hz : E t ∈ Profile.Cut.strip := by
    change |(E t).im| < 1/2
    simp only [E,Profile.Cut.Jet.Strip.edge,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_zero,zero_add,mul_one]
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.2]
  have hp : ρ (E t) * ρ (conj (E t)) ≠ 0 := mul_ne_zero (hρ _ hz) (hρ _ (strip_conj hz))
  change K₁.K (shrink (E t)) (shrink (conj (E t))) / K₀.K (shrink (E t)) (shrink (conj (E t))) = _
  rw [hk₁ _ hz,hk₀ _ hz,double_at Y i hz]
  simp only [element',one_mul]
  exact mul_div_cancel_right₀ _ hp


lemma double_norm (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) (z : ℂ) :
    ‖double Y i z‖ ≤ ‖cellCharge hS D hc g v‖ := by
  by_cases hz : z ∈ Profile.Cut.strip
  · rw [double_at Y i hz,(Y.realizes i z hz).isometry]
  · rw [double,dite_eq_right hz,norm_zero]; exact norm_nonneg _

/-- The weak limit at the fusion point, on every vector. -/
theorem edge_weak (hF : Canonical hS D F) (hT : F.spectrum T)
    (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) {u : ℝ} (hu : u ≠ 0)
    (a : g.form.H) :
    Tendsto (fun t : ℝ => ⟪a,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ) (𝓝[<] 1)
      (𝓝 ⟪a,X.fused i u⟫_ℂ) := by
  set e := cellCharge hS D hc g v
  set f := X.fused i u
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ‖e‖ + ‖f‖ + 1 := by positivity
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (g.form.dense a)
    (ε/3/(‖e‖+‖f‖+1)) (by positivity)
  rw [dist_eq_norm] at hx
  have hx' : ‖a - g.form.embed x‖ * (‖e‖+‖f‖+1) < ε/3 := by
    rwa [lt_div_iff₀ hc] at hx
  filter_upwards [Metric.tendsto_nhds.mp (X.edge_local hF hT Y i hu x) (ε/3) (by positivity)]
    with t ht
  rw [dist_eq_norm] at ht ⊢
  have h₁ : ‖⟪a - g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ‖ ≤
      ‖a - g.form.embed x‖ * ‖e‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (double_norm Y i _) (norm_nonneg _))
  have h₂ : ‖⟪a - g.form.embed x,f⟫_ℂ‖ ≤ ‖a - g.form.embed x‖ * ‖f‖ := norm_inner_le_norm _ _
  have he : ⟪a,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ - ⟪a,f⟫_ℂ =
      ⟪a - g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ +
      (⟪g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ -
        ⟪g.form.embed x,f⟫_ℂ) - ⟪a - g.form.embed x,f⟫_ℂ := by
    rw [inner_sub_left,inner_sub_left]; ring
  rw [he]
  have h₃ := norm_sub_le (⟪a - g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ +
      (⟪g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ -
        ⟪g.form.embed x,f⟫_ℂ)) ⟪a - g.form.embed x,f⟫_ℂ
  have h₄ := norm_add_le ⟪a - g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ
    (⟪g.form.embed x,double Y i (Profile.Cut.Jet.Strip.edge u (t/2))⟫_ℂ - ⟪g.form.embed x,f⟫_ℂ)
  nlinarith [norm_nonneg (a - g.form.embed x),norm_nonneg e,norm_nonneg f]

end Rows
end Weak

end Kpz.ThermalPressure.Kernel
