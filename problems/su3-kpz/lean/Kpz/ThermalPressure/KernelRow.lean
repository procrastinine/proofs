import Kpz.ThermalPressure.KernelField
import Kpz.ThermalDefect.SlotFamily

/-!
# One spectral row at a cut

For a cell of spins, a spectral row determines a gate, its incoming end
term and the ratio of partition functions caused by that term. All three
are holomorphic in the strip. The ratio has no zeros there, because the
row and its reflection form a positive pair.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy

namespace Kpz.ThermalPressure.Kernel

section
open scoped Matrix.Norms.Operator

lemma analytic_strip {ι : Type} [Fintype ι] [DecidableEq ι] {f : ℂ → Matrix ι ι ℂ}
    (h : ∀ z, Jet.Strip.inside z → AnalyticAt ℂ f z) : DifferentiableOn ℂ f strip :=
  fun z hz => (h z (le_of_lt hz)).differentiableAt.differentiableWithinAt

variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} (R : SpectralRow Q) {c : Flows}

omit [NeZero d] in
lemma row_gate (m : ℕ) : ∀ z, Jet.Strip.inside z →
    AnalyticAt ℂ (fun w => blockGate m (R.U w)) z :=
  (R.gate.toHolomorphic.block m).analytic

omit [NeZero d] in
lemma row_inverse (m : ℕ) : ∀ z, Jet.Strip.inside z →
    AnalyticAt ℂ (fun w => Ring.inverse (blockGate m (R.U w))) z :=
  fun _ hz => (R.gate.toHolomorphic.block m).inv hz

omit [NeZero d] in
lemma row_input (m : ℕ) [NeZero m] (c : Flows) : ∀ z, Jet.Strip.inside z →
    AnalyticAt ℂ (entrance Q m R.U c) z :=
  fun _ hz => R.gate.toHolomorphic.regular Q m c hz

omit [NeZero d] in
lemma row_exit (m : ℕ) [NeZero m] (c : Flows) : ∀ z, Jet.Strip.inside z →
    AnalyticAt ℂ (fun w => exitTerm (blockGate m (R.U w)) (entrance Q m R.U c w)) z :=
  fun z hz => ((row_gate R m z hz).mul (row_input R m c z hz)).mul (row_inverse R m z hz)

/-- The interaction with no change of flow. -/
def still (hc : width c + 1 ≤ m) : Line Q m := ⟨c,c,hc,hc⟩

/-- The ratio of partition functions caused by the incoming term. -/
def ratio (hc : width c + 1 ≤ m) (w : ℂ) : ℂ :=
  limit (Q.cellEnergy hc) 1 (entrance Q m R.U c w)

lemma ratio_centred (hc : width c + 1 ≤ m) (w : ℂ) :
    ((R.curve (still hc)).row 0 w).z (Q.cellEnergy hc) =
      Complex.exp (ntr (entrance Q m R.U c w)) * ratio R hc w := by
  rw [Row.z,limit_centred]
  have he : ((R.curve (still hc)).row 0 w).input = entrance Q m R.U c w := by
    change entrance Q m R.U c w + ((0:ℝ):ℂ) • entrance Q m R.U c w = _
    rw [Complex.ofReal_zero,zero_smul,add_zero]
  rw [he]
  rfl

omit [NeZero d] [NeZero m] in
lemma still_value {k : ℕ} [NeZero k] (η θ : Bond k) (X : Row k) :
    X.z (affineBond η θ 0) = X.z η := by
  have he (n : ℕ) : free (affineBond η θ 0) X.Aux n = free η X.Aux n := by
    rw [free,free,affineBond_HZ,Complex.ofReal_zero,zero_smul,add_zero]
  unfold Row.z limit ThermalDefect.single value
  simp only [he]

theorem ratio_differentiable (hc : width c + 1 ≤ m) : DifferentiableOn ℂ (ratio R hc) strip := by
  intro w hw
  have hi : Jet.Strip.inside w := le_of_lt hw
  obtain ⟨ha,hb⟩ := R.regular (still hc) hi
  obtain ⟨g,hg,he⟩ := (R.curve (still hc)).analytic (Q.cellEnergy hc) (Q.cellEnergy hc) 0 ha hb
  have hh : DifferentiableAt ℂ (fun z => g (((0:ℝ):ℂ),z)) w :=
    hg.differentiableAt.comp w ((differentiableAt_const _).prodMk differentiableAt_id)
  have hn : DifferentiableAt ℂ (fun z => ntr (entrance Q m R.U c z)) w := by
    have hL : Differentiable ℂ (fun X : Term R.Aux (d^m) => ntr X) := by
      unfold ntr
      exact (Matrix.traceLinearMap _ ℂ ℂ).toContinuousLinearMap.differentiable.const_mul _
    exact hL.differentiableAt.comp w (row_input R m c w hi).differentiableAt
  have hq := hn.neg.cexp.mul hh
  refine (hq.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hc' : Continuous (fun z : ℂ => ((0:ℝ),z)) := by fun_prop
  have ht := (hc'.tendsto w).eventually he
  filter_upwards [ht] with z hz
  rw [still_value] at hz
  change _ = Complex.exp (-ntr (entrance Q m R.U c z)) * g (((0:ℝ):ℂ),z)
  rw [hz,ratio_centred,← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

/-- A row whose product with its reflection is positive in some metric. -/
def Reflective : Prop := ∀ u y : ℝ, 0 < y → y < 1/2 →
  RealPair R ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I)

lemma input_herm (m : ℕ) [NeZero m] (hc : width c + 1 ≤ m) (u : ℝ) :
    (entrance Q m R.U c u)ᴴ = entrance Q m R.U c u := by
  have h := R.herm (still hc) 0 u
  change (entrance Q m R.U c u + ((0:ℝ):ℂ) • entrance Q m R.U c u)ᴴ =
    entrance Q m R.U c u + ((0:ℝ):ℂ) • entrance Q m R.U c u at h
  rwa [Complex.ofReal_zero,zero_smul,add_zero] at h

theorem ratio_ne (h : Reflective R) (hc : width c + 1 ≤ m) {w : ℂ} (hw : w ∈ strip) :
    ratio R hc w ≠ 0 := by
  have hi' := abs_lt.mp (show |w.im| < 1/2 from hw)
  have hp (u y : ℝ) (hy : 0 < y) (hy' : y < 1/2) := pair_nonzero ((h u y hy hy').cell (still hc) 0)
  simp only [Line.bond,still_value] at hp
  have hz : ((R.curve (still hc)).row 0 w).z (Q.cellEnergy hc) ≠ 0 := by
    rcases lt_trichotomy w.im 0 with hi | hi | hi
    · have hh := (hp w.re (-w.im) (by linarith) (by linarith [hi'.1])).2
      rwa [Complex.ofReal_neg,neg_mul,sub_neg_eq_add,Complex.re_add_im] at hh
    · have he : w = (w.re : ℂ) := Complex.ext rfl hi
      rw [he]
      exact (Row.pos _ (R.herm (still hc) 0 w.re)).ne
    · have hh := (hp w.re w.im hi hi'.2).1
      rwa [Complex.re_add_im] at hh
  rw [ratio_centred] at hz
  exact right_ne_zero_of_mul hz

end

open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

variable {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- A Hermitian input and the interval identity give a train with fixed ends. -/
def trainOf {η : Bond d} {R : Gate α d} {X : Term α d} (h : Through η R.R X) (hx : Xᴴ = X) :
    Train η R where
  C n b := thA (endSite b n) (if b then exitTerm R.R X else X)
  B := max ‖X‖ ‖exitTerm R.R X‖
  local_term n b := by
    refine ⟨term_on _ _,?_,(term_norm _ _).trans ?_⟩
    · rw [← thA_conjTranspose]
      cases b
      · exact congrArg _ hx
      · refine congrArg _ ?_
        change (exitTerm R.R X)ᴴ = exitTerm R.R X
        rw [exitTerm,unit_inverse R.unit_left,conjTranspose_mul,conjTranspose_mul,
          conjTranspose_conjTranspose,hx,Matrix.mul_assoc]
    · cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
  slide n := h.interval n

section
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} (R : SpectralRow Q) {c : Flows}

/-- The gate of a row at a real rapidity. -/
def rowGate (u : ℝ) : Gate R.Aux d where
  R := R.U u
  unit_left := R.gate.real_unit u
  unit_right := mul_eq_one_comm.mp (R.gate.real_unit u)

omit [NeZero d] in
lemma row_cell (m : ℕ) (u : ℝ) : (cellGate (rowGate R u) m).R = blockGate m (R.U u) := rfl

def rowTrain (hc : width c + 1 ≤ m) (u : ℝ) :
    Train (Q.cellEnergy hc) (cellGate (rowGate R u) m) :=
  trainOf (R.gate.through hc (real_inside u)) (input_herm R m hc u)

end
end Kpz.ThermalPressure.Kernel
