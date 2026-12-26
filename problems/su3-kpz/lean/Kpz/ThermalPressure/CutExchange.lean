import Kpz.ThermalPressure.KernelFundamental
import Kpz.ThermalPressure.CutList
import Kpz.ThermalDefect.ChannelPair
import Kpz.Profile.ScatterStack

/-!
# The interchange of two registers

The gate of two rectangles exchanges their rows over a third rectangle, whatever the shape of the
third one is, by the Yang--Baxter equation. For exterior registers this gives one family of unitary
matrices with two properties. Over fundamental sites it exchanges the rows of the tracial
comparison, and over any rectangular site it exchanges the rows of the thermal state.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.ThermalCurrent.Laurent
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Pair
variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {a s b t : ℕ} (R : RectangleModule ι d a s) (T : RectangleModule κ d b t) (ha : a ≤ d)
  (hb : b ≤ d)

/-- The unitary matrix that exchanges two registers whose rapidities differ by `u`. -/
def interchange (u : ℝ) : unitaryGroup (ι × κ) ℂ :=
  ⟨(spectrum R T hS ha hb).op ((chart R T hS ha hb).raw u),
    Matrix.mem_unitaryGroup_iff'.mpr ((spectrum R T hS ha hb).op_unitary (Channel.unit _ u)).1⟩

variable {p : ℕ} [NeZero p] {q r : ℕ} (D : RectangleModule (Fin p) d q r) (hq : q ≤ d)

/-- The gate of a rectangular register over a rectangular site. -/
abbrev siteGate (u : ℝ) : Gate ι p :=
  Channel.gate (spectrum R D hS ha hq) (chart R D hS ha hq) u

/-- The interchange passes through a cell of any rectangular site. -/
lemma interchange_swaps (x y : ℝ) (m : ℕ) :
    Swaps (interchange hS R T ha hb (x-y)).val (cellGate (siteGate hS R ha D hq x) m).R
      (cellGate (siteGate hS T hb D hq y) m).R :=
  Channel.swaps (matches_chart R D hS ha hq) (phases R D hS ha hq) (matches_chart T D hS hb hq)
    (phases T D hS hb hq) (matches_chart R T hS ha hb) (phases R T hS ha hb) x y m

/-- The gate over a fundamental site is a multiple of a linear function of the rapidity. -/
lemma site_linear (ha₀ : 1 ≤ a) (hs : 1 ≤ s) (h₁ : 0+1 ≤ d) (u : ℝ) : ∃ c : ℂ, c ≠ 0 ∧
    (siteGate hS R ha (oneBox d) h₁ u).R = c • flatten (spectralFactor R.centered u 0) := by
  obtain ⟨c,hc⟩ := box_gate hS R ha₀ ha hs h₁ (z := (u:ℂ)) (Kpz.Profile.Cut.strip_real _)
  have he : (siteGate hS R ha (oneBox d) h₁ u).R = c • flatten (spectralFactor R.centered u 0) := by
    have h : flatten (spectralFactor R.centered u 0) =
        (u:ℂ) • 1 + Complex.I • flatten R.centered := by
      unfold spectralFactor
      rw [zero_add (u:ℂ),map_add,map_smul,map_smul,map_one]
    rw [h]
    exact hc
  refine ⟨c,?_,he⟩
  rintro rfl
  have h := (siteGate hS R ha (oneBox d) h₁ u).unit_left
  rw [he,zero_smul,Matrix.mul_zero] at h
  exact zero_ne_one h

lemma interchange_factor (ha₀ : 1 ≤ a) (hs : 1 ≤ s) (hb₀ : 1 ≤ b) (ht : 1 ≤ t) (x y : ℝ) :
    Intertwines (interchange hS R T ha hb (x-y)).val
      ((auxHom ι κ).mapMatrix (spectralFactor R.centered x 0) *
        (siteHom ι κ).mapMatrix (spectralFactor T.centered y 0))
      ((siteHom ι κ).mapMatrix (spectralFactor T.centered y 0) *
        (auxHom ι κ).mapMatrix (spectralFactor R.centered x 0)) := by
  have h₁ : 0+1 ≤ d := ha₀.trans ha
  obtain ⟨c,hc,he⟩ := site_linear hS R ha ha₀ hs h₁ x
  obtain ⟨e,hc',he'⟩ := site_linear hS T hb hb₀ ht h₁ y
  have h := (spectrum R T hS ha hb).yang_baxter (spectrum R (oneBox d) hS ha h₁)
    (spectrum T (oneBox d) hS hb h₁) (Channel.raw_continuous (phases R T hS ha hb))
    (Channel.raw_continuous (phases R (oneBox d) hS ha h₁))
    (Channel.raw_continuous (phases T (oneBox d) hS hb h₁))
    (Channel.raw_ratio (matches_chart R T hS ha hb))
    (Channel.raw_ratio (matches_chart R (oneBox d) hS ha h₁))
    (Channel.raw_ratio (matches_chart T (oneBox d) hS hb h₁)) x y 0
  rw [sub_zero,sub_zero] at h
  have hw : Swaps (interchange hS R T ha hb (x-y)).val (siteGate hS R ha (oneBox d) h₁ x).R
      (siteGate hS T hb (oneBox d) h₁ y).R := swaps_of_legs h
  unfold Swaps at hw
  rw [he,he'] at hw
  simp only [map_smul,smul_mul_smul_comm,Matrix.mul_smul,Matrix.smul_mul] at hw
  rw [mul_comm e c] at hw
  have hw' := smul_right_injective _ (mul_ne_zero hc hc') hw
  apply flatten_intertwines
  rw [map_mul,map_mul,← extend_flatten,← extend_flatten]
  exact hw'

/-- The interchange of two scaled registers over fundamental sites. -/
theorem interchange_RLL {N : ℝ} (hN : 0 < N) {l l' : RowLabel}
    (R : RectangleModule ι d a (Scatter.width N l)) (T : RectangleModule κ d b (Scatter.width N l'))
    (ha₀ : 1 ≤ a) (hs : 1 ≤ Scatter.width N l) (hb₀ : 1 ≤ b) (ht : 1 ≤ Scatter.width N l') :
    RLL (interchange hS R T ha hb (N*l.v - N*l'.v)).val
      ((R.scaled ha).extend (auxHom ι κ) conjTranspose_auxHom)
      ((T.scaled hb).extend (siteHom ι κ) conjTranspose_siteHom) := by
  have h (z : ℝ) : Intertwines (interchange hS R T ha hb (N*l.v - N*l'.v)).val
      (((R.scaled ha).extend (auxHom ι κ) conjTranspose_auxHom).factor z *
        ((T.scaled hb).extend (siteHom ι κ) conjTranspose_siteHom).factor z)
      (((T.scaled hb).extend (siteHom ι κ) conjTranspose_siteHom).factor z *
        ((R.scaled ha).extend (auxHom ι κ) conjTranspose_auxHom).factor z) := by
    have h₀ := interchange_factor hS R T ha hb ha₀ hs hb₀ ht (N*l.v + N*z) (N*l'.v + N*z)
    rw [add_sub_add_right_eq_sub] at h₀
    have e (X : Matrix (Fin d) (Fin d) (Mat ι)) (v : ℝ) :
        spectralFactor X ((N*v:ℝ):ℂ) ((N:ℂ)*z) = spectralFactor X ((N*v + N*z : ℝ):ℂ) 0 := by
      unfold spectralFactor; push_cast; congr 2; ring
    have e' (X : Matrix (Fin d) (Fin d) (Mat κ)) (v : ℝ) :
        spectralFactor X ((N*v:ℝ):ℂ) ((N:ℂ)*z) = spectralFactor X ((N*v + N*z : ℝ):ℂ) 0 := by
      unfold spectralFactor; push_cast; congr 2; ring
    simp only [Rectangle.extend_factor,R.scaled_factor ha hN,T.scaled_factor hb hN,e,e',
      map_smul,smul_mul_smul_comm]
    exact h₀.smul _
  exact ⟨by simpa using h 0,by simpa using h 1⟩

end Pair

section Family
variable {α : Type} [Fintype α] [DecidableEq α] {n d : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {a : α → ℕ} (ha : ∀ i, a i ≤ d) (s : α → RowLabel) (N : ℝ)

/-- The unitary matrices that exchange two of the exterior registers. -/
def registerGates (i j : α) : unitaryGroup (ExteriorRegister ha s N) ℂ :=
  if h : i ≠ j then
    pairUnitary (ExteriorSite ha s N) h
      (interchange hS (exteriorRectangle (ha i) (Scatter.width N (s i)))
        (exteriorRectangle (ha j) (Scatter.width N (s j))) (ha i) (ha j) (N*(s i).v - N*(s j).v))
  else 1

variable {N}

/-- The family exchanges the rows of the tracial comparison. -/
lemma registerGates_exchange (ha₁ : ∀ i, 1 ≤ a i) (hN : 0 < N)
    (hw : ∀ i, 1 ≤ Scatter.width N (s i)) {i j : α} (h : i ≠ j) :
    QuantumExchange (exteriorRows ha s N) i j (registerGates hS ha s N i j).val := by
  rw [registerGates,dif_pos h]
  exact register_pair (exteriorRow ha s N) h
    (interchange_RLL hS (ha i) (ha j) hN _ _ (ha₁ i) (hw i) (ha₁ j) (hw j))

variable (N) {p : ℕ} [NeZero p] {q r : ℕ} (D : RectangleModule (Fin p) d q r) (hq : q ≤ d) (m : ℕ)

/-- The gate of one of the exterior registers on a cell of rectangular sites. -/
abbrev labelGate (i : α) : Gate (ExteriorSite ha s N i) (p^m) :=
  cellGate (siteGate hS (exteriorRectangle (ha i) (Scatter.width N (s i))) (ha i) D hq (N*(s i).v)) m

/-- The family exchanges the rows over any rectangular site. -/
lemma registerGates_system :
    ExchangeSystem (fun i => Cut.extend (Fin (p^m)) (localFactor (ExteriorSite ha s N) i)
        (labelGate hS ha s N D hq m i).R)
      (fun i j => auxHom (ExteriorRegister ha s N) (Fin (p^m)) (registerGates hS ha s N i j).val) where
  swap i j hij := by
    have h := interchange_swaps hS (exteriorRectangle (ha i) (Scatter.width N (s i)))
      (exteriorRectangle (ha j) (Scatter.width N (s j))) (ha i) (ha j) D hq (N*(s i).v) (N*(s j).v) m
    have h₁ := congrArg (Cut.extend (Fin (p^m)) (pairHom (ExteriorSite ha s N) hij)) h
    have el : (pairHom (ExteriorSite ha s N) hij).comp (auxHom _ _) =
        localFactor (ExteriorSite ha s N) i := AlgHom.ext (pairHom_left _ hij)
    have er : (pairHom (ExteriorSite ha s N) hij).comp (siteHom _ _) =
        localFactor (ExteriorSite ha s N) j := AlgHom.ext (pairHom_right _ hij)
    rw [map_mul,map_mul,map_mul,map_mul,Mixed.firstTwo,Cut.extend_auxHom,Mixed.left,Mixed.right,
      extend_comp,extend_comp,el,er] at h₁
    rw [registerGates,dif_pos hij]
    exact h₁
  spectator i j k hij hki hkj := by
    rw [registerGates,dif_pos hij]
    have h : Intertwines (pairHom (ExteriorSite ha s N) hij (interchange hS
        (exteriorRectangle (ha i) (Scatter.width N (s i)))
        (exteriorRectangle (ha j) (Scatter.width N (s j))) (ha i) (ha j)
          (N*(s i).v - N*(s j).v)).val)
        ((localFactor (ExteriorSite ha s N) k).mapMatrix
          (flatten.symm (labelGate hS ha s N D hq m k).R))
        ((localFactor (ExteriorSite ha s N) k).mapMatrix
          (flatten.symm (labelGate hS ha s N D hq m k).R)) :=
      fun x y => pairHom_other _ hij hki hkj _ _
    exact h.flatten_eq

end Family

end Kpz.ThermalPressure.Kernel
