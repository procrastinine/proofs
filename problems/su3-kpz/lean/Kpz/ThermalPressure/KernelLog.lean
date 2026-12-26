import Kpz.ThermalPressure.KernelRoot
import Kpz.ThermalPressure.KernelIncrement

/-!
# Increments of the double rows

A double row at conjugate rapidities does not depend on the order of the two
rapidities. Its value on the charge differs from its value at the common real
part by a spatial gradient. The vector under the gradient is the difference
of two transported spins, and its norm is at most the square of the logarithm
of the width, uniformly up to the edge of the strip.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

section
open Joint
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H} {e : H} {F : RowFamily E e k} {Y : RowIndex k → ℂ → H}

/-- A double row does not depend on the order of the two rapidities. -/
theorem paired_conj (h : F.Paired Y) (i : RowIndex k) {z : ℂ}
    (hz : z ∈ Kpz.Profile.Cut.strip) : Y i (conj z) = Y i z := by
  obtain ⟨S,hS,-,h⟩ := h
  refine hS.eq_of_inner_right ℂ fun x hx => ?_
  have hz' := conj_strip hz
  obtain ⟨K,hK⟩ := (h i x hx).2 z hz
  obtain ⟨L,hL⟩ := (h i x hx).2 (conj z) hz'
  let hs : StripKernel (fun u v => ⟪x,F.R i v (F.R i u e)⟫_ℂ) :=
    ⟨fun w z => K.K z w,fun u w => by
      rw [K.real]
      exact congrArg (⟪x,·⟫_ℂ) (congrArg (fun T => T e) (F.rows i u i w).eq),K.right,K.left,
      K.continuous.comp continuous_swap.continuousOn fun q hq => ⟨hq.2,hq.1⟩⟩
  rw [Complex.conj_conj] at hL
  rw [← hL,← hK]
  exact L.unique hs hz' hz

end

/-- A pair in the basis of the positive root rotates the physical spin. -/
theorem root_rotates {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {i : RowIndex d}
    (R : RectangleModule κ d (i.1.val+1) (i.2+1)) {z : ℂ}
    (hz : z ∈ strip) (h₀ : 0 ≤ z.im) {L L' : Mat (κ × κ)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L')
    (hl : L = pairLeft R z) (v : Fin n → ℝ) :
    Commute M.site.R (auxHom (κ × κ) (Fin p)
      (auxHom κ κ ((unitScale (R.aux S hS (rank_bound i))).act v) +
        siteHom κ κ ((unitScale (R.aux S hS (rank_bound i))).act v)) +
      siteHom (κ × κ) (Fin p) ((spin hS D).act v)) := by
  obtain ⟨_,_,h⟩ := root_metric hS D R hz h₀
  exact (pair_exchanged (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site)) M.left M.right M.site.unit_left rfl hz
    (conj_strip hz) (fun a => hl ▸ h a)).rotates v

namespace DoubleRows

/-- The value of a double row on the charge is a gradient away from the charge. -/
theorem gradient (Y : DoubleRows hS D R hc g v) (hv : v ≠ 0)
    (hY : ∀ i z (hz : z ∈ strip), 0 ≤ z.im → Y.left i z hz = pairLeft (R i) z)
    (i : RowIndex d) {z : ℂ} (hz : z ∈ strip) (h₀ : 0 ≤ z.im) :
    cellCharge hS D hc g v - Rows.double Y i z =
      (Y.cut i z hz).transported - g.form.T (-1) (Y.cut i z hz).transported := by
  have hr := rotate_group (root_rotates (hS:=hS) (D:=D) (R i) hz h₀ (Y.metric i z hz)
    (hY i z hz h₀) v) m
  have h := ((Y.cut i z hz).row (Y.realizes i z hz).action).gradient hr
    (GibbsLimit.PhysicalCut.limit_transported (Rows.positive hv) (Y.realizes i z hz))
  change (Y.cut i z hz).T _ = _ at h
  rw [Rows.double_at Y i hz,cellCharge,h]
  abel

variable (R) in
/-- The exchange of the spins of two pairs costs at most a squared logarithm. -/
def Separated (S : Kpz.LaxFamily.Setting n d) (v : Fin n → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : RowIndex d) (u t : ℝ), t ∈ Set.Ico (0:ℝ) 1 →
    normalizedHS (discrepancy ((R i).crossingUnitary (Nat.succ_pos _) (height_lt i) u u 0 t)
      (Braid.front _ ((R i).pairCharge (S.V.act v))) (Braid.back _ ((R i).pairCharge (S.V.act v))))
      ≤ K * Real.log (2*((i.2:ℝ)+1))^2

/-- The norm of the vector under the gradient. -/
theorem increment (Y : DoubleRows hS D R hc g v) (hv : v ≠ 0)
    (hY : ∀ i z (hz : z ∈ strip), 0 ≤ z.im → Y.left i z hz = pairLeft (R i) z)
    (hR : Separated R S v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i (x y : ℝ) (hy : Jet.Strip.edge x y ∈ strip), 0 ≤ y →
      ‖(Y.cut i x (Kpz.Profile.Cut.strip_real x)).transported -
        (Y.cut i (Jet.Strip.edge x y) hy).transported‖ ≤ HalfLine.allowance C (Fusion.width i + |x|) := by
  obtain ⟨K,hK,h⟩ := Y.distance hv hY
  obtain ⟨B,hB,hb⟩ := hR
  refine ⟨1+K*B,le_add_of_nonneg_right (by positivity),fun i x y hy h₀ => ?_⟩
  have h₁ : |y| < 1/2 := by simpa [Kpz.Profile.Cut.strip] using hy
  rw [abs_of_nonneg h₀] at h₁
  have he := h i x (Jet.Strip.edge x y) (Kpz.Profile.Cut.strip_real x) hy (by simp) (by simpa using h₀)
  have hd := hb i x (2*y) ⟨by linarith,by linarith⟩
  have hx : pairCross (R i) x (Jet.Strip.edge x y) =
      (R i).crossingUnitary (Nat.succ_pos _) (height_lt i) x x 0 (2*y) := by
    simp [pairCross]
  rw [hx] at he
  have hw : Fusion.width i = (i.2:ℝ) + 1 := rfl
  have hw₁ : 1 ≤ Fusion.width i := by rw [hw]; linarith [Nat.cast_nonneg (α:=ℝ) i.2]
  have hw₂ : Fusion.width i ≤ Fusion.width i + |x| := le_add_of_nonneg_right (abs_nonneg x)
  have hl : Real.log (2*((i.2:ℝ)+1)) ≤ 1 + Real.log (Fusion.width i + |x|) := by
    rw [← hw,Real.log_mul (by norm_num) (by linarith)]
    have h₄ := Real.log_two_lt_d9
    have h₅ := Real.log_le_log (by linarith) hw₂
    linarith
  have hl₀ : 0 ≤ Real.log (2*((i.2:ℝ)+1)) := Real.log_nonneg (by rw [← hw]; linarith)
  refine he.trans ((mul_le_mul_of_nonneg_left hd hK.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ hl₀ hl 2) (sq_nonneg _) (by positivity)

end DoubleRows

end Kpz.ThermalPressure.Kernel
