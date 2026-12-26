import Kpz.ThermalPressure.KernelBraid
import Kpz.ThermalPressure.KernelDistance
import Kpz.ThermalPressure.KernelEnd
import Kpz.ThermalPressure.KernelSeparation

/-!
# Pairs of rows in the basis of the positive root

At conjugate rapidities a pair of rows is unitary in many bases of the
two registers. Here the basis is given by the positive root of the exchange
at the difference of the rapidities. In this basis the exchange of two pairs
is the explicit unitary matrix studied at infinite temperature, so the
distance between the transported spins of two pairs is bounded by a matrix
norm on the registers.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open Kpz.ThermalCurrent.Laurent (Swaps)
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1))

/-- The positive root is a basis in which a pair of rows is unitary. -/
theorem root_metric {z : ℂ} (hz : z ∈ strip) (h₀ : 0 ≤ z.im) :
    ∃ L : Mat (ι × ι), Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z)
      (pairLeft R z) L ∧ ∀ a, Commute (pairLeft R z)
        (siteL (unitScale (R.aux S hS (rank_bound i))) a +
          siteR (unitScale (R.aux S hS (rank_bound i))) a) := by
  have hi : z.im < 1/2 := by
    have : |z.im| < 1/2 := hz
    rwa [abs_of_nonneg h₀] at this
  have hm := upper_metric (square D hS (rank_bound site))
    (wide_chart (heights R R hS (rank_bound i) (rank_bound i))) h₀ hi
    (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (matches_chart R R hS (rank_bound i) (rank_bound i))
    (phases R R hS (rank_bound i) (rank_bound i)) (at_zero R hS (rank_bound i)) z.re
  have hcz : conj z = (z.re:ℂ) - z.im*Complex.I := by apply Complex.ext <;> simp
  rw [Complex.re_add_im z,← hcz] at hm
  have he : rootOp (spectrum R R hS (rank_bound i) (rank_bound i))
      (chart R R hS (rank_bound i) (rank_bound i)) z.im = pairLeft R z :=
    root_eq hS R (Nat.succ_pos _) (height_lt i) h₀ hi
  have hc := fun a => (spectrum R R hS (rank_bound i) (rank_bound i)).op_inv
    (fun j => ((Real.sqrt (weightAt (chart R R hS (rank_bound i) (rank_bound i)) z.im j) : ℝ):ℂ)) a
  exact ⟨_,he ▸ hm,fun a => by rw [← he]; exact hc a⟩

/-- A train for the pair in this basis; its end terms are bounded uniformly in the row. -/
theorem root_train {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m) {z : ℂ}
    (hz : z ∈ strip) {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L') :
    ∃ T : Train ((square D hS (rank_bound site)).cellEnergy hc) (cellGate M.site m),
      T.FixedEnds ∧ T.B ≤ endCost m (square D hS (rank_bound site)) c 4 (5^(2*((site.2+1)*d))) :=
  pair_train (square D hS (rank_bound site)) (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (fun j k => ((data R D hS (rank_bound i) (rank_bound site)).bounded j k).trans
      (min_le_right _ _)) (axis_count d _ _) hc hz M

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1))

lemma double_charge (v : Fin n → ℝ) :
    auxHom ι ι ((unitScale (R.aux S hS (rank_bound i))).act v) +
      siteHom ι ι ((unitScale (R.aux S hS (rank_bound i))).act v) =
      (Real.sqrt 2 : ℂ) • R.pairCharge (S.V.act v) := by
  rw [register_act,map_smul,map_smul,← smul_add]
  rfl

/-- A pair in this basis forgets the state of its registers. -/
theorem root_fresh {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m) {z : ℂ}
    (hz : z ∈ strip) (h₀ : 0 ≤ z.im) {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L')
    (hl : L = pairLeft R z) :
    Fresh ((square D hS (rank_bound site)).cellEnergy hc) 1 (cellGate M.site m) := by
  obtain ⟨_,_,h⟩ := root_metric hS D R hz h₀
  exact pair_fresh (equal_apart (matches_chart R R hS (rank_bound i) (rank_bound i))
    (phases R R hS (rank_bound i) (rank_bound i)) (at_zero R hS (rank_bound i)))
    (spin_positive hS D)
    (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site)) M hz (conj_strip hz) (fun a => hl ▸ h a) hc

/-- The exchange of two pairs on a cell. -/
theorem root_swaps {m : ℕ} [NeZero m] {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip)
    {L L' K K' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) w (conj w) L L')
    (M' : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) K K')
    (hl : L = pairLeft R w) (hk : K = pairLeft R z) :
    Swaps (pairCross R w z) (cellGate M.site m).R (cellGate M'.site m).R := by
  subst hl hk
  exact Swaps.cell (R:=M.site) (S:=M'.site) (pair_swaps hS D R hw hz M.left M'.left) m

end

variable {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  (R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1))
  {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m)
  (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1) (v : Fin n → ℝ)

/-- Double rows whose basis is the positive root in the upper half of the strip. -/
theorem root_rows (hv : v ≠ 0) : ∃ Y : DoubleRows hS D R hc g v,
    ∀ i z (hz : z ∈ strip), 0 ≤ z.im → Y.left i z hz = pairLeft (R i) z := by
  obtain ⟨Y⟩ := double_rows (hS:=hS) (D:=D) (R:=R) (hc:=hc) (g:=g) hv
  have hp := spin_positive hS D
  have hk (i : RowIndex d) (z : ℂ) (hz : z ∈ strip) : ∃ (L L' : Mat (ι i × ι i))
      (M : Metric (rectangleRow hS D (R i)) (rectangleRow hS D (R i)) z (conj z) L L')
      (X : g.PhysicalCut (cellSpin ((spin hS D).act v) m)),
      Realizes (cellGate M.site m)
        (auxHom (ι i) (ι i) ((unitScale ((R i).aux S hS (rank_bound i))).act v) +
          siteHom (ι i) (ι i) ((unitScale ((R i).aux S hS (rank_bound i))).act v)) X ∧
      (M.train hc).Compresses g X.T ∧ (0 ≤ z.im → L = pairLeft (R i) z) := by
    by_cases h₀ : 0 ≤ z.im
    · obtain ⟨L,M,hl⟩ := root_metric hS D (R i) hz h₀
      obtain ⟨X,h₁,h₂⟩ := pair_cut (equal_apart
        (matches_chart (R i) (R i) hS (rank_bound i) (rank_bound i))
        (phases (R i) (R i) hS (rank_bound i) (rank_bound i)) (at_zero (R i) hS (rank_bound i))) hp
        (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
        (phases (R i) D hS (rank_bound i) (rank_bound site))
        (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
        (phases (R i) D hS (rank_bound i) (rank_bound site)) M hz (conj_strip hz) hl hc g
        ((spin hS D).act_ne_zero hp v hv)
      exact ⟨_,L,M,X,h₁,h₂ _,fun _ => rfl⟩
    · exact ⟨_,_,Y.metric i z hz,Y.cut i z hz,Y.realizes i z hz,Y.compresses i z hz,
        fun h => absurd h h₀⟩
  choose L L' M X h₁ h₂ h₃ using hk
  exact ⟨⟨L,L',M,fun i z hz => X i z hz,h₁,h₂⟩,h₃⟩

namespace DoubleRows
variable {hS D R hc g v} (Y : DoubleRows hS D R hc g v)

/-- The transported spins of two pairs are compared by a matrix on four registers. -/
theorem distance (hv : v ≠ 0)
    (hY : ∀ i z (hz : z ∈ strip), 0 ≤ z.im → Y.left i z hz = pairLeft (R i) z) :
    ∃ K : ℝ, 0 < K ∧ ∀ i w z (hw : w ∈ strip) (hz : z ∈ strip), 0 ≤ w.im → 0 ≤ z.im →
      ‖(Y.cut i w hw).transported - (Y.cut i z hz).transported‖ ≤ K * normalizedHS
        (discrepancy (pairCross (R i) w z) (Braid.front (ι i) ((R i).pairCharge (S.V.act v)))
          (Braid.back (ι i) ((R i).pairCharge (S.V.act v)))) := by
  let η := (square D hS (rank_bound site)).cellEnergy hc
  let B := endCost m (square D hS (rank_bound site)) c 4 (5^(2*((site.2+1)*d)))
  have hs : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsp := splitCost_pos η 1 (2*B)
  refine ⟨splitCost η 1 (2*B) * ‖(Real.sqrt 2 : ℂ)‖,mul_pos hsp (by rw [hs]; positivity),
    fun i w z hw hz h₀ h₀' => ?_⟩
  obtain ⟨T,_,hT⟩ := root_train hS D (R i) hc hw (Y.metric i w hw)
  obtain ⟨W,_,hW⟩ := root_train hS D (R i) hc hz (Y.metric i z hz)
  have hb : (T.append W).B ≤ 2*B := by
    change W.B + T.B ≤ _
    linarith
  have hu : (pairCross (R i) w z)ᴴ * pairCross (R i) w z = 1 :=
    (R i).crossing_unitary (Nat.succ_pos _) (height_lt i) (Nat.succ_pos _) (twice_lt hw)
      (twice_lt hz) _ _
  have hpos : 0 < g.susceptibility (cellSpin ((spin hS D).act v) m) :=
    g.susceptibility_positive _ (cellSpin_trace ((spin hS D).ntr_act v))
      (cellSpin_ne_zero ((spin hS D).ntr_act v)
        ((spin hS D).act_ne_zero (spin_positive hS D) v hv))
  exact spin_distance_smul (double_charge hS (R i) v) (double_charge hS (R i) v) (T.append W) hb
    (root_swaps hS D (R i) hw hz (Y.metric i w hw) (Y.metric i z hz) (hY i w hw h₀) (hY i z hz h₀')) hu
    (root_fresh hS D (R i) hc hw h₀ (Y.metric i w hw) (hY i w hw h₀))
    (root_fresh hS D (R i) hc hz h₀' (Y.metric i z hz) (hY i z hz h₀'))
    (GibbsLimit.PhysicalCut.limit_transported hpos (Y.realizes i w hw))
    (GibbsLimit.PhysicalCut.limit_transported hpos (Y.realizes i z hz))

end DoubleRows

end Kpz.ThermalPressure.Kernel
