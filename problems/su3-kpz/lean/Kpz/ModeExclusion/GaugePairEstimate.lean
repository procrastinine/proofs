import Kpz.ModeExclusion.GaugeChordPair
import Kpz.ModeExclusion.GaugeTestRotation

/-!
# Pointwise comparison at one pair of grid cells

One factor contains the entire time list. The remaining spatial factors
have no time dependence beyond the common change of coordinates. Their
errors are summed over the finite grid before integration.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Shear

variable (J : JointRows hS q Q κ)
  (a : Index α β j → Fin (d-1)) (l : Index α β j → RowLabel) (b : α → Bool)

def cellCost (N Z : ℝ) (i : Fin j) :=
  cutDensity (J.listFactor a l N (block α β i)) (offset (Z*N^2))

def price (j : ℕ) (ε : ℝ) := (4+8/ε)*((j:ℝ)+1)

lemma cross_identity (N : ℝ) (i k : Fin j) (w : ℝ × Ω) :
    cross (leftDiff J a l b N false i) (leftDiff J a l b N true k) w =
      (conj (cellChord J a l N i w) * cellChord J a l N k w * ratioAt J a l b N w).re /
        Dk w.1^2 := by
  rw [cross,leftDiff_eq,leftDiff_eq,map_mul,cellChord,cellChord,ratioAt]
  congr 2
  ring

lemma ratio_norm (N : ℝ) (w : ℝ × Ω) : ‖ratioAt J a l b N w‖ = 1 := by
  rw [ratioAt,norm_mul,Complex.norm_conj,side,side,factor_norm,factor_norm,one_mul]

lemma pair_estimate (he : 0 < ε) (N Z s : ℝ) (i k : Fin j) (w : ℝ × Ω) :
    |cross (leftDiff J a l b N false i) (leftDiff J a l b N true k) w -
      carrier J N Z (((k:ℝ)-i)*Z + 4*s) w| ≤
      ε * chord N Z w + price j ε * ((∑ r, cellCost J a l N Z r w) +
        cutDensity (signalPhase (movingTarget J N s)) (ratioAt J a l b N) w) := by
  let z := offset (Z*N^2) w
  let G := gridCost J a l N z w
  let H := signalPhase (movingTarget J N s) w
  let F := ratioAt J a l b N w
  let e (r : Fin j) := ‖J.listFactor a l N (block α β r) w - z‖
  have hs : G^2 ≤ j * ∑ i, e i^2 := by
    simpa [G,gridCost,e] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin j => (1:ℝ)) e
  have hz : ‖z‖ = 1 := Abel.phase_norm _
  have hm : ‖z-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hz,norm_one]; norm_num)
  have ha := weighted_error (H:=H) he (chord_error J a l N i w hz)
    (chord_error J a l N k w hz) (edge_norm i hz) (edge_norm k hz) (ratio_norm J a l b N w) hm
  have hb : (4+8/ε) * (G^2 + ‖H-F‖^2) ≤
      price j ε * ((∑ i, e i^2) + ‖H-F‖^2) := by
    rw [price,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg ‖H-F‖),
      show 0 ≤ ∑ i, e i^2 from Finset.sum_nonneg (fun _ _ => sq_nonneg _)]
  have hh : (conj (edge i z)*edge k z*H).re =
      ‖z-1‖^2 * Real.cos (N^3 * J.ω w + (((k:ℝ)-i)*Z + 4*s) * N^2 * w.1) := by
    unfold H signalPhase z offset movingTarget
    rw [edge_pair]
    congr 2
    ring
  rw [hh] at ha
  rw [cross_identity,carrier,chord,cutDensity,Pi.one_apply,div_mul_eq_mul_div,←sub_div,
    abs_div,abs_of_nonneg (sq_nonneg (Dk w.1))]
  simp only [cellCost,cutDensity,←Finset.sum_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (ha.trans (add_le_add le_rfl hb)) (sq_nonneg _)

end Kpz.Profile.Gauge.Chain
