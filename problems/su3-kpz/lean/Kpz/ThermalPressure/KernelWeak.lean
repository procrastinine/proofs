import Kpz.ThermalPressure.KernelLog
import Kpz.ThermalPressure.KernelSingle
import Kpz.ThermalPressure.LazyWindow
import Kpz.ThermalPressure.LazyCellWeak

/-!
# Localization of the rows at a rectangular site

An adjoint gap makes the transported spin of a gate relax under averaged
translations, at a scale proportional to the width plus the rapidity. For one
row the gap is known. With the corresponding gap for the pairs of rows, all
estimates needed for the cutoff argument hold with one constant.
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

section
variable {N k m : ℕ} [NeZero k] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin k)}
  {Q : RationalSquare V} {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit (Q.cellEnergy hc) 1} {v : Fin N → ℝ}
  {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A : Fin N → Mat α} {Z : Gate α k}

/-- An adjoint gap localizes the transported spin. -/
theorem weak_of_gap {K U B : ℝ} (hg : HalfLine.AdjointGap (cellGate Z m) A (K*U))
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hr : ∀ a, Commute Z.R (auxHom α (Fin k) (A a) + siteHom α (Fin k) (V.T a)))
    {T : Train (Q.cellEnergy hc) (cellGate Z m)} (hT : T.FixedEnds) (hB : T.B ≤ B)
    (hf : Fresh (Q.cellEnergy hc) 1 (cellGate Z m))
    (hp : 0 < g.susceptibility (cellSpin (V.act v) m)) {W : Mat α}
    (hW : W ∈ Submodule.span ℂ (Set.range A)) (hn : normalizedHS W ≤ K*U)
    (X : g.PhysicalCut (cellSpin (V.act v) m)) (hX : Realizes (cellGate Z m) W X) :
    HalfLine.WeakCut g X.transported U (HalfLine.price (Q.cellEnergy hc) 1 B*K) :=
  hg.weakCut hT (ConservedRotations.cell
      (fun a => by simpa only [V.act_single] using Q.cell_conservation hc (Pi.single a 1)) hr) hW
    (fun w _ => (X.at_cut T hf hp hX).limit_left w) (HalfLine.left_transported hp hX) hB
    (one_le_mul_of_one_le_of_one_le hK hU) le_rfl hn

omit [NeZero k] [NeZero m] [Nonempty α] in
lemma gap_mono {U U' : ℝ} {Y : Gate α k} (h : HalfLine.AdjointGap Y A U) (hu : U ≤ U') :
    HalfLine.AdjointGap Y A U' := fun F hF W hW =>
  (h F hF W hW).trans (mul_le_mul_of_nonneg_right hu (normalizedHS_nonneg _))

end

omit [NeZero d] in
lemma scale_one (i : RowIndex d) (u : ℝ) : 1 ≤ Fusion.width i + |u| := by
  have : Fusion.width i = (i.2:ℝ)+1 := rfl
  rw [this]; linarith [abs_nonneg u,Nat.cast_nonneg (α:=ℝ) i.2]

lemma act_span {N : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    (A : LaxFamily.Rep G α) (v : Fin N → ℝ) :
    A.act v ∈ Submodule.span ℂ (Set.range A.T) :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

lemma pair_span {N : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    (A : LaxFamily.Rep G α) (v : Fin N → ℝ) :
    auxHom α α (A.act v) + siteHom α α (A.act v) ∈
      Submodule.span ℂ (Set.range fun a => siteL A a + siteR A a) := by
  have h : auxHom α α (A.act v) + siteHom α α (A.act v) =
      ∑ a, (v a:ℂ) • (siteL A a + siteR A a) := by
    simp only [LaxFamily.Rep.act,map_sum,map_smul,smul_add,sum_add_distrib]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

variable {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

/-- Every row of a rectangle is localized at the scale of its width and rapidity. -/
theorem Rows.weak (X : Rows hS D R hc g v) (hv : v ≠ 0) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i u,
    HalfLine.WeakCut g (X.cut i u).transported (Fusion.width i + |u|) C := by
  obtain ⟨K,hK,hg⟩ := row_gap hS D
  obtain ⟨B,hB⟩ := row_trains hS D R hc
  let F := Real.sqrt 2 * Scatter.spinFactor d * ‖S.V.act v‖
  have hF : 0 ≤ F := by unfold F Scatter.spinFactor; positivity
  have hp := spin_positive hS D
  refine ⟨_,one_le_mul_of_one_le_of_one_le (HalfLine.price_large
    ((square D hS (rank_bound site)).cellEnergy hc) 1 B).1 (show 1 ≤ K+F by linarith),fun i u => ?_⟩
  obtain ⟨T,hT,hb⟩ := hB i u
  have hu := scale_one i u
  have hw := (Fusion.width_pos i).le
  refine weak_of_gap (gap_mono (hg (ι i) i (R i) u m)
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+F) (by linarith))) (by linarith) hu
    (Channel.gateAt (matches_chart (R i) D hS (rank_bound i) (rank_bound site)) u).total hT hb
    (Channel.gate_fresh (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
      (spin_count hS) (register_positive hS (R i)) hp u m
      ((square D hS (rank_bound site)).cellEnergy hc) 1) (Rows.positive hv)
    (act_span _ v) ?_ (X.cut i u) (X.realizes i u)
  refine (normalizedHS_op_le _).trans ((register_norm hS (R i) v).trans ?_)
  exact mul_le_mul (by linarith) (le_add_of_nonneg_right (abs_nonneg u)) hw (by linarith)

variable (hS D R m) in
/-- An adjoint gap for the pairs of rows in the basis of the positive root, on one cell. -/
def PairGap : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : RowIndex d) (z : ℂ), z ∈ strip → 0 ≤ z.im →
  ∀ (L L' : Mat (ι i × ι i)) (M : Metric (rectangleRow hS D (R i)) (rectangleRow hS D (R i))
    z (conj z) L L'), L = pairLeft (R i) z → HalfLine.AdjointGap (cellGate M.site m)
      (fun a => siteL (unitScale ((R i).aux S hS (rank_bound i))) a +
        siteR (unitScale ((R i).aux S hS (rank_bound i))) a) (K * (Fusion.width i + |z.re|))

/-- With the gap for pairs, every double row is localized at the same scale. -/
theorem DoubleRows.weak (Y : DoubleRows hS D R hc g v) (hv : v ≠ 0) (hG : PairGap hS D R m)
    (hY : ∀ i z (hz : z ∈ strip), 0 ≤ z.im → Y.left i z hz = pairLeft (R i) z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i z (hz : z ∈ strip), 0 ≤ z.im →
      HalfLine.WeakCut g (Y.cut i z hz).transported (Fusion.width i + |z.re|) C := by
  obtain ⟨K,hK,hg⟩ := hG
  let B := endCost m (square D hS (rank_bound site)) c 4 (5^(2*((site.2+1)*d)))
  let F := 2 * (Real.sqrt 2 * Scatter.spinFactor d * ‖S.V.act v‖)
  have hF : 0 ≤ F := by unfold F Scatter.spinFactor; positivity
  refine ⟨_,one_le_mul_of_one_le_of_one_le (HalfLine.price_large
    ((square D hS (rank_bound site)).cellEnergy hc) 1 B).1 (show 1 ≤ K+F by linarith),
    fun i z hz h₀ => ?_⟩
  obtain ⟨T,hT,hb⟩ := root_train hS D (R i) hc hz (Y.metric i z hz)
  have hu := scale_one i z.re
  have hw := (Fusion.width_pos i).le
  have hl := hY i z hz h₀
  refine weak_of_gap (gap_mono (hg i z hz h₀ _ _ (Y.metric i z hz) hl)
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+F) (by linarith))) (by linarith) hu
    (fun a => ?_) hT hb
    (root_fresh hS D (R i) hc hz h₀ (Y.metric i z hz) hl) (Rows.positive hv)
    (pair_span _ v) ?_ (Y.cut i z hz) (Y.realizes i z hz)
  · have := root_rotates (hS:=hS) (D:=D) (R i) hz h₀ (Y.metric i z hz) hl (Pi.single a 1)
    simp only [LaxFamily.Rep.act_single] at this
    exact this
  · refine (normalizedHS_op_le _).trans ((norm_add_le _ _).trans ?_)
    have h₁ := (aux_norm_le ((unitScale ((R i).aux S hS (rank_bound i))).act v)).trans (register_norm hS (R i) v)
    have h₂ := (site_norm_le ((unitScale ((R i).aux S hS (rank_bound i))).act v)).trans (register_norm hS (R i) v)
    calc
      _ ≤ F * Fusion.width i := (add_le_add h₁ h₂).trans_eq (by unfold F; ring)
      _ ≤ _ := mul_le_mul (by linarith) (le_add_of_nonneg_right (abs_nonneg _)) hw (by linarith)

open HalfLine in
/-- All estimates of the rows for the cutoff argument, once the pairs have an adjoint gap. -/
theorem left_rows (X : Rows hS D R hc g v) (hv : v ≠ 0) (hG : PairGap hS D R m)
    (hR : DoubleRows.Separated R S v) :
    ∃ (Y : RowIndex d → ℂ → g.form.H) (C : ℝ), (X.family hv).Paired Y ∧
      LeftRows g (X.family hv) Y C := by
  obtain ⟨Y,hY⟩ := root_rows hS D R hc g v hv
  have hp := X.paired hv Y
  obtain ⟨C₁,h₁,hs⟩ := X.weak hv
  obtain ⟨C₂,h₂,hw⟩ := Y.weak hv hG hY
  obtain ⟨C₃,h₃,hz,ha,hd⟩ := X.increments hv
  obtain ⟨C₄,h₄,hi⟩ := Y.increment hv hY hR
  let C := C₁ + 2*C₂ + C₃ + C₄
  have c₁ : C₁ ≤ C := by unfold C; linarith
  have c₂ : 2*C₂ ≤ C := by unfold C; linarith
  have c₃ : C₃ ≤ C := by unfold C; linarith
  have c₄ : C₄ ≤ C := by unfold C; linarith
  have step {A : ℝ} (hA : A ≤ C) (i : RowIndex d) (x : ℝ) :
      allowance A (Fusion.width i+|x|) ≤ allowance C (Fusion.width i+|x|) :=
    mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have grow {A : ℝ} (hA : A ≤ C) (i : RowIndex d) (x : ℝ) :
      A*(Fusion.width i+|x|) ≤ C*(Fusion.width i+|x|) :=
    mul_le_mul_of_nonneg_right hA (zero_le_one.trans (scale_one i x))
  refine ⟨Rows.double Y,C,hp,h₁.trans c₁,fun i x => (hs i x).enlarge h₁ (scale_one i x) (grow c₁ i x),
    fun i x => (hz i x).trans (mul_le_mul_of_nonneg_right c₃ (Fusion.width_pos i).le),
    fun i x => (ha i x).trans (step c₃ i x),
    fun i x h hh hh' => (hd i x h hh hh').trans (mul_le_mul_of_nonneg_left (step c₃ i x) hh.le),?_⟩
  -- the estimate for a nonnegative imaginary part
  have key (i : RowIndex d) (x y : ℝ) (hy : Jet.Strip.edge x y ∈ strip) (h₀ : 0 ≤ y) :
      ∃ w, Rows.double Y i x - Rows.double Y i (Jet.Strip.edge x y) =
        w - g.equilibrium.T (-1) w ∧ WeakCut g w (Fusion.width i + |x|) C ∧
        ‖w‖ ≤ allowance C (Fusion.width i + |x|) := by
    have hx := Kpz.Profile.Cut.strip_real x
    have e₁ := Y.gradient hv hY i hx (by simp)
    have e₂ := Y.gradient hv hY i hy (by simpa using h₀)
    have w₁ := hw i x hx (by simp)
    have w₂ := hw i _ hy (by simpa using h₀)
    rw [Complex.ofReal_re] at w₁
    rw [Jet.Strip.edge_re] at w₂
    refine ⟨(Y.cut i _ hy).transported - (Y.cut i x hx).transported,?_,
      (w₂.sub w₁ h₂ (scale_one i x)).enlarge (by linarith) (scale_one i x) (grow c₂ i x),?_⟩
    · have hl : g.equilibrium.T (-1) ((Y.cut i _ hy).transported - (Y.cut i x hx).transported) =
          g.form.T (-1) (Y.cut i _ hy).transported - g.form.T (-1) (Y.cut i x hx).transported :=
        map_sub (g.form.T (-1)) _ _
      rw [hl]
      calc
        _ = (cellCharge hS D hc g v - Rows.double Y i (Jet.Strip.edge x y)) -
            (cellCharge hS D hc g v - Rows.double Y i x) := by abel
        _ = _ := by rw [e₁,e₂]; abel
    · rw [norm_sub_rev]
      exact (hi i x y hy h₀).trans (step c₄ i x)
  intro i x t ht
  have ht' := abs_lt.mp ht
  rcases le_total t 0 with h₀|h₀
  · exact key i x (-t/2) (by
      change |(Jet.Strip.edge x (-t/2)).im| < 1/2
      rw [Jet.Strip.edge_im,abs_lt]; constructor <;> linarith) (by linarith)
  · have hy : Jet.Strip.edge x (t/2) ∈ strip := by
      change |(Jet.Strip.edge x (t/2)).im| < 1/2
      rw [Jet.Strip.edge_im,abs_lt]; constructor <;> linarith
    have he : Jet.Strip.edge x (-t/2) = conj (Jet.Strip.edge x (t/2)) := by
      apply Complex.ext <;> simp [neg_div]
    rw [he,paired_conj hp i hy]
    exact key i x (t/2) hy (by linarith)

end Kpz.ThermalPressure.Kernel
