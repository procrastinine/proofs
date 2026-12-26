import Kpz.ThermalPressure.KernelWidth
import Kpz.ThermalPressure.JointRows
import Kpz.ThermalCurrent.LaxUnitary
import Kpz.ThermalTransport.RowProduct

/-!
# The commuting family of rectangular rows

For a rectangular physical spin the rows of all rectangular registers act
on one thermal Hilbert space. They are unitary, commute with each other,
with translations and with time evolution, and each changes the charge by
the gradient of its transported spin. Together with the holomorphic
kernels and their polynomial bound they form a row family, at any finite
temperature and for any finite flow in the hierarchy.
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

section
variable {d N : ℕ} [NeZero d] {G : LieAlg N} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {A : LaxFamily.Rep G ι} {R : Gate ι d} {C c L : ℝ}

omit [NeZero d] [Nonempty ι] in
lemma inverse_commutes {X : PairM ι (Fin d)} (h : Commute R.R X) : Commute (inverseGate R).R X := by
  change R.Rᴴ * X = X * R.Rᴴ
  calc
    _ = R.Rᴴ * (X * R.R) * R.Rᴴ := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,R.unit_right,Matrix.mul_one]
    _ = _ := by rw [← h.eq,← Matrix.mul_assoc,R.unit_left,Matrix.one_mul]

omit [Nonempty ι] in
/-- Only scalar register matrices commute with an absorbing gate. -/
lemma scalar_of_absorbs (h : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L) (X : Mat ι)
    (hx : Commute (auxHom ι (Fin d) X) R.R) : ∃ z : ℂ, X = z • 1 := by
  refine ⟨ntr X,sub_eq_zero.mp (hn_eq_zero ?_)⟩
  have hu (n : ℕ) (l : List (Fin n)) : Commute (auxHom ι (Cfg d n) X) (R.Ul l) := by
    refine Commute.list_prod_right _ _ fun Y hY => ?_
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hY
    have he := hx.map (thA j)
    rwa [thA_aux] at he
  have hd (n : ℕ) : (0:ℝ) < Fintype.card (Cfg d n) := Nat.cast_pos.mpr Fintype.card_pos
  have hb (n : ℕ) : hn (X - ntr X • 1) ≤ |C| * Real.exp (-(c*n/L)) * hn X := by
    have h₁ := h n (lI n) (lI_nodup n) (auxHom ι _ X)
      (fun _ _ _ _ => by rw [SU_E]; exact aux_site_comm _ _)
    have h₂ : (R.Ul (lI n))ᴴ * auxHom ι (Cfg d n) X * R.Ul (lI n) = auxHom ι _ X := by
      rw [Matrix.mul_assoc,(hu n _).eq,← Matrix.mul_assoc,(R.Ul_unitary _).1,Matrix.one_mul]
    have h₃ : auxHom ι (Cfg d n) X - siteHom ι _ (ptrA (auxHom ι (Cfg d n) X)) =
        auxHom ι _ (X - ntr X • 1) := by
      have he : ptrA (auxHom ι (Cfg d n) X) = ntr X • 1 := by
        ext a b
        simp only [ptrA,auxHom_apply,kronecker_apply,Matrix.smul_apply,ntr,
          Matrix.trace,Matrix.diag_apply,smul_eq_mul]
        rw [← Finset.sum_mul,mul_assoc]
      rw [he,map_smul,map_one,map_sub,map_smul,map_one]
    rw [h₂,h₃,length_lI] at h₁
    have h₄ : hn (auxHom ι (Cfg d n) (X - ntr X • 1)) ≤
        |C| * Real.exp (-(c*n/L)) * hn (auxHom ι (Cfg d n) X) :=
      h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le) (hn_nonneg _))
    have h₅ := pow_le_pow_left₀ (hn_nonneg _) h₄ 2
    rw [mul_pow _ (hn _),hn_sq_auxHom,hn_sq_auxHom,mul_left_comm] at h₅
    have h₆ := le_of_mul_le_mul_left h₅ (hd n)
    rw [← mul_pow] at h₆
    exact le_of_sq_le_sq h₆ (mul_nonneg (by positivity) (hn_nonneg _))
  have hl : Tendsto (fun n : ℕ => |C| * Real.exp (-(c*n/L)) * hn X) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => c*n/L) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc).atTop_div_const hL
    have h₂ := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).const_mul |C|).mul_const (hn X)
    simpa using h₂
  exact le_antisymm (ge_of_tendsto' hl hb) (hn_nonneg _)

/-- Absorption for the inverse of a gate that preserves a total spin. -/
lemma inverse_absorbs {T : Fin N → One d}
    (hr : ∀ i, Commute R.R (auxHom ι (Fin d) (A.T i) + siteHom ι (Fin d) (T i)))
    (h : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ (inverseGate R).Absorbs C' c' 1 := by
  have ht (i) : (auxHom ι (Fin d) (A.T i) + siteHom ι (Fin d) (T i)) - A.T i ⊗ₖ (1 : One d) ∈
      Reach.lower A.T (fun _ => 1) d 1 := by
    rw [auxHom_apply,add_sub_cancel_left]
    exact Reach.lower_mem A.T (w:=[]) (by simp [Reach.degree]) (T i)
  have rel : Reach.Triangular (inverseGate R) A.T (fun _ => 1)
      (fun i => auxHom ι (Fin d) (A.T i) + siteHom ι (Fin d) (T i))
      (fun i => auxHom ι (Fin d) (A.T i) + siteHom ι (Fin d) (T i)) :=
    ⟨fun i => (inverse_commutes (hr i)).eq,ht,ht⟩
  refine rel.absorbs A.herm (fun X hx => A.irred X (fun i => (hx i).eq)) fun Z hz => ?_
  refine scalar_of_absorbs h hc hL Z ?_
  have he := inverse_commutes (R:=inverseGate R) hz.symm
  change Commute R.Rᴴᴴ _ at he
  rw [conjTranspose_conjTranspose] at he
  exact he.symm

end

section
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {A : LaxFamily.Rep G ι} {B : LaxFamily.Rep G κ}
  {J I J' I' K L : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I']
  [Fintype K] [Fintype L]
  {P : PairSpectrum A V J} {C : Coordinates J I}
  {P' : PairSpectrum B V J'} {C' : Coordinates J' I'}
  {E : PairSpectrum A B K} {D : Coordinates K L}

theorem channel_unitary (h : C.Matches P) (hp : Phases C)
    (hn : 0 < N) (ha : 0 < A.cT) (hv : 0 < V.cT) (hc : Periodic.width c + 1 ≤ m)
    {g : GibbsLimit (Q.cellEnergy hc) 1} {q : One (d^m)} {M : Mat ι} {u : ℝ}
    {X : g.PhysicalCut q} (hx : Realizes (cellGate (Channel.gate P C u) m) M X) :
    X.T ∈ unitary (g.form.H →L[ℂ] g.form.H) := by
  have hr := (Channel.gateAt h u).total
  obtain ⟨M₁,c₁,hm₁,hc₁,h₁⟩ := Reach.spin_absorption (A:=A) (V:=V) hr
    ((Channel.gateAt h u).nonscalar (Channel.gate P C u).unit_left hn ha hv)
  have h₂ := Reach.cell_absorbs h₁ hm₁.le m
  have hm : 0 < c₁*m := mul_pos hc₁ (Nat.cast_pos.mpr (NeZero.pos m))
  obtain ⟨M₂,c₂,hm₂,hc₂,h₃⟩ := inverse_absorbs (A:=A)
    (fun i => rotate_group (hr i) m) h₂ hm zero_lt_one
  obtain ⟨T,_⟩ := (Channel.intertwines Q h hp u).train hc
  have hle : min (c₁*m) c₂ ≤ c₁*m ∧ min (c₁*m) c₂ ≤ c₂ := ⟨min_le_left _ _,min_le_right _ _⟩
  refine hx.unitary T (M:=max M₁ M₂) (c:=min (c₁*m) c₂) (L:=1) ?_ ?_ (lt_min hm hc₂) zero_lt_one
  · intro n l hl Y hY
    refine (h₂ n l hl Y hY).trans (mul_le_mul_of_nonneg_right ?_ (hn_nonneg _))
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (hm₁.le.trans (le_max_left _ _))
    rw [div_one,div_one]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hle.1 (Nat.cast_nonneg _))
  · intro n l hl Y hY
    refine (h₃ n l hl Y hY).trans (mul_le_mul_of_nonneg_right ?_ (hn_nonneg _))
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (hm₁.le.trans (le_max_left _ _))
    rw [div_one,div_one]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hle.2 (Nat.cast_nonneg _))

theorem channel_commute (h : C.Matches P) (hp : Phases C)
    (h' : C'.Matches P') (hp' : Phases C') (e : D.Matches E) (ep : Phases D)
    (hc : Periodic.width c + 1 ≤ m) {g : GibbsLimit (Q.cellEnergy hc) 1} {q : One (d^m)}
    {M : Mat ι} {M' : Mat κ} {u w : ℝ} {X Y : g.PhysicalCut q}
    (hx : Realizes (cellGate (Channel.gate P C u) m) M X)
    (hy : Realizes (cellGate (Channel.gate P' C' w) m) M' Y) : Commute X.T Y.T := by
  obtain ⟨T,_⟩ := (Channel.intertwines Q h hp u).train hc
  obtain ⟨T',_⟩ := (Channel.intertwines Q h' hp' w).train hc
  refine GibbsLimit.PhysicalCut.row_commute T T' X Y hx.action hy.action ?_
  apply Trow_comm_of_TcU
  have hu := E.op_unitary (Channel.unit D (u-w))
  have hs := Channel.swaps h hp h' hp' e ep u w m
  refine TcU_comm_of_interchange _ _ (E.op (D.raw (u-w))) hu.1 hu.2 ?_
  rw [Laurent.eA1_left,Laurent.eB1_right]
  change auxHom (ι × κ) _ _ * _ = _ * auxHom (ι × κ) _ _ at hs
  rw [hs,Matrix.mul_assoc,← map_mul,hu.2,map_one,Matrix.mul_one]

end

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  (R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1))
  {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m)
  (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1) (v : Fin n → ℝ)

/-- The charge of one cell, as a vector of the thermal Hilbert space. -/
def cellCharge : g.form.H := g.form.embed (spinDensity (cellSpin ((spin hS D).act v) m))

/-- Unitary cuts for the rows of all rectangles at all real rapidities. -/
structure Rows where
  cut : ∀ (_ : RowIndex d) (_ : ℝ), g.PhysicalCut (cellSpin ((spin hS D).act v) m)
  realizes : ∀ i u, Realizes (cellGate (rowGate (rectangleRow hS D (R i)) u) m)
    ((unitScale ((R i).aux S hS (rank_bound i))).act v) (cut i u)

variable {v}

theorem rows_exist (hv : v ≠ 0) : Nonempty (Rows hS D R hc g v) := by
  have hp := spin_positive hS D
  choose X hX _ using fun (i : RowIndex d) (u : ℝ) => Channel.physical_cut
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site)) (spin_count hS)
    (register_positive hS (R i)) hp hc g ((spin hS D).act_ne_zero hp v hv) u
  exact ⟨X,hX⟩

namespace Rows
variable {hS D R hc g} (X : Rows hS D R hc g v)

lemma positive (hv : v ≠ 0) : 0 < g.susceptibility (cellSpin ((spin hS D).act v) m) :=
  g.susceptibility_positive _ (cellSpin_trace ((spin hS D).ntr_act v))
    (cellSpin_ne_zero ((spin hS D).ntr_act v) ((spin hS D).act_ne_zero (spin_positive hS D) v hv))

lemma row_gradient (hv : v ≠ 0) (i : RowIndex d) (u : ℝ) :
    cellCharge hS D hc g v - (X.cut i u).T (cellCharge hS D hc g v) =
      (X.cut i u).transported - g.form.T (-1) (X.cut i u).transported := by
  have hr := rotate_group (ThermalVertex.rotates_act (Channel.gateAt
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site)) u).total v) m
  have h := ((X.cut i u).row (X.realizes i u).action).gradient hr
    (GibbsLimit.PhysicalCut.limit_transported (positive hv) (X.realizes i u))
  change (X.cut i u).T _ = _ at h
  rw [cellCharge,h]
  abel

/-- The kernels of the transported spins, with their polynomial bound. -/
theorem kernels (hv : v ≠ 0) :
    ∃ K : ∀ i, StripKernel (fun x y => ⟪(X.cut i x).transported,(X.cut i y).transported⟫_ℂ),
      ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ i, ∀ z ∈ strip,
        ‖(K i).K (conj z) z‖ ≤ C*(Fusion.width i/(1-2*|z.im|))^p := by
  have hp := spin_positive hS D
  have hv₀ := (spin hS D).act_ne_zero hp v hv
  have hk (i : RowIndex d) := spin_kernel
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site))
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site))
    (matches_chart (R i) (R i) hS (rank_bound i) (rank_bound i))
    (phases (R i) (R i) hS (rank_bound i) (rank_bound i))
    (rectangle_reflective hS D (R i)) (rectangle_reflective hS D (R i))
    (spin_count hS) (register_positive hS (R i)) (register_positive hS (R i)) hp hc g hv₀ hv₀
    (X.realizes i) (X.realizes i)
  choose K _ using hk
  refine ⟨K,3^d * 2 * Scatter.spinFactor d^2 * ‖S.V.act v‖ * ‖S.V.act v‖,
    by unfold Scatter.spinFactor; positivity,2*d+2,fun i z hz => ?_⟩
  exact rectangle_bound hS D (R i) hc g hv hv (X.realizes i) (X.realizes i) (K i) hz

lemma commute (i : RowIndex d) (u : ℝ) (j : RowIndex d) (w : ℝ) :
    Commute (X.cut i u).T (X.cut j w).T :=
  channel_commute (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site))
    (matches_chart (R j) D hS (rank_bound j) (rank_bound site))
    (phases (R j) D hS (rank_bound j) (rank_bound site))
    (matches_chart (R i) (R j) hS (rank_bound i) (rank_bound j))
    (phases (R i) (R j) hS (rank_bound i) (rank_bound j)) hc (X.realizes i u) (X.realizes j w)

lemma compresses (i : RowIndex d) (u : ℝ) :
    (rowTrain (rectangleRow hS D (R i)) hc u).Compresses g (X.cut i u).T := by
  have hf := Channel.gate_fresh (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (spin_count hS) (register_positive hS (R i)) (spin_positive hS D) u m
    ((square D hS (rank_bound site)).cellEnergy hc) 1
  exact Train.compresses _ hf.buffered ((X.cut i u).row (X.realizes i u).action)

/-- The rectangular rows at finite temperature. -/
def family (hv : v ≠ 0) :
    Joint.RowFamily g.equilibrium (cellCharge hS D hc g v) d where
  R i u := (X.cut i u).T
  b i u := (X.cut i u).transported
  unit i u := channel_unitary (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site)) (spin_count hS)
    (register_positive hS (R i)) (spin_positive hS D) hc (X.realizes i u)
  rows := X.commute
  spatial i u k := ContinuousLinearMap.ext fun x => ((X.cut i u).spatial k x).symm
  time i u t := (X.cut i u).commute t
  gradient i u := X.row_gradient hv i u
  K := (X.kernels hv).choose
  bound := (X.kernels hv).choose_spec

end Rows

end Kpz.ThermalPressure.Kernel
