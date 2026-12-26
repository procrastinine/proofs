import Kpz.ThermalPressure.KernelFamily

/-!
# End terms of a row, uniformly in the rapidity and the width

The energy of a train is changed only near its two ends. The change is a
polynomial in derivatives of the gate with respect to the rapidity. A gate
that extends to a strip with a bounded norm has bounded derivatives by
Cauchy's estimate, and for a fixed physical spin the norm on the strip is
bounded by a constant that does not depend on the rectangular register. The
poles of the gate of a wide rectangle are far from the real axis, so the
strip can be taken as wide as the rectangle, up to a constant. The end terms
are then at most a constant over the width.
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

namespace Kpz.ThermalPressure.Kernel

section
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The size of all derivatives through order `m + 1` of a function bounded by `M` on a strip of
half width `1/q`. -/
def jetCost (m : ℕ) (q M : ℝ) : ℝ := (m+1).factorial * q^(m+1) * M

variable (m Q c) in
/-- The bound on the end terms of a row whose gate is bounded by `M` on a strip of half width
`1/q`. -/
def endCost (q M : ℝ) : ℝ :=
  chargeCost Q m c * (2^m * (1+jetCost m q M) * jetCost m q M)

section
open scoped Matrix.Norms.Operator

omit [DecidableEq ι] in
lemma jet_iterate (f : ℝ → Mat ι) (i : ℕ) : BoundaryRow.jet f i = deriv^[i] f 0 := by
  rw [BoundaryRow.jet,iteratedDeriv_eq_iterate]
  rfl

end

omit [NeZero d] [NeZero m] in
lemma jet_bound {K : ℂ → Term ι d} {q w M : ℝ} (hq : 1 ≤ q) (hw : 1 ≤ w) (hm : 0 ≤ M)
    (ha : ∀ z : ℂ, |z.im| ≤ w/q → DifferentiableAt ℂ K z) (hb : ∀ z : ℂ, |z.im| ≤ w/q → ‖K z‖ ≤ M)
    (u : ℝ) {i : ℕ} (hi : i ≤ m) :
    ‖BoundaryRow.jet (displaced K u) (i+1)‖ ≤ jetCost m q M / w := by
  have hq₀ : 0 < q := by linarith
  have hw₀ : 0 < w := by linarith
  have hr : 0 < w/q := by positivity
  have hz (z : ℂ) (hz : z ∈ Metric.closedBall (u:ℂ) (w/q)) : |z.im| ≤ w/q := by
    have h := (Complex.abs_im_le_norm (z-u)).trans (mem_closedBall_iff_norm.mp hz)
    simpa using h
  have hc : DiffContOnCl ℂ K (Metric.ball (u:ℂ) (w/q)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact fun z h => (ha z (hz z h)).differentiableWithinAt
  have ho : IsOpen {z : ℂ | |z.im| < w/q} :=
    isOpen_lt (Complex.continuous_im.abs) continuous_const
  have hu : AnalyticAt ℂ K u := DifferentiableOn.analyticAt
    (s:={z : ℂ | |z.im| < w/q}) (fun z h => (ha z (le_of_lt h)).differentiableWithinAt)
    (ho.mem_nhds (by simpa using hr))
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (i+1) hr hc
    (fun z h => hb z (hz z (Metric.sphere_subset_closedBall h)))
  rw [jet_iterate,← iteratedDeriv_eq_iterate,displaced_jet hu,norm_smul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul]
  refine h.trans ?_
  have h₂ : ((i+1).factorial:ℝ) ≤ (m+1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.succ_le_succ hi)
  have h₃ : q^(i+1) ≤ q^(m+1) := pow_le_pow_right₀ hq (Nat.succ_le_succ hi)
  have h₄ : w ≤ w^(i+1) := le_self_pow₀ hw (Nat.succ_ne_zero i)
  calc
    _ = (i+1).factorial * q^(i+1) * M / w^(i+1) := by rw [div_pow]; field_simp
    _ ≤ _ := by unfold jetCost; gcongr

/-- A train with fixed ends whose end terms are controlled by the gate on a strip. They are
inversely proportional to the width of the strip. -/
theorem bounded_train [Nonempty ι] {R : Gate ι d} {K : ℂ → Term ι d} {q w M : ℝ} (hq : 1 ≤ q)
    (hw : 1 ≤ w) (hm : 0 ≤ M) {u : ℝ} (h : Displacement.Intertwines Q R (displaced K u))
    (ha : ∀ z : ℂ, |z.im| ≤ w/q → DifferentiableAt ℂ K z) (hb : ∀ z : ℂ, |z.im| ≤ w/q → ‖K z‖ ≤ M)
    (hc : Periodic.width c + 1 ≤ m) :
    ∃ T : Train (Q.cellEnergy hc) (cellGate R m), T.FixedEnds ∧ T.B ≤ endCost m Q c q M / w := by
  have hj (i : ℕ) (hi : i ≤ m) := jet_bound hq hw hm ha hb u hi
  obtain ⟨T,hT,hC⟩ := (h.relation (Nat.le_of_succ_le hc)).train_data (η:=Q.cellEnergy hc) rfl
  let E := endpointTangent Q R (displaced K u) m c
  refine ⟨T,⟨fun b => Train.herm (Complex.I • (if b then E * (cellGate R m).Rᴴ
    else (cellGate R m).Rᴴ * E)),fun n b => ?_⟩,?_⟩
  · rw [hC n b]
    change _ = thA (endSite b n) (Train.herm (Complex.I • (if b then E * (cellGate R m).Rᴴ
      else (cellGate R m).Rᴴ * E)))
    simp only [Train.herm,map_smul,map_add,thA_conjTranspose,conjTranspose_smul]
    rfl
  · rw [hT]
    have hd : BoundedJets m (deriv (displaced K u)) (jetCost m q M / w) := by
      intro i hi
      rw [jet_deriv]
      exact hj i hi
    refine (h.tangent_bound (Nat.le_of_succ_le hc)
      (BoundedJets.source_bound h.smooth (h.unitary 0) hw hd)).trans_eq ?_
    rw [endCost]
    ring

end

section
variable {J I : Type*} [Fintype J] [Fintype I] {C : Coordinates J I}

lemma phase_norm {k : ℤ} (hk : 2 ≤ k) {z : ℂ} (hz : -((k:ℝ)/4) ≤ z.im) :
    ‖rationalPhase (-(k:ℝ)) z‖ ≤ 5 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hi : (z + tip*k).im = z.im + k/2 := by
    have : tip * (k:ℂ) = ((k/2:ℝ):ℂ) * Complex.I := by unfold tip; push_cast; ring
    rw [this]; simp
  have hl : (k:ℝ)/4 ≤ ‖z + tip*k‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [hi]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have hs : ‖z - tip*k‖ ≤ 5 * ‖z + tip*k‖ := by
    have he : z - tip*k = (z + tip*k) - Complex.I*k := by unfold tip; ring
    have hn : ‖Complex.I*(k:ℂ)‖ = k := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,abs_of_nonneg (by linarith)]
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [hn]; linarith
  rw [phase_negative,norm_div,div_le_iff₀ (by linarith)]
  exact hs

omit [Fintype J] in
/-- The number of phases is bounded by the size of the physical spin. If no pole is closer to the
real axis than `w/2`, then the product of the phases is bounded at the distance `w/4`. -/
lemma raw_wide (hp : Phases C) {t k : ℕ} (hc : ∀ j i, C.pos j i ≤ t) (hk : Fintype.card I ≤ k)
    {w : ℝ} (hw : ∀ j i, ∀ n < C.pos j i, w ≤ -C.diff i n) {z : ℂ} (hz : -(w/4) ≤ z.im) (j : J) :
    ‖rawComplex C z j‖ ≤ 5^(t*k) := by
  rw [rawComplex,norm_prod]
  have h (i : I) : ‖∏ n ∈ range (C.pos j i), rationalPhase (C.diff i n) z‖ ≤ 5^t := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _n ∈ range (C.pos j i), (5:ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n hn => by
        obtain ⟨l,hl,he⟩ := hp j i n (mem_range.mp hn)
        have h₁ := hw j i n (mem_range.mp hn)
        rw [he,neg_neg] at h₁
        rw [he]; exact phase_norm hl (by linarith)
      _ = 5^(C.pos j i) := by rw [prod_const,card_range]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hc j i)
  calc
    _ ≤ ∏ _i : I, (5:ℝ)^t := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i
    _ = 5^(t*Fintype.card I) := by rw [prod_const,card_univ,← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hk)

omit [Fintype J] in
lemma raw_norm (hp : Phases C) {t k : ℕ} (hc : ∀ j i, C.pos j i ≤ t) (hk : Fintype.card I ≤ k)
    {z : ℂ} (hz : -(1/2) ≤ z.im) (j : J) : ‖rawComplex C z j‖ ≤ 5^(t*k) :=
  raw_wide hp hc hk (w := 2) (fun j i n hn => by
    obtain ⟨l,hl,he⟩ := hp j i n hn
    rw [he,neg_neg]; exact_mod_cast hl) (by linarith) j

omit [Fintype J] in
lemma raw_regular (hp : Phases C) {w : ℝ} (hw : ∀ j i, ∀ n < C.pos j i, w ≤ -C.diff i n) {z : ℂ}
    (hz : -(w/4) ≤ z.im) (j : J) : DifferentiableAt ℂ (fun z => rawComplex C z j) z := by
  unfold rawComplex
  refine DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_finsetProd fun n hn => ?_
  obtain ⟨l,hl,he⟩ := hp j i n (mem_range.mp hn)
  have h₁ := hw j i n (mem_range.mp hn)
  rw [he,neg_neg] at h₁
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hn : z + tip*l ≠ 0 := by
    intro h
    have h₂ := congrArg Complex.im h
    have h₃ : tip * (l:ℂ) = ((l/2:ℝ):ℂ) * Complex.I := by unfold tip; push_cast; ring
    rw [h₃] at h₂
    simp at h₂
    linarith
  rw [he,phase_negative]
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - tip*l) z).div
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z + tip*l) z) hn

variable {N d : ℕ} {G : LieAlg N} {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A : LaxFamily.Rep G ι} {V : LaxFamily.Rep G κ}

lemma gate_differentiable (P : PairSpectrum A V J) (hp : Phases C) {z : ℂ} (hz : |z.im| ≤ 1/2) :
    DifferentiableAt ℂ (spectralGate P C) z := by
  unfold spectralGate PairSpectrum.op
  exact DifferentiableAt.fun_sum fun j _ =>
    ((hp.regular (Or.inr hz) j).2.differentiableAt).smul_const _

lemma gate_wide (P : PairSpectrum A V J) (hp : Phases C) {w : ℝ}
    (hw : ∀ j i, ∀ n < C.pos j i, w ≤ -C.diff i n) {z : ℂ} (hz : -(w/4) ≤ z.im) :
    DifferentiableAt ℂ (spectralGate P C) z := by
  unfold spectralGate PairSpectrum.op
  exact DifferentiableAt.fun_sum fun j _ => (raw_regular hp hw hz j).smul_const _

end

section
variable {n d a b s m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  (R : RectangleModule ι d a s) (D : RectangleModule κ d b m) (ha : a ≤ d) (hb : b ≤ d)

/-- The poles of the gate of two rectangles are at a distance from the real axis of the order of
the width of the first one. -/
lemma chart_depth (hs : 1 ≤ s) (hm : 1 ≤ m) : ∀ j i, ∀ n < (chart R D hS ha hb).pos j i,
    (s:ℝ)/m ≤ -(chart R D hS ha hb).diff i n := by
  intro j i n hn
  have hp := (data R D hS ha hb).bounded j i
  have hn' : n < (data R D hS ha hb).m j i := hn
  have h₁ : (n:ℝ) + 1 ≤ s := by exact_mod_cast (show n+1 ≤ s by omega)
  have h₂ : (n:ℝ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
  have hh : (1:ℝ) ≤ (data R D hS ha hb).ρ ⬝ᵥ (data R D hS ha hb).roots.γ i := by
    change (1:ℝ) ≤ Sectors.halfSum d ⬝ᵥ (Levi.roots d a b).γ i
    rw [Levi.height]
    exact_mod_cast (Levi.height_bounds i).1
  have he : (chart R D hS ha hb).diff i n = -((s : ℝ) + m +
      (data R D hS ha hb).ρ ⬝ᵥ (data R D hS ha hb).roots.γ i - 2*n - 1) :=
    (data R D hS ha hb).axis_diff i n
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [he,neg_neg,div_le_iff₀ (by linarith)]
  rcases le_or_gt (m:ℝ) s with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm')]
  · nlinarith

end

section
variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  (R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1))
  {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m)

/-- **Weak end terms of wide rows.** Over a fixed rectangular spin there is a train for a cell of
rows whose end terms are at most a constant over the width of the rectangle. The constant does not
depend on the rectangle, on its register or on the rapidity. -/
theorem wide_train : ∃ B : ℝ, 0 < B ∧ ∀ {a s : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (R : RectangleModule κ d a s) (ha : a ≤ d) (_ : 1 ≤ s) (u : ℝ),
    ∃ T : Train ((square D hS (rank_bound site)).cellEnergy hc)
      (cellGate (Channel.gate (spectrum R D hS ha (rank_bound site))
        (chart R D hS ha (rank_bound site)) u) m), T.FixedEnds ∧ T.B ≤ B/s := by
  let q : ℝ := 4*((site.2+1:ℕ):ℝ)
  have hq : 1 ≤ q := by
    have : (1:ℝ) ≤ ((site.2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
    unfold q; linarith
  let E := endCost m (square D hS (rank_bound site)) c q (5^((site.2+1)*d))
  have hE : 0 ≤ E := by
    have := chargeCost_nonneg (Q:=square D hS (rank_bound site)) (m:=m) c
    unfold E endCost jetCost; positivity
  refine ⟨E+1,by linarith,fun {a s} κ _ _ _ R ha hs u => ?_⟩
  let h := matches_chart R D hS ha (rank_bound site)
  let hp := phases R D hS ha (rank_bound site)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hw := chart_depth hS R D ha (rank_bound site) hs (Nat.succ_pos _)
  have hz (z : ℂ) (hz : |z.im| ≤ s/q) : -((s:ℝ)/((site.2+1:ℕ):ℝ)/4) ≤ z.im := by
    have h₁ : (s:ℝ)/((site.2+1:ℕ):ℝ)/4 = s/q := by unfold q; rw [div_div,mul_comm (4:ℝ)]
    rw [h₁]; exact (abs_le.mp hz).1
  obtain ⟨T,hT,hB⟩ := bounded_train hq hs' (by positivity) (Channel.intertwines _ h hp u)
    (fun z h => gate_wide _ hp hw (hz z h))
    (fun z h => spectral_norm _ (by positivity) (raw_wide hp
      (fun j k => ((data R D hS ha (rank_bound site)).bounded j k).trans
        (min_le_right _ _)) (axis_count d _ _) hw (hz z h))) hc
  exact ⟨T,hT,hB.trans (by gcongr; linarith)⟩

/-- One bound for the end terms of all rows over a rectangular spin. -/
theorem row_trains : ∃ B : ℝ, ∀ (i : RowIndex d) (u : ℝ),
    ∃ T : Train ((square D hS (rank_bound site)).cellEnergy hc)
      (cellGate (rowGate (rectangleRow hS D (R i)) u) m), T.FixedEnds ∧ T.B ≤ B := by
  obtain ⟨B,hB,h⟩ := wide_train hS D hc
  refine ⟨B,fun i u => ?_⟩
  obtain ⟨T,hT,hb⟩ := h (R i) (rank_bound i) (Nat.succ_pos _) u
  exact ⟨T,hT,hb.trans (div_le_self hB.le (by exact_mod_cast Nat.succ_pos _))⟩

end

end Kpz.ThermalPressure.Kernel
