import Kpz.ThermalPressure.KernelAdjoint

/-!
# Composition of transported local vectors

A unitary gate moves every local vector to a limit of local vectors. If two
gates have this property, so does the gate that applies one after the
other. In this form the property passes to products of any number of rows,
and the overlap of two transported vectors is still an expectation at one
common cut.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {d : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype γ] [DecidableEq γ] [Nonempty γ] {η : Bond d} {β : ℝ}

/-- A series on growing intervals that approximates the vector `x`. -/
def Carried (G : GibbsLimit η β) (W : ∀ n : ℕ, Joint α d (edges n+1)) (x : G.form.H) : Prop :=
  ∃ v : ℕ → Loc d, LocalApproximation η β W v ∧
    Tendsto (fun k => G.form.embed (v k)) atTop (𝓝 x)

/-- The sweep of a gate acts on every local vector by the operator `U`. -/
def Moves (G : GibbsLimit η β) (R : Gate α d) (U : G.form.H →L[ℂ] G.form.H) : Prop :=
  ∀ a : Loc d, Carried G (fullSweep R a) (U (G.form.embed a))

variable {G : GibbsLimit η β} {R : Gate α d} {S : Gate γ d}
  {U W : G.form.H →L[ℂ] G.form.H}

omit [Nonempty α] in
lemma moves_of_buffered (h : Buffered η β R)
    (hu : ∀ a, Tendsto (fun k => G.form.embed (finiteSweep R a k)) atTop (𝓝 (U (G.form.embed a)))) :
    Moves G R U := fun a => ⟨finiteSweep R a,h a,hu a⟩

omit [Nonempty α] in
lemma Carried.of_dense {W : ∀ n : ℕ, Joint α d (edges n+1)} {x : G.form.H}
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : Loc d, ‖G.form.embed v - x‖ ≤ ε ∧ ∀ᶠ n in atTop,
      (gibbs (free η α (edges n)) β
        ((W n - siteBox α n v)ᴴ * (W n - siteBox α n v))).re ≤ ε) : Carried G W x := by
  choose v hv hw using fun k : ℕ => h (1/((k:ℝ)+1)) (by positivity)
  refine ⟨v,fun ε hε => ?_,?_⟩
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with k hk
    filter_upwards [hw k] with n hn
    exact hn.trans (le_of_lt hk)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hv tendsto_one_div_add_atTop_nhds_zero_nat

omit [Nonempty γ] in
lemma sweep_square (T : Train η S) (β : ℝ) (n : ℕ) (X : Joint (α × γ) d (edges n+1))
    [Nonempty γ] :
    (gibbs (free η (α × γ) (edges n)) β ((turnBy (eB2 α S.Ug)ᴴ X)ᴴ * turnBy (eB2 α S.Ug)ᴴ X)).re ≤
      comparison η β T.B * (comparison η β T.B *
        (gibbs (free η (α × γ) (edges n)) β (Xᴴ * X)).re) := by
  let U : Joint (α × γ) d (edges n+1) := eB2 α S.Ug
  have hu : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simp only [U,← eB2_conjTranspose,← map_mul,S.Ug_unitary.1,S.Ug_unitary.2,map_one,and_self]
  have hf : eB2 α (free η γ (edges n)) = free η (α × γ) (edges n) := eB2_site _
  have hs : SemiconjBy U (free η (α × γ) (edges n) + eB2 α (T.C (edges n) false))
      (free η (α × γ) (edges n) + eB2 α (T.C (edges n) true)) := by
    have := (T.slide (edges n)).map (eB2 α)
    rwa [map_add,map_add,hf] at this
  have hm : (turnBy Uᴴ X)ᴴ * turnBy Uᴴ X = Uᴴ * (Xᴴ * X) * U := by
    simp only [turnBy,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hu.2,Matrix.one_mul]
  have h₁ := (T.local_term (edges n) false).right α
  have h₂ := (T.local_term (edges n) true).right α
  have h₃ : (gibbs (free η (α × γ) (edges n)) β ((turnBy Uᴴ X)ᴴ * turnBy Uᴴ X)).re ≤
      comparison η β T.B * (gibbs (free η (α × γ) (edges n) + eB2 α (T.C (edges n) false)) β
        ((turnBy Uᴴ X)ᴴ * turnBy Uᴴ X)).re := by
    refine (Auxiliary.second_moment _ _ β _ (h₁.hermitian η) (free_herm η)).trans ?_
    have hp := gibbs_nonneg _ (turnBy Uᴴ X) β (h₁.hermitian η)
    unfold comparison
    gcongr
    · exact h₁.relative_inv _ _
    · exact h₁.relative_norm _ _
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (comparison_nonneg η β T.B))
  rw [hm,slide_gibbs β _ hu.1 hu.2 hs]
  exact h₂.compare η β X

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma gibbs_two {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}
    (hh : Hᴴ = H) (β : ℝ) (X Y : Matrix ι ι ℂ) :
    (gibbs H β ((X+Y)ᴴ * (X+Y))).re ≤
      2*(gibbs H β (Xᴴ * X)).re + 2*(gibbs H β (Yᴴ * Y)).re := by
  have h := gibbs_nonneg H (X-Y) β hh
  have he : (X+Y)ᴴ * (X+Y) + (X-Y)ᴴ * (X-Y) = (2:ℂ) • (Xᴴ * X) + (2:ℂ) • (Yᴴ * Y) := by
    rw [conjTranspose_add,conjTranspose_sub,two_smul,two_smul]
    noncomm_ring
  have hg := congrArg (fun A => (gibbs H β A).re) he
  simp only [gibbs_add,gibbs_smul,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] at hg
  linarith

omit [Nonempty α] [Nonempty γ] in
lemma joined_sweep (a : Loc d) (n : ℕ) : fullSweep (joinGate R S) a n =
    turnBy (eB2 α S.Ug)ᴴ (eA2 γ (fullSweep R a n)) := by
  have hu : (joinGate R S).Ug (r:=edges n+1) = eA2 γ R.Ug * eB2 α S.Ug := by
    rw [joinGate_Ug,Laurent.join,eA2_left,eB2_right]
  have hs : siteBox (α × γ) n a = eA2 γ (siteBox α n a) := (eA2_site _).symm
  rw [fullSweep,hu,hs,fullSweep,turnBy,conjTranspose_conjTranspose,conjTranspose_mul,map_mul,map_mul,
    eA2_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem Moves.join (T : Train η S) (hr : Moves G R U) (hs : Moves G S W) :
    Moves G (joinGate R S) (W ∘L U) := by
  intro a
  obtain ⟨v,hv,hv'⟩ := hr a
  refine Carried.of_dense fun ε hε => ?_
  let K := comparison η β T.B
  have hK : 0 ≤ K := comparison_nonneg η β T.B
  let δ := min (ε/(4*(K*K+1))) (ε/(2*(‖W‖+1)))
  have hW : 0 ≤ ‖W‖ := norm_nonneg _
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨m,hm,hm'⟩ := ((hv.eA γ δ hδ).and (Metric.tendsto_nhds.mp hv' δ hδ)).exists
  obtain ⟨w,hw,hw'⟩ := hs (v m)
  obtain ⟨l,hl,hl'⟩ := ((hw.eB α (ε/4) (by positivity)).and
    (Metric.tendsto_nhds.mp hw' (ε/2) (by positivity))).exists
  refine ⟨w l,?_,?_⟩
  · rw [dist_eq_norm] at hm' hl'
    have h₁ : ‖W (G.form.embed (v m)) - W (U (G.form.embed a))‖ ≤ ε/2 := by
      rw [← map_sub]
      refine (W.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        (hm'.le.trans (min_le_right _ _)) hW).trans ?_)
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (G.form.embed (w l)) (W (G.form.embed (v m)))
      (W (U (G.form.embed a)))
    change ‖G.form.embed (w l) - W (U (G.form.embed a))‖ ≤ ε
    linarith
  filter_upwards [hm,hl] with n hn hn'
  have he : fullSweep (joinGate R S) a n - siteBox (α × γ) n (w l) =
      turnBy (eB2 α S.Ug)ᴴ (eA2 γ (fullSweep R a n) - siteBox (α × γ) n (v m)) +
      (eB2 α (fullSweep S (v m) n) - siteBox (α × γ) n (w l)) := by
    have hs : siteBox (α × γ) n (v m) = eB2 α (siteBox γ n (v m)) := (eB2_site _).symm
    have ht : turnBy (eB2 α S.Ug)ᴴ (siteBox (α × γ) n (v m)) = eB2 α (fullSweep S (v m) n) := by
      rw [hs,turnBy,conjTranspose_conjTranspose,fullSweep,map_mul,map_mul,eB2_conjTranspose]
    rw [joined_sweep,← ht,turnBy,turnBy,turnBy,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  refine (gibbs_two (free_herm η) β _ _).trans ?_
  have h₁ := sweep_square T β n (eA2 γ (fullSweep R a n) - siteBox (α × γ) n (v m))
  have h₂ : K*(K*(gibbs (free η (α × γ) (edges n)) β
      ((eA2 γ (fullSweep R a n) - siteBox (α × γ) n (v m))ᴴ *
        (eA2 γ (fullSweep R a n) - siteBox (α × γ) n (v m)))).re) ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hn.trans (min_le_left _ _)) hK) hK).trans ?_
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hK hK]
  have h₃ := h₁.trans h₂
  linarith

/-- The overlap of two transported local vectors, for any two gates that move local vectors. -/
theorem carried_overlap (T : Train η (joinGate R S)) (T₂ : Train η S) {M : PairM α γ}
    (h : Swaps M R.R S.R) (hm : Mᴴ * M = 1) {x y : Loc d} {X Y : G.form.H}
    (h₁ : Carried G (fullSweep R x) X) (h₂ : Carried G (fullSweep S y) Y) :
    Tendsto (fun n => gibbs (T.centre n) β
      ((leftSeen R S M n (box η β x n))ᴴ * rightSeen R S n (box η β y n)))
      atTop (𝓝 ⟪X,Y⟫_ℂ) := by
  obtain ⟨v,h₁,hx⟩ := h₁
  obtain ⟨w,h₂,hy⟩ := h₂
  have hm' : Mᴴᴴ * Mᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hm
  have ha := swept_approximates T (left_incoming R S h x) ((h₁.eA γ).turn hm') hx
  have hb := swept_approximates T (right_incoming R S y) (h₂.eB α) hy
  have hz : Tendsto (fun n => gibbs (T.centre n) β (rightSeen R S n (box η β y n)))
      atTop (𝓝 0) := by
    refine (swept_mean T T₂ (h₂.eB α) h₂).congr fun n => ?_
    rw [right_shift,gibbs_sub,gibbs_smul,gibbs_one _ _ (T.centre_herm n),mul_one,
      incoming_gibbs T β n,right_incoming]
  obtain ⟨K,hK⟩ := left_bound (R:=R) (S:=S) hm η β x
  have hc : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => gibbs (T.centre n) β
      (leftSeen R S M n (box η β x n))ᴴ) := by
    refine ⟨K,?_⟩
    rw [eventually_map]
    filter_upwards with n
    refine (norm_gibbs_le _ _ _ (T.centre_herm n)).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hK n
  have ht := (ha.pairing hb).add (isBoundedUnder_le_mul_tendsto_zero hc hz)
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  rw [right_shift,left_shift R S hm,shift_covariance (T.centre_herm n)]

end Kpz.ThermalPressure.Kernel
