import Kpz.ThermalRegister.CutCovariance

/-!
# Composition by physical compression

For a single row, a buffer approximation identifies the limiting
transfer operator with an isometry. The limiting covariance for any
product follows by inserting a physical local approximant between
two adjacent rows. No product buffer estimate is required.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d} {β : ℝ}
    {T : Train η R} {W : Train η S} {G : GibbsLimit η β}
    {U V : G.form.H →L[ℂ] G.form.H}

structure Compresses (T : Train η R) (G : GibbsLimit η β)
    (U : G.form.H →L[ℂ] G.form.H) : Prop where
  isometric : ∀ x, ‖U x‖ = ‖x‖
  pairing : ∀ v w : Loc d, Tendsto (fun n => covariance (T.centre n)
    (physicalLeft R w n) (physicalRight R v n) β)
    atTop (𝓝 ⟪G.form.embed w,U (G.form.embed v)⟫_ℂ)

lemma compresses (T : Train η R) (h : Buffered η β R) (A : G.Row R) :
    T.Compresses G A.op :=
  ⟨h.isometry T G A,T.physical_pair h A⟩

omit [Nonempty α] in
lemma centred_norm {H X : CutSeries α d} {Y : G.form.H}
    (h : Tendsto (fun n => covariance (H n) (X n) (X n) β)
      atTop (𝓝 ⟪Y,Y⟫_ℂ)) :
    Tendsto (fun n => deviation (H n) β (X n)) atTop (𝓝 ‖Y‖) := by
  have he := ((Complex.continuous_re.tendsto _).comp h).sqrt
  simpa only [deviation,Function.comp_def,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)] using he

lemma Compresses.difference (h : T.Compresses G U) (v z : Loc d) :
    let X := fun n => physicalRight R v n - physicalLeft R z n
    let y := U (G.form.embed v) - G.form.embed z
    Tendsto (fun n => covariance (T.centre n) (X n) (X n) β) atTop (𝓝 ⟪y,y⟫_ℂ) := by
  have hr := T.centre_right G v v
  have hi : ⟪G.form.embed v,G.form.embed v⟫_ℂ =
      ⟪U (G.form.embed v),U (G.form.embed v)⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,h.isometric]
  rw [hi] at hr
  have hj := (Complex.continuous_conj.tendsto _).comp (h.pairing v z)
  rw [inner_conj_symm] at hj
  have he := (hr.sub (h.pairing v z)).sub (hj.sub (T.centre_left G z z))
  dsimp only
  rw [inner_sub_right,inner_sub_left,inner_sub_left]
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_def,covariance_conj _ _ _ _ (T.centre_herm _)]
  simp only [covariance,connected,Matrix.conjTranspose_sub,Matrix.sub_mul,
    Matrix.mul_sub,gibbs_sub]
  ring

lemma Compresses.bridge (h : W.Compresses G V) (T : Train η R) (v z : Loc d) :
    Tendsto (fun n => deviation ((T.combine W).centre n) β
      (physicalRight (R.stack S) v n - includeLeft S (n+2) (physicalRight R z n)))
      atTop (𝓝 ‖V (G.form.embed v) - G.form.embed z‖) := by
  have hx := (physicalRight_site S v).sub (physicalLeft_site S z)
  have he := T.transport_right W hx hx (h.difference v z)
  simp_rw [map_sub,← physical_right_stack,physical_middle] at he
  exact centred_norm he


theorem Compresses.combine (h : T.Compresses G U) (h' : W.Compresses G V) :
    (T.combine W).Compresses G (U.comp V) := by
  refine ⟨fun x => by rw [ContinuousLinearMap.comp_apply,h.isometric,h'.isometric],?_⟩
  intro v w
  let y := V (G.form.embed v)
  let x := G.form.embed w
  let J := (T.combine W).centre
  let P := physicalLeft (R.stack S) w
  let Q := physicalRight (R.stack S) v
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp (G.form.dense y)
    (ε/3/(‖x‖+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hz
  have hx : ‖x‖ * ‖y - G.form.embed z‖ < ε/3 := by
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)) hz
  let M (n : ℕ) := includeLeft S (n+2) (physicalRight R z n)
  have ht : Tendsto (fun n => covariance (J n) (P n) (M n) β) atTop
      (𝓝 ⟪x,U (G.form.embed z)⟫_ℂ) := by
    simp only [P,physical_left_stack]
    exact T.transport_left W (physicalRight_site R z) (physicalLeft_site R w) (h.pairing z w)
  have hd : Tendsto (fun n => deviation (J n) β (P n) *
      deviation (J n) β (Q n - M n)) atTop (𝓝 (‖x‖ * ‖y - G.form.embed z‖)) :=
    (centred_norm ((T.combine W).centre_left G w w)).mul (h'.bridge T v z)
  have he : dist ⟪x,U y⟫_ℂ ⟪x,U (G.form.embed z)⟫_ℂ < ε/3 := by
    rw [dist_eq_norm,← inner_sub_right,← map_sub]
    exact (norm_inner_le_norm _ _).trans_lt (by rw [h.isometric]; exact hx)
  filter_upwards [hd.eventually (gt_mem_nhds hx),
    Metric.tendsto_nhds.1 ht (ε/3) (by positivity)] with n hn hn'
  have hc : dist (covariance (J n) (P n) (Q n) β) (covariance (J n) (P n) (M n) β) < ε/3 := by
    rw [dist_eq_norm,← covariance_sub_right]
    exact (deviation_cauchy _ _ _ _ ((T.combine W).centre_herm _)).trans_lt hn
  change dist (covariance (J n) (P n) (Q n) β) ⟪x,U y⟫_ℂ < ε
  have ha := dist_triangle (covariance (J n) (P n) (Q n) β)
    (covariance (J n) (P n) (M n) β) ⟪x,U y⟫_ℂ
  have hb := dist_triangle (covariance (J n) (P n) (M n) β)
    ⟪x,U (G.form.embed z)⟫_ℂ ⟪x,U y⟫_ℂ
  rw [dist_comm] at he
  linarith


open Laurent

theorem Compresses.lift (h : T.Compresses G U) (f : Emb α γ) :
    (T.lift f).Compresses G U := by
  refine ⟨h.isometric,fun v w => ?_⟩
  refine (h.pairing v w).congr' (Eventually.of_forall fun n => ?_)
  have h₁ : physicalLeft (liftGate f R) w n = extendStar _ f (physicalLeft R w n) := by
    rw [physicalLeft,physicalLeft,lift_head,lift_turn,siteBox,siteBox,extendStar_site]
  have h₂ : physicalRight (liftGate f R) v n = extendStar _ f (physicalRight R v n) := by
    rw [physicalRight,physicalRight,lift_tail,lift_turn,star_adj,siteBox,siteBox,extendStar_site]
  dsimp only
  rw [h₁,h₂,covariance,covariance,connected,connected,centre,centre,← star_adj,← map_mul,
    T.lift_expect,T.lift_expect,T.lift_expect]

theorem Compresses.append (h : T.Compresses G U) (h' : W.Compresses G V) :
    (T.append W).Compresses G (V.comp U) :=
  (h'.combine h).lift (slotChange (Equiv.prodComm γ α))

theorem compresses_unit (G : GibbsLimit η β) :
    (unit η).Compresses G (ContinuousLinearMap.id ℂ G.form.H) := by
  refine ⟨fun _ => rfl,fun v w => ?_⟩
  refine ((unit η).centre_left G v w).congr' (Eventually.of_forall fun n => ?_)
  have he : physicalRight (Gate.unitGate d) v n = physicalLeft (Gate.unitGate d) v n := by
    have hr := physical_incoming (Gate.unitGate d) v n
    rw [fullSweep,Gate.unitGate_Ug,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at hr
    rw [physicalLeft,← hr,turnBy_restore (Gate.Uk_unitary _ _).2]
  dsimp only
  rw [he]

end Train
end Kpz.ThermalTransport
