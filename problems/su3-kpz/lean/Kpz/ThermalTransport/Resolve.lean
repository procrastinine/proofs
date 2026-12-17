import Kpz.ThermalTransport.Sampling
import Kpz.ThermalTransport.Realization

/-!
# Identifying momentum vectors by physical packets

The physical and momentum Hilbert spaces are completions for two
different seminorms on local observables. Along a chosen sequence of
lengths, a vector represents the physical observable at momentum k if
the same local observable approximates both the vector and the packets.
This definition respects all linear combinations and pairings. In
particular, each representative is unique in the quotient Hilbert space.
-/

noncomputable section

open Filter Kpz.Setting
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β) (k : ℝ) (σ : Sampling)

/-- Approximation in both norms by a common local observable. -/
def Resolves (v : G.form.H) (z : (G.momentum k).H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Loc d, ‖z - (G.momentum k).embed a‖ < ε ∧
    ∀ᶠ j in atTop, ‖G.equilibrium.packet k (σ.index j) (v - G.form.embed a)‖ < ε

theorem resolves_embed (a : Loc d) :
    G.Resolves k σ (G.form.embed a) ((G.momentum k).embed a) := by
  intro ε hε
  exact ⟨a, by simpa, Eventually.of_forall fun j => by simpa⟩

theorem packet_embed_pair (a b : Loc d) (t : ℝ) :
    Tendsto (fun j => ⟪G.equilibrium.packet k (σ.index j) (G.form.embed a),
        G.form.U t (G.equilibrium.packet k (σ.index j) (G.form.embed b))⟫_ℂ)
      atTop (𝓝 ⟪(G.momentum k).embed a,(G.momentum k).U t ((G.momentum k).embed b)⟫_ℂ) := by
  rw [G.momentum_evolution]
  exact (G.equilibrium.packet_limit (G.embed_local a) (G.embed_local b) k t).comp σ.tendsto

theorem packet_embed_norm (a : Loc d) :
    Tendsto (fun j => ‖G.equilibrium.packet k (σ.index j) (G.form.embed a)‖)
      atTop (𝓝 ‖(G.momentum k).embed a‖) := by
  have h := G.packet_embed_pair k σ a a 0
  rw [G.form.group.zero,(G.momentum k).group.zero] at h
  simpa [inner_self_eq_norm_sq_to_K,Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h.norm

namespace Resolves

variable {G k σ} {v w : G.form.H} {x y : (G.momentum k).H}

theorem norm (h : G.Resolves k σ v x) :
    Tendsto (fun j => ‖G.equilibrium.packet k (σ.index j) v‖) atTop (𝓝 ‖x‖) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,hx,hv⟩ := h (ε/3) (by positivity)
  filter_upwards [hv,Metric.tendsto_nhds.mp (G.packet_embed_norm k σ a)
    (ε/3) (by positivity)] with j hj ha
  rw [map_sub] at hj
  have h1 := (abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans hj.le))
  have h2 := (abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans hx.le))
  rw [Real.dist_eq,abs_lt] at ha ⊢
  constructor <;> linarith

theorem add (hv : G.Resolves k σ v x) (hw : G.Resolves k σ w y) :
    G.Resolves k σ (v+w) (x+y) := by
  intro ε hε
  obtain ⟨a,hx,ha⟩ := hv (ε/2) (by positivity)
  obtain ⟨b,hy,hb⟩ := hw (ε/2) (by positivity)
  refine ⟨a+b,?_,?_⟩
  · rw [map_add,add_sub_add_comm]
    exact (norm_add_le ..).trans_lt (by linarith)
  · filter_upwards [ha,hb] with j h₁ h₂
    rw [map_add,add_sub_add_comm,map_add]
    exact (norm_add_le ..).trans_lt (by linarith)

theorem smul (hv : G.Resolves k σ v x) (z : ℂ) :
    G.Resolves k σ (z • v) (z • x) := by
  intro ε hε
  obtain ⟨a,hx,ha⟩ := hv (ε/(‖z‖+1)) (by positivity)
  have bound {u : ℝ} (hu : 0 ≤ u) (h : u < ε/(‖z‖+1)) : ‖z‖ * u < ε := by
    linarith [(lt_div_iff₀ (by positivity : 0 < ‖z‖+1)).mp h]
  refine ⟨z • a,?_,?_⟩
  · rw [map_smul,← smul_sub,norm_smul]
    exact bound (norm_nonneg _) hx
  · filter_upwards [ha] with j hj
    rw [map_smul,← smul_sub,map_smul,norm_smul]
    exact bound (norm_nonneg _) hj

theorem sub (hv : G.Resolves k σ v x) (hw : G.Resolves k σ w y) :
    G.Resolves k σ (v-w) (x-y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hv.add (hw.smul (-1))

theorem unique (hv : G.Resolves k σ v x) (hw : G.Resolves k σ v y) : x = y := by
  have h := (hv.sub hw).norm
  simp only [sub_self,map_zero,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds))

theorem inner (hv : G.Resolves k σ v x) (hw : G.Resolves k σ w y) :
    Tendsto (fun j => ⟪G.equilibrium.packet k (σ.index j) v,
      G.equilibrium.packet k (σ.index j) w⟫_ℂ) atTop (𝓝 ⟪x,y⟫_ℂ) := by
  have cn {v : G.form.H} {x : (G.momentum k).H} (h : G.Resolves k σ v x) :=
    ((Complex.continuous_ofReal.tendsto _).comp h.norm).pow 2
  have hi := hw.smul (RCLike.I : ℂ)
  simp_rw [inner_eq_sum_norm_sq_div_four]
  simpa only [Function.comp_apply,map_add,map_sub,map_smul] using!
    (((cn (hv.add hw)).sub (cn (hv.sub hw))).add
      (((cn (hv.sub hi)).sub (cn (hv.add hi))).mul_const RCLike.I)).div_const 4

end Resolves

variable {G k σ}
    {v : G.form.H} {x : (G.momentum k).H}

/-- Approximation by observables which already have representatives suffices. -/
theorem resolves_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ (w : G.form.H) (y : (G.momentum k).H), G.Resolves k σ w y ∧ ‖x-y‖ < ε ∧
      ∀ᶠ j in atTop, ‖G.equilibrium.packet k (σ.index j) (v-w)‖ < ε) :
    G.Resolves k σ v x := by
  intro ε hε
  obtain ⟨w,y,hw,hx,hv⟩ := h (ε/2) (by positivity)
  obtain ⟨a,hy,ha⟩ := hw (ε/2) (by positivity)
  refine ⟨a,(norm_sub_le_norm_sub_add_norm_sub x y _).trans_lt (by linarith),?_⟩
  filter_upwards [hv,ha] with j h₁ h₂
  rw [map_sub] at h₁ h₂ ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G.equilibrium.packet k (σ.index j) w)
    _).trans_lt (by linarith)

/-- Approximation by local observables makes the proposed fibre vector
a limit of a Cauchy sequence. -/
theorem exists_resolves (h : ∀ ε : ℝ, 0 < ε → ∃ a : Loc d,
    ∀ᶠ j in atTop, ‖G.equilibrium.packet k (σ.index j) (v-G.form.embed a)‖ < ε) :
    ∃ x, G.Resolves k σ v x := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ha using fun n => h (e n) (by unfold e; positivity)
  let u (n : ℕ) := (G.momentum k).embed (a n)
  have hc : CauchySeq u := by
    apply cauchySeq_of_le_tendsto_0' (fun n => e n + e n) _ (by simpa using he.add he)
    intro n m hnm
    have hel : e m ≤ e n := by unfold e; gcongr
    rw [dist_eq_norm]
    unfold u
    rw [← map_sub]
    apply le_of_tendsto (G.packet_embed_norm k σ _)
    filter_upwards [ha n,ha m] with j hn hm
    rw [map_sub] at hn hm
    rw [map_sub,map_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G.equilibrium.packet k (σ.index j) v)
      _).trans ?_
    rw [norm_sub_rev _ (G.equilibrium.packet k (σ.index j) v)]
    linarith
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun ε hε => ?_⟩
  obtain ⟨n,hn,hne⟩ := ((Metric.tendsto_nhds.mp hx ε hε).and
    (he.eventually (gt_mem_nhds hε))).exists
  rw [dist_comm,dist_eq_norm] at hn
  exact ⟨a n,hn,(ha n).mono fun _ hi => hi.trans hne⟩

/-- The action of time evolution at one momentum is determined by the
local dynamical correlations at that momentum. -/
theorem resolves_evolved (G : GibbsLimit η β) (k : ℝ) (σ : Sampling) (b : Loc d) (t : ℝ) :
    G.Resolves k σ (G.form.U t (G.form.embed b))
      ((G.momentum k).U t ((G.momentum k).embed b)) := by
  intro ε hε
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp
    ((G.momentum k).dense ((G.momentum k).U t ((G.momentum k).embed b))) ε hε
  rw [dist_eq_norm] at ha
  refine ⟨a,ha,?_⟩
  have lim : Tendsto (fun j => ‖G.equilibrium.packet k (σ.index j) (G.form.embed a) -
      G.form.U t (G.equilibrium.packet k (σ.index j) (G.form.embed b))‖ ^ 2) atTop
      (𝓝 (‖(G.momentum k).embed a - (G.momentum k).U t ((G.momentum k).embed b)‖ ^ 2)) := by
    simp only [@norm_sub_sq ℂ,G.form.group.norm_map,(G.momentum k).group.norm_map]
    exact (((G.packet_embed_norm k σ a).pow 2).sub
      (((Complex.continuous_re.tendsto _).comp (G.packet_embed_pair k σ a b t)).const_mul 2)).add
        ((G.packet_embed_norm k σ b).pow 2)
  rw [norm_sub_rev] at ha
  filter_upwards [lim.eventually (gt_mem_nhds (pow_lt_pow_left₀ ha (norm_nonneg _) (by decide : 2 ≠ 0)))]
    with j hj
  rw [map_sub,norm_sub_rev]
  change ‖_ - G.equilibrium.packet _ _ (G.equilibrium.U t _)‖ < _
  rw [Equilibrium.packet_time]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hj

theorem Resolves.time (hv : G.Resolves k σ v x) (t : ℝ) :
    G.Resolves k σ (G.form.U t v) ((G.momentum k).U t x) := by
  apply resolves_of_approx
  intro ε hε
  obtain ⟨a,hx,ha⟩ := hv ε hε
  refine ⟨_,_,G.resolves_evolved k σ a t,?_,?_⟩
  · rw [← map_sub,(G.momentum k).group.norm_map]
    exact hx
  · filter_upwards [ha] with j hj
    rw [← map_sub]
    change ‖G.equilibrium.packet _ _ (G.equilibrium.U t _)‖ < _
    rw [Equilibrium.packet_time,G.equilibrium.group.norm_map]
    exact hj

end Kpz.ThermalTransport.GibbsLimit

