import Kpz.ThermalRegister.CutPhysical

/-!
# Covariance at a moving cut

A unital inclusion that preserves limiting means also preserves
limiting connected pairings. The two physical maps then recover
the pairings for the full transfer operator at the entrance.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Filter
open scoped Topology InnerProductSpace

lemma LocalCut.sub {A D : CutSeries α d} (ha : LocalCut A) (hd : LocalCut D) :
    LocalCut (fun n => A n - D n) := by
  obtain ⟨r,hr⟩ := ha.support
  obtain ⟨t,ht⟩ := hd.support
  obtain ⟨B,hB⟩ := ha.bound
  obtain ⟨C,hC⟩ := hd.bound
  refine ⟨⟨max r t,?_⟩,⟨B+C,?_⟩⟩
  · filter_upwards [hr,ht] with n h h'
    exact fun b j hj => (SU α j).comm_sub (h.weaken (le_max_left r t) b j hj)
      (h'.weaken (le_max_right r t) b j hj)
  · filter_upwards [hB,hC] with n h h'
    exact (norm_sub_le _ _).trans (add_le_add h h')

variable [NeZero d] [Nonempty α] [Nonempty γ]

lemma transfer_covariance {H : CutSeries α d} {K : CutSeries γ d} {β : ℝ}
    (hH : ∀ n, (H n)ᴴ = H n) (hK : ∀ n, (K n)ᴴ = K n)
    (f : ∀ n, Joint α d (edges n+1) →⋆ₐ[ℂ] Joint γ d (edges n+1))
    (hf : ∀ {A : CutSeries α d}, LocalCut A →
      Tendsto (fun n => gibbs (K n) β (f n (A n)) - gibbs (H n) β (A n)) atTop (𝓝 0))
    {A D : CutSeries α d} (ha : LocalCut A) (hd : LocalCut D) {z : ℂ}
    (hz : Tendsto (fun n => covariance (H n) (D n) (A n) β) atTop (𝓝 z)) :
    Tendsto (fun n => covariance (K n) (f n (D n)) (f n (A n)) β) atTop (𝓝 z) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n => gibbs (K n) β (f n (A n))) := by
    obtain ⟨B,hB⟩ := ha.bound
    refine ⟨B,?_⟩
    rw [eventually_map]
    filter_upwards [hB] with n h
    exact (norm_gibbs_le _ _ _ (hK n)).trans
      ((NonUnitalStarAlgHom.norm_apply_le (f n) _).trans h)
  have hc : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n => gibbs (H n) β (D n)ᴴ) := by
    obtain ⟨B,hB⟩ := hd.adjoint.bound
    refine ⟨B,?_⟩
    rw [eventually_map]
    filter_upwards [hB] with n h
    exact (norm_gibbs_le _ _ _ (hH n)).trans h
  have h := hz.add (((hf (hd.adjoint.mul ha)).sub ((hf hd.adjoint).zero_mul_isBoundedUnder_le hb)).sub
    (isBoundedUnder_le_mul_tendsto_zero hc (hf ha)))
  rw [sub_zero,sub_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [covariance,connected,map_mul,show f n (D n)ᴴ = (f n (D n))ᴴ from map_star _ _]
  ring

lemma turn_covariance {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hu : Uᴴ * U = 1) (β : ℝ) (H X Y : Matrix ι ι ℂ) :
    covariance H X Y β = covariance (turnBy U H) (turnBy U X) (turnBy U Y) β := by
  rw [covariance,covariance,connected,connected,turnBy_gibbs hu β H (Xᴴ*Y),
    turnBy_gibbs hu β H Xᴴ,turnBy_gibbs hu β H Y,turnBy_mul hu,turnBy_star]

end Auxiliary

namespace Train

open Filter
open scoped Topology InnerProductSpace

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d} (T : Train η R) (W : Train η S)
    {β : ℝ} {G : GibbsLimit η β}

def centre (n : ℕ) := T.cut (edges n) (n+2)

omit [Nonempty α] in
lemma centre_herm (n : ℕ) : (T.centre n)ᴴ = T.centre n := T.cut_herm _ _

theorem transport_right {A D : CutSeries γ d} (ha : LocalCut A) (hd : LocalCut D) {z : ℂ}
    (hz : Tendsto (fun n => covariance (W.centre n) (D n) (A n) β) atTop (𝓝 z)) :
    Tendsto (fun n => covariance ((T.combine W).centre n)
      (includeRight R (n+2) (D n)) (includeRight R (n+2) (A n)) β) atTop (𝓝 z) :=
  transfer_covariance W.centre_herm (T.combine W).centre_herm
    (fun n => includeRight R (n+2)) (fun h => T.limit_right W β h) ha hd hz

theorem transport_left {A D : CutSeries α d} (ha : LocalCut A) (hd : LocalCut D) {z : ℂ}
    (hz : Tendsto (fun n => covariance (T.centre n) (D n) (A n) β) atTop (𝓝 z)) :
    Tendsto (fun n => covariance ((T.combine W).centre n)
      (includeLeft S (n+2) (D n)) (includeLeft S (n+2) (A n)) β) atTop (𝓝 z) :=
  transfer_covariance T.centre_herm (T.combine W).centre_herm
    (fun n => includeLeft S (n+2)) (fun h => T.limit_left W β h) ha hd hz

theorem centre_pair (v w : Loc d) (n : ℕ) :
    covariance (T.centre n) (physicalLeft R w n) (physicalRight R v n) β =
      covariance (T.energy false n) (siteBox α n w) (fullSweep R v n) β := by
  rw [centre,turn_covariance (head_unit R (n+2)),T.cut_incoming,physical_incoming,
    physicalLeft,turnBy_remove (R.Uk_unitary _).1]
  rfl

theorem centre_left (G : GibbsLimit η β) (v w : Loc d) :
    Tendsto (fun n => covariance (T.centre n) (physicalLeft R w n) (physicalLeft R v n) β)
      atTop (𝓝 ⟪G.form.embed w,G.form.embed v⟫_ℂ) := by
  rw [G.inner_embed]
  refine (G.perturbed_covariance false (X:=fun n => T.C (edges n) false)
    (fun n => T.local_term _ false) w v).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [centre,turn_covariance (head_unit R (n+2)) β (T.cut _ _),T.cut_incoming,
    physicalLeft,physicalLeft,turnBy_remove (R.Uk_unitary _).1,turnBy_remove (R.Uk_unitary _).1]

theorem centre_right (G : GibbsLimit η β) (v w : Loc d) :
    Tendsto (fun n => covariance (T.centre n) (physicalRight R w n) (physicalRight R v n) β)
      atTop (𝓝 ⟪G.form.embed w,G.form.embed v⟫_ℂ) := by
  rw [G.inner_embed]
  refine (G.perturbed_covariance true (X:=fun n => T.C (edges n) true)
    (fun n => T.local_term _ true) w v).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  rw [centre,turn_covariance (tail_unit R (n+2)).1 β (T.cut _ _),T.cut_outgoing hk,
    physicalRight,physicalRight,turnBy_restore (tail_unit _ _).2,turnBy_restore (tail_unit _ _).2]

theorem physical_pair (h : Buffered η β R) (A : G.Row R) (v w : Loc d) :
    Tendsto (fun n => covariance (T.centre n) (physicalLeft R w n) (physicalRight R v n) β)
      atTop (𝓝 ⟪G.form.embed w,A.op (G.form.embed v)⟫_ℂ) := by
  simp_rw [T.centre_pair]
  exact h.pair_limit T A v w

end Train
end Kpz.ThermalTransport
