import Kpz.ThermalTransport.SweepPair

/-!
# Physical cut for an arbitrary buffered unitary train

For a fixed local test the incoming perturbation commutes with that
test in all sufficiently large volumes. The outgoing perturbation
likewise commutes with a fixed local input. The train therefore moves
the finite Gibbs commutator across the full sweep exactly. Taking the
limit proves time commutation for arbitrary endpoint couplings.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState Kpz.Yangian
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}
    {G : GibbsLimit η β}

namespace Train

variable (T : Train η R)

theorem local_commutator (b : Bool) (v : Loc d) :
    ∀ᶠ n in atTop, T.energy b n * siteBox α n v - siteBox α n v * T.energy b n =
      siteBox α n (η.Kloc v) := by
  obtain ⟨r,hr⟩ := v.2
  filter_upwards [eventually_ge_atTop r,inBox_commutator η v] with n hn hK
  have hs : (siteMU (endSite b (edges n))).Comm (inBox n 0 v) := by
    apply comm_toMat hr
    cases b <;> simp only [endSite,ite_true,Bool.false_eq_true,ite_false,Fin.val_last,
      Iv,Set.mem_ofPred_eq,edges] <;> push_cast <;> omega
  have hc := (T.local_term (edges n) b).site _ hs
  unfold energy siteBox
  rw [Matrix.add_mul,Matrix.mul_add,hc.eq,add_sub_add_right_eq_sub,hK,map_sub,map_mul,map_mul]
  rfl

theorem sweep_commutator (v : Loc d) :
    ∀ᶠ n in atTop, T.energy false n * fullSweep R v n - fullSweep R v n * T.energy false n =
      fullSweep R (η.Kloc v) n := by
  filter_upwards [T.local_commutator true v] with n hn
  have hs : R.Ug * T.energy false n = T.energy true n * R.Ug := (T.slide (edges n)).eq
  have hst := congrArg Matrix.conjTranspose hs
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,T.energy_herm,T.energy_herm] at hst
  unfold fullSweep
  rw [← hn,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ R.Ugᴴ,hst,hs]
  simp only [Matrix.mul_assoc]

end Train

variable [Nonempty α]

theorem Buffered.weak_commutator (h : Buffered η β R) (T : Train η R)
    (A : G.Row R) (v w : Loc d) :
    ⟪G.form.embed (η.Kloc w),A.op (G.form.embed v)⟫_ℂ =
      ⟪G.form.embed w,A.op (G.form.embed (η.Kloc v))⟫_ℂ := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.pair_limit T A v _)
    (h.pair_limit T A _ w) ?_
  filter_upwards [T.local_commutator false w,T.sweep_commutator v] with n hw hv
  rw [← hw,covariance_commutator _ _ _ _ (T.energy_herm _ _) (Commute.refl _),hv]

theorem Buffered.time (h : Buffered η β R) (T : Train η R)
    (A : G.Row R) (t : ℝ) : A.op * G.form.U t = G.form.U t * A.op :=
  G.form.commute_of_pairing A.op (fun w v => h.weak_commutator T A v w) t

/-- The register observable swept from the cut through the entire left
part of the large interval. -/
def fullRegister (R : Gate α d) (Q : Matrix α α ℂ) (n : ℕ) :=
  (R.Uk (r := edges n+1) (n+2))ᴴ * auxHom α _ Q * R.Uk (n+2)

/-- The static buffer conditions suffice for the thermal cut, including
its flux, without any dynamic limit in the hypotheses. -/
theorem Buffered.physicalCut (h : Buffered η β R) (T : Train η R)
    (G : GibbsLimit η β) {Q : Matrix α α ℂ} {q : One d} (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q)
    (hg : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hQ : LocalApproximation η β (fullRegister R Q) (finiteRegister R Q)) :
    ∃ C : G.PhysicalCut q, (∀ x, ‖C.T x‖ = ‖x‖) ∧
      (∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop (𝓝 (C.T (G.form.embed a)))) ∧
      Tendsto (fun n => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
        G.form.embed (finiteRegister R Q n)) atTop (𝓝 C.b) := by
  obtain ⟨A⟩ := (h.sweepLimit T G).row
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (hQ.cauchy T G)
  let C := G.cutOfGradient q hc hp A.op b A.contraction A.spatial
    (h.time T A) (A.gradient hg hb)
  exact ⟨C,h.isometry T G A,A.finite_limit,hb.const_smul _⟩

end Kpz.ThermalTransport
