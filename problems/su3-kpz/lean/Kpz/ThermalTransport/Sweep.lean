import Kpz.ThermalTransport.Truncation
import Kpz.Profile.LimitProjection

/-!
# Finite auxiliary sweeps and the physical operator

The finite row starts with a physical observable and traces the
auxiliary register after conjugation. A second sweep starts with the
auxiliary charge at the cut. The tracial row formulas identify both
operators with conditional expectations of fixed tracial vectors.
This allows the charge identity to pass to the thermal space without
a one-site eigenvalue assumption on the auxiliary spin.
-/

noncomputable section

open Filter Matrix Kpz.Setting Kpz.Rows Kpz.Lax Kpz.Yangian Kpz.CurrentBound
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] (R : Gate α d)

/-- Sweep a physical observable on an interval of radius n. -/
def finiteSweep (v : Loc d) (n : ℕ) : Loc d :=
  ⟨emb (-(n:ℤ)) (2*n+1) (R.TcU (toMat (-(n:ℤ)) (2*n+1) v)),emb_mem_Loc _ _ _⟩

/-- Sweep the auxiliary charge from the cut through sites from zero to
minus n, then trace out the auxiliary space. -/
def finiteRegister (Q : Matrix α α ℂ) (n : ℕ) : Loc d :=
  ⟨emb (-(n:ℤ)) (n+1) (R.Tb Q 1),emb_mem_Loc _ _ _⟩

variable [Nonempty α]

theorem finiteSweep_eq (v : Loc d) :
    ∀ᶠ n in atTop, finiteSweep R v n = truncBox 0 n (R.Trow v) := by
  obtain ⟨r,hr⟩ := v.2
  filter_upwards [eventually_ge_atTop r] with n hn
  unfold truncBox
  rw [zero_sub]
  exact Subtype.ext (R.EL_Trow (HL_mono ((Iv_subset_Iic _ _).trans
    (Set.Iic_subset_Iic.mpr (by push_cast; omega))) hr)).symm

theorem finiteRegister_eq (Q : Matrix α α ℂ) (n : ℕ) :
    finiteRegister R Q n = truncBox 0 n (R.bn Q 0) := by
  have he : toMat (-(n:ℤ)) (n+1) (R.bn Q 0) = R.Tb Q 1 := by
    refine ext_cf fun v => ?_
    have hs := wd_supp (-(n:ℤ)) v
    have h : -(n:ℤ) + (↑(n+1):ℤ) - 1 = 0 := by omega
    rw [cf_toMat,R.bn_apply,R.bnc_eq (k := n+1) (hs.mono ((Iv_subset_Iic _ _).trans
      (Set.Iic_subset_Iic.mpr h.le))) (hs.mono ((Iv_subset_Ici _ _).trans
      (Set.Ici_subset_Ici.mpr (by omega)))), R.bnk_eq_cf hs h,rst_wd]
  unfold truncBox
  rw [zero_sub,truncate_left (R.bn_mem 0) (L' := n+1) (by push_cast; omega) (by omega)]
  apply Subtype.ext
  rw [truncate_eq,he]
  rfl

namespace GibbsLimit

variable (G : GibbsLimit η β)

/-- The finite input for a row. Only centered variances and norm
convergence of the finite sweeps are compared here. -/
structure SweepLimit : Prop where
  cauchy : ∀ a, CauchySeq (fun n => G.form.embed (finiteSweep R a n))
  bound : ∀ a, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ‖G.form.embed (finiteSweep R a n)‖ ≤ ‖G.form.embed a‖ + ε

/-- A thermal action compatible with the exact row on the tracial space. -/
structure Row where
  op : G.form.H →L[ℂ] G.form.H
  contraction : ‖op‖ ≤ 1
  project : ∀ a : Loc d, G.ProjectsTo (R.Trow a) (op (G.form.embed a))

variable {G R}

theorem SweepLimit.row (h : G.SweepLimit R) : Nonempty (G.Row R) := by
  choose u hu using fun a => cauchySeq_tendsto_of_complete (h.cauchy a)
  have hp (a : Loc d) : G.ProjectsTo (R.Trow a) (u a) := by
    obtain ⟨r,hr⟩ := a.2
    refine projects_left (R.Trow_mem_Iic (HL_mono (Iv_subset_Iic _ _) hr)) ?_
    exact (hu a).congr' ((finiteSweep_eq R a).mono fun n hn => by simp only [hn])
  let f : Loc d →ₗ[ℂ] G.form.H :=
    { toFun := u
      map_add' := fun x y => (hp _).unique (by
        simpa only [Submodule.coe_add,map_add] using (hp x).add (hp y))
      map_smul' := fun z x => (hp _).unique (by
        simpa only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply] using (hp x).smul z) }
  have hb (a : Loc d) : ‖f a‖ ≤ ‖G.form.embed a‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto (hu a).norm (h.bound a ε hε)
  obtain ⟨T,hT,he⟩ := G.form.extend_contraction f hb
  exact ⟨T,hT,fun a => by rw [he]; exact hp a⟩

namespace Row

variable (A : G.Row R)

theorem finite_limit (a : Loc d) :
    Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop (𝓝 (A.op (G.form.embed a))) :=
  ((A.project a) 0).congr' ((finiteSweep_eq R a).mono fun n hn => by simp only [hn])

theorem unique (A' : G.Row R) : A.op = A'.op := by
  refine ContinuousLinearMap.ext fun x => DenseRange.induction_on G.form.dense x
    (isClosed_eq A.op.continuous A'.op.continuous) (fun a => ?_)
  exact (A.project a).unique (A'.project a)

theorem spatial (m : ℤ) (x : G.form.H) :
    G.form.T m (A.op x) = A.op (G.form.T m x) := by
  refine DenseRange.induction_on G.form.dense x
    (isClosed_eq ((G.form.T m).continuous.comp A.op.continuous)
      (A.op.continuous.comp (G.form.T m).continuous)) ?_
  intro a
  rw [G.form.T_embed]
  have h := (A.project a).shift m
  rw [← R.Trow_Sh] at h
  exact h.unique (A.project (translate m a))

theorem gradient {Q : Matrix α α ℂ} {q : One d} {b : G.form.H}
    (hc : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hb : Tendsto (fun n => G.form.embed (finiteRegister R Q n)) atTop (𝓝 b)) :
    A.op (G.form.embed (spinDensity q)) = G.form.embed (spinDensity q) + G.form.T (-1) b - b := by
  have h : G.ProjectsTo (R.bn Q 0) b := by
    apply projects_left (R.bn_mem 0)
    simpa only [finiteRegister_eq] using hb
  have e : R.Trow (spinDensity q : Hs d) = (spinDensity q : Hs d) +
      Sh (-1) (R.bn Q 0) - R.bn Q 0 := by
    exact (R.Trow_qv_of_comm hc 0).trans
      (by rw [zero_sub,Profile.Cut.bn_translate R Q (-1)]; rfl)
  apply (A.project (spinDensity q)).unique
  rw [e]
  exact ((G.projects_embed _).add (h.shift (-1))).sub h

end Row
end GibbsLimit
end Kpz.ThermalTransport
