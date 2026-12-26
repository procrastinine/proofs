import Kpz.ThermalTransport.Approximation

/-!
# Lifting contractions to the momentum spaces

Spatial covariance allows a physical contraction to act after forming
the wave packet. Its representatives on a countable spanning family
therefore define a contraction on the local quotient at the chosen
momentum. After extension by continuity, the operator acts correctly on
every represented vector. It commutes with time evolution whenever the
original physical operator does.
-/

noncomputable section

open Filter Kpz.Setting
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

/-- A linear map on the local algebra bounded for the seminorm of a positive form descends to its
quotient and extends to its completion, with the same bound. -/
theorem InvariantForm.extend_bounded (F : InvariantForm η) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (f : Loc d →ₗ[ℂ] E) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ a, ‖f a‖ ≤ c * ‖F.embed a‖) :
    ∃ T : F.H →L[ℂ] E, ‖T‖ ≤ c ∧ ∀ a, T (F.embed a) = f a := by
  have hk : LinearMap.ker F.embed.rangeRestrict ≤ LinearMap.ker f := by
    intro a ha
    have hx : F.embed a = 0 :=
      congrArg (fun u : F.core => (u : F.H)) (LinearMap.mem_ker.mp ha)
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa [hx] using hf a))
  let f₀ := F.embed.rangeRestrict.liftOfSurjective F.embed.surjective_rangeRestrict ⟨f,hk⟩
  have h₀ (a : Loc d) : f₀ (F.embed.rangeRestrict a) = f a :=
    LinearMap.equivOfSurjective_apply _ _
  have h₁ (x : F.core) : ‖f₀ x‖ ≤ c * ‖x‖ := by
    obtain ⟨a,rfl⟩ := F.embed.surjective_rangeRestrict x
    rw [h₀]
    exact hf a
  have hd : DenseRange F.core.subtypeL := by
    intro x
    apply closure_mono _ (F.dense x)
    rintro _ ⟨a,rfl⟩
    exact ⟨F.embed.rangeRestrict a,rfl⟩
  let T := (f₀.mkContinuous c h₁).extend F.core.subtypeL
  have he (a : Loc d) : T (F.embed a) = f a :=
    ((f₀.mkContinuous c h₁).extend_eq hd (unifInd_subtype F.core) (F.embed.rangeRestrict a)).trans
      (h₀ a)
  refine ⟨T,T.opNorm_le_bound hc (fun x => ?_),he⟩
  refine DenseRange.induction_on F.dense x
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) (fun a => ?_)
  rw [he]
  exact hf a

/-- The case of a contraction of the completed space. -/
theorem InvariantForm.extend_contraction (F : InvariantForm η)
    (f : Loc d →ₗ[ℂ] F.H) (hf : ∀ a, ‖f a‖ ≤ ‖F.embed a‖) :
    ∃ T : F.H →L[ℂ] F.H, ‖T‖ ≤ 1 ∧ ∀ a, T (F.embed a) = f a :=
  F.extend_bounded f zero_le_one fun a => by rw [one_mul]; exact hf a

/-- An index for a word in a centered interval of arbitrary finite length. -/
abbrev LocalIndex (d : ℕ) [NeZero d] := Σ r : ℕ, Fin (2*r+1) → Lt d

def localWord (i : LocalIndex d) : Loc d :=
  ⟨emb (-(i.1:ℤ)) _ (Fv i.2),emb_mem_Loc _ _ _⟩

theorem local_span (a : Loc d) :
    ∃ (r : ℕ) (c : (Fin (2*r+1) → Lt d) → ℂ), a = ∑ v, c v • localWord ⟨r,v⟩ := by
  obtain ⟨r,hr⟩ := a.2
  let Y := toMat (-(r:ℤ)) (2*r+1) (a : Hs d)
  refine ⟨r,fun v => cf v Y,Subtype.ext ?_⟩
  have he := congrArg (embL (-(r:ℤ)) (2*r+1)) (Setting.complete Y)
  rw [map_sum] at he
  simp only [map_smul] at he
  rw [Submodule.coe_sum]
  exact (emb_eq_of_mem hr).symm.trans he.symm

namespace GibbsLimit

variable {G : GibbsLimit η β} {k : ℝ} {σ : Sampling}
    {M : G.form.H →L[ℂ] G.form.H}

theorem Resolves.sum {ι : Type*} (s : Finset ι) {v : ι → G.form.H}
    {x : ι → (G.momentum k).H} (h : ∀ i ∈ s, G.Resolves k σ (v i) (x i)) :
    G.Resolves k σ (∑ i ∈ s, v i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.resolves_embed k σ 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A contraction acting on the momentum space with its action on
represented physical vectors fixed by the wave packet limits. -/
structure Lift (G : GibbsLimit η β) (k : ℝ) (σ : Sampling)
    (M : G.form.H →L[ℂ] G.form.H) where
  op : (G.momentum k).H →L[ℂ] (G.momentum k).H
  contraction : ‖op‖ ≤ 1
  act : ∀ {v x}, G.Resolves k σ v x → G.Resolves k σ (M v) (op x)

theorem lift_of_words (hM : ‖M‖ ≤ 1)
    (hcomm : ∀ n v, G.form.T n (M v) = M (G.form.T n v))
    (hw : ∀ i : LocalIndex d, ∃ z, G.Resolves k σ (M (G.form.embed (localWord i))) z) :
    Nonempty (G.Lift k σ M) := by
  have hall (a : Loc d) : ∃ z, G.Resolves k σ (M (G.form.embed a)) z := by
    choose z hz using hw
    obtain ⟨r,c,rfl⟩ := local_span a
    refine ⟨∑ v, c v • z ⟨r,v⟩,?_⟩
    simp only [map_sum,map_smul]
    exact Resolves.sum _ (fun v _ => (hz _).smul _)
  choose u hu using hall
  let f : Loc d →ₗ[ℂ] (G.momentum k).H :=
    { toFun := u
      map_add' := fun a b => (hu _).unique (by simpa only [map_add] using (hu a).add (hu b))
      map_smul' := fun z a => (hu _).unique (by
        simpa only [map_smul, RingHom.id_apply] using (hu a).smul z) }
  have hp (j : ℕ) (v : G.form.H) :
      ‖G.equilibrium.packet k (σ.index j) (M v)‖ ≤ ‖G.equilibrium.packet k (σ.index j) v‖ := by
    rw [G.equilibrium.packet_commute _ _ hcomm]
    exact norm_apply_le_of_norm_le_one M hM _
  obtain ⟨T,hT,he⟩ := (G.momentum k).extend_contraction f
    (fun a => le_of_tendsto_of_tendsto' (hu a).norm (G.packet_embed_norm k σ a) (fun j => hp j _))
  refine ⟨T,hT,fun {v x} h => resolves_of_approx ?_⟩
  intro ε hε
  obtain ⟨a,hx,ha⟩ := h ε hε
  refine ⟨_,_,hu a,?_,?_⟩
  · change ‖T x - f a‖ < ε
    rw [← he,← map_sub]
    exact (norm_apply_le_of_norm_le_one T hT _).trans_lt hx
  · rw [← map_sub]
    exact ha.mono fun j hj => (hp j _).trans_lt hj

theorem Lift.commute (L : G.Lift k σ M)
    (ht : ∀ t, M * G.form.U t = G.form.U t * M) (t : ℝ) :
    L.op * (G.momentum k).U t = (G.momentum k).U t * L.op := by
  refine ContinuousLinearMap.ext fun x => DenseRange.induction_on (G.momentum k).dense x
    (isClosed_eq (L.op * (G.momentum k).U t).continuous
      ((G.momentum k).U t * L.op).continuous) ?_
  intro a
  have h₁ := L.act ((G.resolves_embed k σ a).time t)
  have h₂ := (L.act (G.resolves_embed k σ a)).time t
  have he : M (G.form.U t (G.form.embed a)) = G.form.U t (M (G.form.embed a)) :=
    DFunLike.congr_fun (ht t) _
  rw [he] at h₁
  exact h₁.unique h₂

end GibbsLimit

end Kpz.ThermalTransport
