import Kpz.ThermalTransport.Representation
import Kpz.ThermalTransport.SweepCut
import Kpz.ThermalTransport.CurrentVariance

/-!
# The inverse temperature as a factor of the interaction

The Gibbs state of an interaction at the inverse temperature `β` is the Gibbs state of `β` times
the interaction at parameter one. The two descriptions have the same covariance form, so they
have the same thermal Hilbert space, also when `β = 0` and the state is the trace. Their dynamics
differ by the factor `β` in the time. We keep the dynamics of the original interaction, which is
not lost when `β` vanishes, and show that it commutes with the other one.
-/

noncomputable section

open Matrix Filter Kpz.ThermalState Kpz.Setting
open scoped Topology InnerProductSpace

namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H A : Matrix ι ι ℂ) (b : ℝ)

/-- A multiple of an interaction at Gibbs parameter one is the interaction at that inverse
temperature. -/
lemma gibbs_flow : gibbs (b • H) 1 A = gibbs H b A := by
  have h : weight (b • H) 1 = weight H b := by
    unfold weight
    rw [one_smul,smul_neg]
  unfold gibbs partition
  rw [h]

end Kpz.ThermalState

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η ζ : Bond d} {β : ℝ}

lemma HZ_multiple (h : η.h = β • ζ.h) (b : ℤ) (L : ℕ) : η.HZ b L = β • ζ.HZ b L := by
  unfold Bond.HZ
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Bond.bondF
  split_ifs
  · rw [h,← Complex.coe_smul,map_smul,Complex.coe_smul]
  · rw [smul_zero]

lemma Kloc_multiple (h : η.h = β • ζ.h) (v : Loc d) : η.Kloc v = (β:ℂ) • ζ.Kloc v := by
  obtain ⟨r,hr⟩ := v.2
  apply Subtype.ext
  change _ = (β:ℂ) • ((ζ.Kloc v : Loc d) : Hs d)
  rw [η.Kloc_coe,ζ.Kloc_coe,η.Kfun_eq hr (b := -(r:ℤ)-1) (L := 2*r+3) (by omega)
      (by push_cast; omega),
    ζ.Kfun_eq hr (b := -(r:ℤ)-1) (L := 2*r+3) (by omega) (by push_cast; omega),
    η.KΛ_eq_emb,ζ.KΛ_eq_emb,HZ_multiple h,← emb_smul,Complex.coe_smul,smul_sub,smul_mul_assoc,
    mul_smul_comm]

/-- The generator moves across a matrix element of the dynamics. -/
lemma InvariantForm.pairing (F : InvariantForm η) (v w : Loc d) (t : ℝ) :
    ⟪F.embed (η.Kloc v),F.U t (F.embed w)⟫_ℂ = ⟪F.embed v,F.U t (F.embed (η.Kloc w))⟫_ℂ := by
  have h₁ := F.deriv v 0
  have h₂ := (F.deriv w (0+t)).comp_add_const 0 t
  have h₃ := h₁.inner ℂ h₂
  have h₄ : (fun s : ℝ => ⟪F.U s (F.embed v),F.U (s+t) (F.embed w)⟫_ℂ) =
      fun _ => ⟪F.embed v,F.U t (F.embed w)⟫_ℂ := by
    funext s
    rw [← ContinuousLinearMap.adjoint_inner_right,F.group.adj]
    have h₅ : F.U (-s) (F.U (s+t) (F.embed w)) = F.U t (F.embed w) := by
      rw [← ContinuousLinearMap.mul_apply,← F.group.add,neg_add_cancel_left]
    rw [h₅]
  have h₅ := (h₃.congr_deriv rfl).unique (h₄ ▸ hasDerivAt_const (0:ℝ) _)
  rw [zero_add,F.group.zero] at h₅
  simp only [ContinuousLinearMap.one_apply,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_I] at h₅
  have h₆ : Complex.I*(⟪F.embed v,F.U t (F.embed (η.Kloc w))⟫_ℂ -
      ⟪F.embed (η.Kloc v),F.U t (F.embed w)⟫_ℂ) = 0 := by
    rw [← h₅]; ring
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₆).resolve_left Complex.I_ne_zero)).symm

namespace GibbsLimit

/-- The Gibbs limit at the inverse temperature `β`, as a limit at parameter one for `β` times the
interaction. The covariance is the same. -/
def absorb (g : GibbsLimit ζ β) (h : η.h = β • ζ.h) : GibbsLimit η 1 where
  conserved := conserves_zero η
  real := Matrix.conjTranspose_zero
  Q := g.Q
  limit v w x := (g.converges v w x).congr fun n => by
    rw [fieldEnergy_zero,one_smul,HZ_multiple h]
    simp only [covariance,connected,gibbs_flow]
    rfl
  C := g.C
  B := g.B
  rate := g.rate
  coefficient := g.coefficient
  growth := g.growth
  decay := g.decay
  cluster := g.cluster

variable (g : GibbsLimit ζ β) (h : η.h = β • ζ.h)

/-- The dynamics of an interaction at the inverse temperature `β`, on the thermal Hilbert space of
`β` times the interaction at parameter one. -/
def absorbed : Equilibrium (g.absorb h).form.H := g.equilibrium

lemma absorbed_shift : (g.absorbed h).T = (g.absorb h).form.T := rfl

lemma absorbed_core (a : Loc d) : (g.absorb h).form.embed a ∈ (g.absorbed h).core := ⟨a,rfl⟩

lemma absorbed_inner (a b : Loc d) (t : ℝ) :
    ⟪(g.absorb h).form.embed a,(g.absorbed h).U t ((g.absorb h).form.embed b)⟫_ℂ =
      ⟪g.form.embed a,g.form.U t (g.form.embed b)⟫_ℂ := rfl

/-- A charge of the dynamics, on the Hilbert space of the state at parameter one. -/
def absorbedCharge (A : Charge g.equilibrium) : Charge (g.absorbed h) := A

lemma absorbedCharge_q (A : Charge g.equilibrium) {a : Loc d} (ha : A.q = g.form.embed a) :
    (g.absorbedCharge h A).q = (g.absorb h).form.embed a := ha

lemma absorbedCharge_variance (A : Charge g.equilibrium) (k t : ℝ) :
    (g.absorbedCharge h A).spectrum.variance k t = A.spectrum.variance k t := rfl

lemma absorbedCharge_tempered (A : Charge g.equilibrium) {C : ℝ} {p : ℕ}
    (ht : g.equilibrium.Tempered A.j C p) :
    (g.absorbed h).Tempered (g.absorbedCharge h A).j C p := ht

lemma absorbed_derivative {a : Loc d} {s : Finset ℕ} {z : ℕ → ℂ} {y : ℕ → Loc d}
    (hd : HasDerivAt (fun t => g.form.U t (g.form.embed a)) (∑ j ∈ s, z j • g.form.embed (y j)) 0) :
    HasDerivAt (fun t => (g.absorbed h).U t ((g.absorb h).form.embed a))
      (∑ j ∈ s, z j • (g.absorb h).form.embed (y j)) 0 := hd

lemma absorbed_commute (s t : ℝ) : Commute ((g.absorb h).form.U s) ((g.absorbed h).U t) := by
  refine (InvariantForm.commute_of_pairing (F := (g.absorb h).form) ((g.absorbed h).U t)
    (fun v w => ?_) s).symm
  rw [Kloc_multiple h,Kloc_multiple h,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]
  exact congrArg _ (g.form.pairing v w t)

/-- An operator that is a limit on local observables commutes with the dynamics as soon as the
same limit at the inverse temperature `β` does. -/
lemma absorbed_limit {A : (g.absorb h).form.H →L[ℂ] (g.absorb h).form.H}
    {B : g.form.H →L[ℂ] g.form.H} {f : Loc d → ℕ → Loc d}
    (hA : ∀ a, Tendsto (fun n => (g.absorb h).form.embed (f a n)) atTop
      (𝓝 (A ((g.absorb h).form.embed a))))
    (hB : ∀ a, Tendsto (fun n => g.form.embed (f a n)) atTop (𝓝 (B (g.form.embed a)))) {t : ℝ}
    (hc : B * g.form.U t = g.form.U t * B) : Commute A ((g.absorbed h).U t) := by
  have he : A = B := by
    refine ContinuousLinearMap.ext fun x => DenseRange.induction_on g.form.dense x
      (isClosed_eq A.continuous B.continuous) fun a => ?_
    exact tendsto_nhds_unique (hA a) (hB a)
  rw [he]
  exact hc

end GibbsLimit
end Kpz.ThermalTransport
