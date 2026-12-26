import Kpz.ThermalTransport.Static

/-!
# The space of centered thermal observables

Completion for the covariance seminorm quotients out the scalar
operators and any other null vectors. Translation extends by continuity.
The commutator need not be bounded, so it is defined only on the image
of local observables, after checking that it respects null vectors.
-/

noncomputable section

open Kpz.Setting UniformSpace
open scoped InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

/-- A positive form on local operators invariant under shifts and the
Hamiltonian. Static covariance and each of its momentum densities give
forms of this kind. They can have quite different null spaces. -/
structure InvariantForm (η : Bond d) where
  Q : Loc d → Loc d → ℂ
  hermitian : ∀ v w, starRingEnd ℂ (Q v w) = Q w v
  add : ∀ v w u, Q (v+w) u = Q v u + Q w u
  smul : ∀ (z : ℂ) v w, Q (z • v) w = starRingEnd ℂ z * Q v w
  nonneg : ∀ v, 0 ≤ (Q v v).re
  invariant : ∀ x v w, Q (translate x v) (translate x w) = Q v w
  symmetric : ∀ v w, Q (η.Kloc v) w = Q v (η.Kloc w)
  C : ℝ
  B : ℝ
  coefficient : 1 ≤ C
  growth : 1 ≤ B
  diagonal : ∀ v r, Supported v r → ‖Q v v‖ ≤ C^2 * B^(r+r) * ‖v‖ * ‖v‖

/-- The form of the centered thermal Hilbert space. -/
def GibbsLimit.form {f : Yangian.One d} (G : GibbsLimit η β f) : InvariantForm η where
  Q := G.Q
  hermitian := G.hermitian
  add := G.add
  smul := G.smul
  nonneg := G.nonneg
  invariant := G.invariant
  symmetric := G.symmetric
  C := G.C
  B := G.B
  coefficient := G.coefficient
  growth := G.growth
  diagonal v r hv := by
    have h0 : translate 0 v = v := Subtype.ext (Sh_zero _)
    simpa [h0] using G.cluster v v r r hv hv 0

theorem GibbsLimit.C_pos {f : Yangian.One d} (G : GibbsLimit η β f) : 0 < G.C := one_pos.trans_le G.coefficient
theorem GibbsLimit.B_pos {f : Yangian.One d} (G : GibbsLimit η β f) : 0 < G.B := one_pos.trans_le G.growth

namespace InvariantForm

variable (G : InvariantForm η)

/-- Local observables with the norm of the Gibbs state. -/
def Pre (_ : InvariantForm η) : Type := Loc d

instance : AddCommGroup G.Pre := inferInstanceAs (AddCommGroup (Loc d))
instance : Module ℂ G.Pre := inferInstanceAs (Module ℂ (Loc d))

def toPre : Loc d ≃ₗ[ℂ] G.Pre := LinearEquiv.refl ℂ _

abbrev preInner : PreInnerProductSpace.Core ℂ G.Pre where
  inner x y := G.Q (G.toPre.symm x) (G.toPre.symm y)
  conj_inner_symm x y := G.hermitian _ _
  re_inner_nonneg x := G.nonneg _
  add_left x y z := by rw [map_add,G.add]
  smul_left x y z := by rw [map_smul,G.smul]

instance : SeminormedAddCommGroup G.Pre :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := G.preInner)
instance : InnerProductSpace ℂ G.Pre := InnerProductSpace.ofCore G.preInner

/-- The centered Hilbert space of the thermal state. -/
abbrev H := Completion G.Pre

/-- The image of a local observable in the completed space. -/
def embed : Loc d →ₗ[ℂ] G.H :=
  (Completion.toComplₗᵢ : G.Pre →ₗᵢ[ℂ] G.H).toLinearMap.comp G.toPre.toLinearMap

theorem inner_embed (v w : Loc d) : ⟪G.embed v,G.embed w⟫_ℂ = G.Q v w := by
  change ⟪(G.toPre v : G.H),(G.toPre w : G.H)⟫_ℂ = _
  rw [Completion.inner_coe]
  rfl

theorem dense : DenseRange G.embed := by
  show DenseRange ((fun z : G.Pre => (z : G.H)) ∘ G.toPre)
  exact Completion.denseRange_coe.comp G.toPre.surjective.denseRange (Completion.continuous_coe G.Pre)

theorem C_pos : 0 < G.C := one_pos.trans_le G.coefficient
theorem B_pos : 0 < G.B := one_pos.trans_le G.growth

/-- The conversion cost from normalized Hilbert-Schmidt to thermal norm. -/
theorem norm_embed (v : Loc d) {r : ℕ} (hv : Supported v r) :
    ‖G.embed v‖ ≤ G.C * G.B^r * ‖v‖ := by
  have hC := G.C_pos
  have hB := G.B_pos
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have h := G.diagonal v r hv
  rw [← G.inner_embed,inner_self_eq_norm_sq_to_K] at h
  simpa [pow_add,mul_pow,sq,mul_assoc,mul_left_comm,mul_comm] using h

private def preShift (x : ℤ) : G.Pre →ₗᵢ[ℂ] G.Pre where
  toLinearMap := G.toPre.toLinearMap.comp ((translate x).comp G.toPre.symm.toLinearMap)
  norm_map' v := by
    change Real.sqrt (G.Q (translate x (G.toPre.symm v)) (translate x (G.toPre.symm v))).re =
      Real.sqrt (G.Q (G.toPre.symm v) (G.toPre.symm v)).re
    rw [G.invariant]

/-- Thermal translation is an isometry by invariance of the local limit. -/
def T (x : ℤ) : G.H →ₗᵢ[ℂ] G.H :=
  ((Completion.toComplₗᵢ : G.Pre →ₗᵢ[ℂ] G.H).comp (G.preShift x)).fromCompletion

theorem T_embed (x : ℤ) (v : Loc d) : G.T x (G.embed v) = G.embed (translate x v) :=
  ((Completion.toComplₗᵢ : G.Pre →ₗᵢ[ℂ] G.H).comp (G.preShift x)).fromCompletion_apply_coe (G.toPre v)

theorem T_zero (v : G.H) : G.T 0 v = v := by
  refine DenseRange.induction_on G.dense v (isClosed_eq (G.T 0).continuous continuous_id) ?_
  intro x
  rw [G.T_embed,show translate 0 x = x from Subtype.ext (Sh_zero _)]

theorem T_add (x y : ℤ) (v : G.H) : G.T x (G.T y v) = G.T (x+y) v := by
  refine DenseRange.induction_on G.dense v
    (isClosed_eq ((G.T x).continuous.comp (G.T y).continuous) (G.T (x+y)).continuous) ?_
  intro z
  rw [G.T_embed,G.T_embed,G.T_embed,show translate x (translate y z) = translate (x+y) z
    from Subtype.ext (Sh_add x y _)]

/-- The dense subspace of centered local observables. -/
abbrev core : Submodule ℂ G.H := LinearMap.range G.embed

/-- The local commutator maps null vectors to null vectors by symmetry. -/
theorem kernel :
    LinearMap.ker G.embed.rangeRestrict ≤
      LinearMap.ker (G.embed.rangeRestrict.comp η.Kloc) := by
  intro v hv
  have hx : G.embed v = 0 :=
    congrArg (fun u : G.core => (u : G.H)) (LinearMap.mem_ker.mp hv)
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  change G.embed (η.Kloc v) = 0
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [G.inner_embed,G.symmetric,← G.inner_embed,hx,inner_zero_left]

/-- The generator induced on the local subspace after completion. -/
def K : G.core →ₗ[ℂ] G.core :=
  G.embed.rangeRestrict.liftOfSurjective G.embed.surjective_rangeRestrict
    ⟨G.embed.rangeRestrict.comp η.Kloc,G.kernel⟩

theorem K_embed (v : Loc d) :
    G.K (G.embed.rangeRestrict v) = G.embed.rangeRestrict (η.Kloc v) :=
  LinearMap.equivOfSurjective_apply _ _

theorem K_pow (v : Loc d) (n : ℕ) :
    (G.K^n) (G.embed.rangeRestrict v) = G.embed.rangeRestrict ((η.Kloc ^ n) v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ_apply,ih,G.K_embed,pow_succ_apply]

theorem K_symmetric (x y : G.core) :
    ⟪(G.K x : G.H),(y : G.H)⟫_ℂ = ⟪(x : G.H),(G.K y : G.H)⟫_ℂ := by
  obtain ⟨v,rfl⟩ := G.embed.surjective_rangeRestrict x
  obtain ⟨w,rfl⟩ := G.embed.surjective_rangeRestrict y
  rw [G.K_embed,G.K_embed]
  change ⟪G.embed (η.Kloc v),G.embed w⟫_ℂ = ⟪G.embed v,G.embed (η.Kloc w)⟫_ℂ
  rw [G.inner_embed,G.inner_embed,G.symmetric]

end InvariantForm

theorem GibbsLimit.inner_embed {f : Yangian.One d} (G : GibbsLimit η β f) (v w : Loc d) :
    ⟪G.form.embed v,G.form.embed w⟫_ℂ = G.Q v w := G.form.inner_embed v w

end Kpz.ThermalTransport
