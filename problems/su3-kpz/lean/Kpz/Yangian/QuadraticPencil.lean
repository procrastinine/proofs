import Kpz.Yangian.Pencil

/-!
# Singular parameters of a quadratic family of linear equations

Injectivity at one point implies injectivity away from a finite set.
Linearizing a quadratic equation doubles the dimension of the domain,
and no square matrix of constraints is required.
-/

noncomputable section

open Filter LinearMap

namespace Kpz.Yangian

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def QuadraticFamily (D : ℝ → E →ₗ[ℂ] F) : Prop :=
  ∃ P Q : E →ₗ[ℂ] F, ∀ t x, D t x = D 0 x + (t:ℂ) • P x + (t:ℂ)^2 • Q x

namespace QuadraticFamily

variable {D : ℝ → E →ₗ[ℂ] F}

lemma shift (h : QuadraticFamily D) (p : ℝ) :
    ∃ P Q : E →ₗ[ℂ] F, ∀ t x,
      D t x = D p x + ((t:ℂ)-p) • (P x + ((t:ℂ)-p) • Q x) := by
  obtain ⟨P,Q,he⟩ := h
  refine ⟨P + (2*(p:ℂ)) • Q,Q,fun t x => ?_⟩
  rw [he t,he p,LinearMap.add_apply,LinearMap.smul_apply]
  module

lemma precomp {G : Type*} [AddCommGroup G] [Module ℂ G] (h : QuadraticFamily D)
    (L : G →ₗ[ℂ] E) : QuadraticFamily (fun t => (D t).comp L) := by
  obtain ⟨P,Q,he⟩ := h
  exact ⟨P.comp L,Q.comp L,fun t x => he t (L x)⟩

lemma prod {G : Type*} [AddCommGroup G] [Module ℂ G] {D' : ℝ → E →ₗ[ℂ] G}
    (h : QuadraticFamily D) (h' : QuadraticFamily D') :
    QuadraticFamily (fun t => (D t).prod (D' t)) := by
  obtain ⟨P,Q,he⟩ := h
  obtain ⟨P',Q',he'⟩ := h'
  exact ⟨P.prod P',Q.prod Q',fun t x => Prod.ext (he t x) (he' t x)⟩

lemma const (P : E →ₗ[ℂ] F) : QuadraticFamily (fun _ => P) :=
  ⟨0,0,by intros; simp⟩

/-- A singular vector x at a different parameter gives an eigenvector
(x,(t-p)x) for an endomorphism independent of t. -/
theorem cofinite_injective [FiniteDimensional ℂ E] (h : QuadraticFamily D)
    (p : ℝ) (hi : Function.Injective (D p)) :
    ∀ᶠ t : ℝ in cofinite, Function.Injective (D t) := by
  obtain ⟨P,Q,he⟩ := h.shift p
  obtain ⟨L,hL⟩ := (D p).exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  let A := LinearMap.fst ℂ E E
  let B := LinearMap.snd ℂ E E
  let T : Module.End ℂ (E × E) := (-(L.comp (P.comp A + Q.comp B))).prod A
  have hinj : Function.Injective (fun t : ℝ => ((t:ℂ)-p)⁻¹) :=
    fun _ _ hxy => Complex.ofReal_injective (sub_left_inj.mp (inv_injective hxy))
  apply mem_cofinite.mpr
  apply (T.finite_hasEigenvalue.preimage hinj.injOn).subset
  intro t ht
  change ¬ Function.Injective (D t) at ht
  have hne : (t:ℂ)-p ≠ 0 := sub_ne_zero.mpr fun e => ht (Complex.ofReal_injective e ▸ hi)
  rw [← ker_eq_bot, ker_eq_bot'] at ht
  push Not at ht
  obtain ⟨x,hx,hx0⟩ := ht
  let z : ℂ := t-p
  let y : E × E := (x,z • x)
  have hy : T y = z⁻¹ • y := by
    rw [he,← eq_neg_iff_add_eq_zero] at hx
    have hx' := congrArg L hx
    rw [← comp_apply,hL,id_apply,map_neg,map_smul] at hx'
    apply Prod.ext
    · change -L (P x + Q (z • x)) = z⁻¹ • x
      rw [map_smul,eq_comm,inv_smul_eq_iff₀ hne,smul_neg]
      exact hx'
    · exact (inv_smul_smul₀ hne x).symm
  change T.HasEigenvalue z⁻¹
  apply Module.End.hasEigenvalue_iff.mpr
  intro hz
  have hmem : y ∈ T.eigenspace z⁻¹ := Module.End.mem_eigenspace_iff.mpr hy
  rw [hz] at hmem
  exact hx0 (congrArg Prod.fst ((Submodule.mem_bot ℂ).mp hmem))

end QuadraticFamily
end Kpz.Yangian
