import Kpz.Yangian.LieMetric

/-!
# Trace projections on finite operator spaces

A subspace closed under adjoints has a nondegenerate bilinear trace
pairing. The corresponding projection intertwines left and right
multiplication by every matrix preserving the subspace on both sides.
-/

noncomputable section

open Matrix Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian

variable {ι : Type*} [Fintype ι]

section Projection

def traceDual : (Matrix ι ι ℂ) →ₗ[ℂ] Module.Dual ℂ (Matrix ι ι ℂ) where
  toFun A :=
    { toFun := fun B => trace (A * B)
      map_add' := fun _ _ => by rw [mul_add, trace_add]
      map_smul' := fun _ _ => by rw [mul_smul_comm, trace_smul, RingHom.id_apply] }
  map_add' A B := by ext; simp [add_mul, trace_add]
  map_smul' c A := by ext; simp [trace_smul]

theorem trace_dual (f : Module.Dual ℂ (Matrix ι ι ℂ)) : ∃ A : (Matrix ι ι ℂ), ∀ B, f B = trace (A*B) := by
  have hinj : Function.Injective (traceDual (ι := ι)) := by
    intro A B he
    exact Matrix.ext_iff_trace_mul_right.mpr (fun M => LinearMap.congr_fun he M)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := (Matrix ι ι ℂ))).symm).mp hinj
  obtain ⟨A,hA⟩ := hs f
  exact ⟨A,fun B => (LinearMap.congr_fun hA B).symm⟩

variable (S : Submodule ℂ (Matrix ι ι ℂ))

def traceRestrict : (Matrix ι ι ℂ) →ₗ[ℂ] Module.Dual ℂ S :=
  (LinearMap.dualMap S.subtype).comp traceDual

def SelfAdjointSpace : Prop := ∀ A : (Matrix ι ι ℂ), A ∈ S → Aᴴ ∈ S

structure TraceProjection (P : Module.End ℂ (Matrix ι ι ℂ)) : Prop where
  mem : ∀ A, P A ∈ S
  pair : ∀ A B : (Matrix ι ι ℂ), B ∈ S → trace (P A * B) = trace (A * B)

variable {S}

theorem SelfAdjointSpace.ext (hs : SelfAdjointSpace S)
    {A B : (Matrix ι ι ℂ)} (ha : A ∈ S) (hb : B ∈ S)
    (he : ∀ M : (Matrix ι ι ℂ), M ∈ S → trace (A * M) = trace (B * M)) : A = B := by
  have hh := he _ (hs _ (S.sub_mem ha hb))
  rw [← sub_eq_zero, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff,
    trace_mul_comm, sub_mul, trace_sub, hh, sub_self]

theorem SelfAdjointSpace.projection (hs : SelfAdjointSpace S) :
    ∃ P : Module.End ℂ (Matrix ι ι ℂ), TraceProjection S P := by
  let F : S →ₗ[ℂ] Module.Dual ℂ S := (traceRestrict S).comp S.subtype
  have hf : Function.Injective F := by
    intro A B he
    exact Subtype.ext (hs.ext A.property B.property
      (fun M hM => LinearMap.congr_fun he (⟨M,hM⟩ : S)))
  let e := F.linearEquivOfInjective hf (Subspace.dual_finrank_eq (K := ℂ) (V := S)).symm
  refine ⟨S.subtype.comp (e.symm.toLinearMap.comp (traceRestrict S)), ?_⟩
  constructor
  · exact fun _ => Subtype.property _
  · intro A B hB
    have he : F (e.symm (traceRestrict S A)) = traceRestrict S A :=
      e.apply_symm_apply _
    exact LinearMap.congr_fun he (⟨B,hB⟩ : S)

variable {P : Module.End ℂ (Matrix ι ι ℂ)}

lemma TraceProjection.fix (hp : TraceProjection S P) (hs : SelfAdjointSpace S)
    {A : (Matrix ι ι ℂ)} (ha : A ∈ S) : P A = A :=
  hs.ext (hp.mem A) ha (hp.pair A)

lemma TraceProjection.left (hp : TraceProjection S P) (hs : SelfAdjointSpace S)
    {T : (Matrix ι ι ℂ)} (hl : ∀ A : (Matrix ι ι ℂ), A ∈ S → T * A ∈ S) (hr : ∀ A : (Matrix ι ι ℂ), A ∈ S → A * T ∈ S) (A : (Matrix ι ι ℂ)) :
    P (T*A) = T * P A := by
  apply hs.ext (hp.mem _) (hl _ (hp.mem _))
  intro B hb
  rw [hp.pair _ _ hb, mul_assoc, mul_assoc, trace_mul_comm T,
    trace_mul_comm T, mul_assoc, mul_assoc, hp.pair A _ (hr B hb)]

lemma TraceProjection.right (hp : TraceProjection S P) (hs : SelfAdjointSpace S)
    {T : (Matrix ι ι ℂ)} (hl : ∀ A : (Matrix ι ι ℂ), A ∈ S → T * A ∈ S) (hr : ∀ A : (Matrix ι ι ℂ), A ∈ S → A * T ∈ S) (A : (Matrix ι ι ℂ)) :
    P (A*T) = P A * T := by
  apply hs.ext (hp.mem _) (hr _ (hp.mem _))
  intro B hb
  rw [hp.pair _ _ hb, mul_assoc, mul_assoc, hp.pair A _ (hl B hb)]

end Projection

end Kpz.Yangian
