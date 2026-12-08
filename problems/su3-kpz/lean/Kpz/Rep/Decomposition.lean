import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Traces against the commutant of a unitary representation

Let `ρ` be a representation of a group `G` on a finite-dimensional complex inner product space
`E` by isometries, and let `S` be an operator commuting with every `ρ g`.  Splitting `E`
orthogonally into minimal invariant subspaces `U_i` (complete reducibility) and applying Schur's
lemma to the compression `P_{U_i} S P_{U_i}` gives

`tr(ρ(g) S) = Σ_i (tr(S P_{U_i}) / dim U_i) · tr(ρ(g) P_{U_i})`   (`trace_mul_eq_sum`),

where `tr(ρ(g) P_U)` is the character of the invariant subspace `U` (`charOn`).  This is the step
"`∫ ρ_λ(h g h^{-1}) dh = χ_λ(g) d_λ^{-1}`" of the proof of thm:mixture, in a
form that needs neither Haar measure nor the isotypic decomposition.

## Main definitions

* `Kpz.Rep.IsInvariant ρ U`, `Kpz.Rep.IsMinimalInvariant ρ U`: invariant and minimal nonzero
  invariant subspaces.
* `Kpz.Rep.charOn ρ U g = tr(ρ(g) P_U)`.

## Main results

* `Kpz.Rep.IsInvariant.orthogonal`: the orthogonal complement of an invariant subspace is invariant.
* `Kpz.Rep.exists_minimal_le`: every nonzero invariant subspace contains a minimal one.
* `Kpz.Rep.schur`: an operator preserving a minimal invariant subspace and commuting with the
  representation on it is a scalar there.
* `Kpz.Rep.trace_mul_eq_sum`: the trace formula above.
-/

noncomputable section
open scoped InnerProductSpace
open Module

namespace Kpz.Rep

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The orthogonal projection onto `U`, as a linear endomorphism. -/
abbrev proj (U : Submodule ℂ E) : Module.End ℂ E := (U.starProjection : E →ₗ[ℂ] E)

lemma proj_apply (U : Submodule ℂ E) (x : E) : proj U x = U.starProjection x := rfl

lemma proj_mul_proj (U : Submodule ℂ E) : proj U * proj U = proj U := by
  ext x
  simp only [mul_apply_eq_comp, proj_apply]
  exact U.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)

/-- The trace of an orthogonal projection is the dimension of its range. -/
lemma trace_proj (U : Submodule ℂ E) : LinearMap.trace ℂ E (proj U) = finrank ℂ U := by
  have e : proj U = U.subtype ∘ₗ (U.orthogonalProjectionOnto : E →ₗ[ℂ] U) := rfl
  rw [e, LinearMap.trace_comp_comm']
  have e2 : (U.orthogonalProjectionOnto : E →ₗ[ℂ] U) ∘ₗ U.subtype = LinearMap.id := by
    ext x
    simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [e2, LinearMap.trace_id]

variable (ρ : Representation ℂ G E)

/-- `U` is invariant under `ρ`. -/
def IsInvariant (U : Submodule ℂ E) : Prop := ∀ g, ∀ x ∈ U, ρ g x ∈ U

/-- `U` is a minimal nonzero invariant subspace (an irreducible subrepresentation). -/
structure IsMinimalInvariant (U : Submodule ℂ E) : Prop where
  ne_bot : U ≠ ⊥
  invariant : IsInvariant ρ U
  minimal : ∀ V : Submodule ℂ E, IsInvariant ρ V → V ≤ U → V = ⊥ ∨ V = U

/-- The character `g ↦ tr(ρ(g) P_U)` of a subspace `U`; for an invariant `U` it is the trace of
`ρ(g)` restricted to `U` (`charOn_eq_trace_restrict`). -/
def charOn (U : Submodule ℂ E) (g : G) : ℂ := LinearMap.trace ℂ E (ρ g * proj U)

lemma charOn_eq_trace_restrict {U : Submodule ℂ E} (hU : IsInvariant ρ U) (g : G) :
    charOn ρ U g = LinearMap.trace ℂ U ((ρ g).restrict (hU g)) := by
  have e : ρ g * proj U = (ρ g ∘ₗ U.subtype) ∘ₗ (U.orthogonalProjectionOnto : E →ₗ[ℂ] U) := rfl
  rw [charOn, e, LinearMap.trace_comp_comm']
  congr 1
  ext x
  have h := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := U) ⟨ρ g x, hU g x x.2⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, LinearMap.coe_restrict_apply]
  rw [h]

omit [FiniteDimensional ℂ E] in
lemma IsInvariant.inf {U V : Submodule ℂ E} (hU : IsInvariant ρ U) (hV : IsInvariant ρ V) :
    IsInvariant ρ (U ⊓ V) :=
  fun g x hx => ⟨hU g x hx.1, hV g x hx.2⟩

variable {ρ}

omit [FiniteDimensional ℂ E] in
lemma rep_inv_apply (g : G) (u : E) : ρ g (ρ g⁻¹ u) = u := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

omit [FiniteDimensional ℂ E] in
/-- The orthogonal complement of an invariant subspace is invariant. -/
lemma IsInvariant.orthogonal (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {U : Submodule ℂ E}
    (hU : IsInvariant ρ U) : IsInvariant ρ Uᗮ := by
  intro g y hy
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro u hu
  rw [← rep_inv_apply g u, hρ]
  exact hy _ (hU _ _ hu)

/-- The projection onto an invariant subspace commutes with the representation. -/
lemma proj_comm (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {U : Submodule ℂ E}
    (hU : IsInvariant ρ U) (g : G) : proj U * ρ g = ρ g * proj U := by
  ext x
  simp only [mul_apply_eq_comp, proj_apply]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hU g _ (U.starProjection_apply_mem x))
  intro w hw
  have h1 : ρ g x - ρ g (U.starProjection x) ∈ Uᗮ := by
    rw [← map_sub]
    exact hU.orthogonal hρ g _ (U.sub_starProjection_mem_orthogonal x)
  exact (Submodule.mem_orthogonal' _ _).1 h1 w hw

/-- Every nonzero invariant subspace contains a minimal nonzero invariant subspace. -/
lemma exists_minimal_le {N : Submodule ℂ E} (hN : IsInvariant ρ N) (hN0 : N ≠ ⊥) :
    ∃ U, IsMinimalInvariant ρ U ∧ U ≤ N := by
  classical
  have hex : ∃ k, ∃ V : Submodule ℂ E, IsInvariant ρ V ∧ V ≤ N ∧ V ≠ ⊥ ∧ finrank ℂ V = k :=
    ⟨_, N, hN, le_rfl, hN0, rfl⟩
  obtain ⟨V, hV, hVN, hV0, hVk⟩ := Nat.find_spec hex
  refine ⟨V, ⟨hV0, hV, fun V' hV' hle => ?_⟩, hVN⟩
  by_cases h0 : V' = ⊥
  · exact Or.inl h0
  · right
    have hmin := Nat.find_min' hex ⟨V', hV', hle.trans hVN, h0, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hle (hVk ▸ hmin)

/-- **Schur's lemma** for a minimal invariant subspace. -/
lemma schur {U : Submodule ℂ E} (hU : IsMinimalInvariant ρ U) (T : Module.End ℂ E)
    (hTU : ∀ x ∈ U, T x ∈ U) (hT : ∀ g, ∀ x ∈ U, T (ρ g x) = ρ g (T x)) :
    ∃ c : ℂ, ∀ x ∈ U, T x = c • x := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU.ne_bot
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hTU)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hxe : T x = c • (x : E) := by
    have := congrArg Subtype.val hx.apply_eq_smul
    simpa using this
  refine ⟨c, ?_⟩
  set V : Submodule ℂ E := U ⊓ LinearMap.ker (T - c • LinearMap.id)
  have memV : ∀ y, y ∈ V ↔ y ∈ U ∧ T y = c • y := by
    intro y
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
  have hVinv : IsInvariant ρ V := by
    intro g y hy
    obtain ⟨hyU, hyK⟩ := (memV y).1 hy
    exact (memV _).2 ⟨hU.invariant g y hyU, by rw [hT g y hyU, hyK, map_smul]⟩
  have hV0 : V ≠ ⊥ := by
    intro h
    have hxV : (x : E) ∈ V := (memV _).2 ⟨x.2, hxe⟩
    rw [h, Submodule.mem_bot] at hxV
    exact hx.2 (Subtype.ext hxV)
  rcases hU.minimal V hVinv inf_le_left with h | h
  · exact absurd h hV0
  · intro y hy
    have hyV : y ∈ V := h ▸ hy
    exact ((memV y).1 hyV).2

/-- For `U ≤ N`, the projection onto `N` splits as `P_U + P_{N ⊓ U^⊥}`. -/
lemma proj_eq_add_of_le {U N : Submodule ℂ E} (hUN : U ≤ N) :
    proj N = proj U + proj (N ⊓ Uᗮ) := by
  ext x
  simp only [LinearMap.add_apply, proj_apply]
  set N' := N ⊓ Uᗮ
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact N.add_mem (hUN (U.starProjection_apply_mem x))
      (inf_le_left (a := N) (b := Uᗮ) (N'.starProjection_apply_mem x))
  · intro w hw
    have hw' : w - U.starProjection w ∈ N' :=
      ⟨N.sub_mem hw (hUN (U.starProjection_apply_mem w)), U.sub_starProjection_mem_orthogonal w⟩
    have hN'U : N'.starProjection x ∈ Uᗮ := (inf_le_right (a := N) (b := Uᗮ))
      (N'.starProjection_apply_mem x)
    have e1 : ⟪x - (U.starProjection x + N'.starProjection x), U.starProjection w⟫_ℂ = 0 := by
      rw [show x - (U.starProjection x + N'.starProjection x) =
        (x - U.starProjection x) - N'.starProjection x by abel, inner_sub_left,
        (Submodule.mem_orthogonal' _ _).1 (U.sub_starProjection_mem_orthogonal x) _
          (U.starProjection_apply_mem w),
        (Submodule.mem_orthogonal' _ _).1 hN'U _ (U.starProjection_apply_mem w), sub_zero]
    have e2 : ⟪x - (U.starProjection x + N'.starProjection x), w - U.starProjection w⟫_ℂ = 0 := by
      rw [show x - (U.starProjection x + N'.starProjection x) =
        (x - N'.starProjection x) - U.starProjection x by abel, inner_sub_left,
        (Submodule.mem_orthogonal' _ _).1 (N'.sub_starProjection_mem_orthogonal x) _ hw',
        (Submodule.mem_orthogonal _ _).1 hw'.2 _ (U.starProjection_apply_mem x), sub_zero]
    have e : w = U.starProjection w + (w - U.starProjection w) := by abel
    rw [e, inner_add_right, e1, e2, add_zero]

/-- On a minimal invariant subspace `U`, the compression of an operator `S` of the commutant is
a scalar `c`; then `tr(ρ(g) S P_U) = c · tr(ρ(g) P_U)` and `tr(S P_U) = c · dim U`. -/
lemma trace_mul_proj_of_minimal (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (S : Module.End ℂ E) (hS : ∀ g, S * ρ g = ρ g * S) {U : Submodule ℂ E}
    (hU : IsMinimalInvariant ρ U) :
    ∃ c : ℂ, LinearMap.trace ℂ E (S * proj U) = c * finrank ℂ U ∧
      ∀ g, LinearMap.trace ℂ E (ρ g * S * proj U) = c * charOn ρ U g := by
  obtain ⟨c, hc⟩ := schur hU (proj U * S) (fun x _ => U.starProjection_apply_mem _)
    (fun g x _ => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp S, hS g,
        mul_apply_eq_comp, ← mul_apply_eq_comp (proj U), proj_comm hρ hU.invariant g,
        mul_apply_eq_comp])
  have hPSP : proj U * S * proj U = c • proj U := by
    ext x
    simp only [mul_apply_eq_comp, LinearMap.smul_apply]
    exact hc _ (U.starProjection_apply_mem x)
  have key : ∀ X : Module.End ℂ E, LinearMap.trace ℂ E (X * proj U) =
      LinearMap.trace ℂ E (proj U * X * proj U) := by
    intro X
    rw [← proj_mul_proj U, ← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, proj_mul_proj]
  refine ⟨c, ?_, fun g => ?_⟩
  · rw [key, hPSP, map_smul, trace_proj, smul_eq_mul]
  · have e : proj U * (ρ g * S) * proj U = ρ g * (proj U * S * proj U) :=
      calc proj U * (ρ g * S) * proj U = (proj U * ρ g) * S * proj U := by simp only [mul_assoc]
        _ = (ρ g * proj U) * S * proj U := by rw [proj_comm hρ hU.invariant g]
        _ = ρ g * (proj U * S * proj U) := by simp only [mul_assoc]
    rw [key, e, hPSP, mul_smul_comm, map_smul, smul_eq_mul, charOn]

/-- **Traces against the commutant.**  For an operator `S` commuting with the isometric
representation `ρ` and an invariant subspace `N`, there are finitely many minimal invariant
subspaces `U_i ≤ N` with
`tr(ρ(g) S P_N) = Σ_i (tr(S P_{U_i}) / dim U_i) · tr(ρ(g) P_{U_i})` for every `g`. -/
theorem trace_mul_eq_sum (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (S : Module.End ℂ E)
    (hS : ∀ g, S * ρ g = ρ g * S) (N : Submodule ℂ E) (hN : IsInvariant ρ N) :
    ∃ (n : ℕ) (U : Fin n → Submodule ℂ E), (∀ i, IsMinimalInvariant ρ (U i)) ∧
      ∀ g, LinearMap.trace ℂ E (ρ g * S * proj N) =
        ∑ i, LinearMap.trace ℂ E (S * proj (U i)) / finrank ℂ (U i) * charOn ρ (U i) g := by
  induction h : finrank ℂ N using Nat.strong_induction_on generalizing N with
  | _ k ih =>
  by_cases hN0 : N = ⊥
  · refine ⟨0, Fin.elim0, fun i => i.elim0, fun g => ?_⟩
    subst hN0
    simp [proj, Submodule.starProjection_bot]
  obtain ⟨U, hU, hUN⟩ := exists_minimal_le hN hN0
  set N' := N ⊓ Uᗮ
  have hN' : IsInvariant ρ N' := hN.inf ρ (hU.invariant.orthogonal hρ)
  have hlt : finrank ℂ N' < k := by
    rw [← h]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq => hU.ne_bot ?_)
    rw [eq_bot_iff]
    intro x hx
    have hxN' : x ∈ N' := heq ▸ hUN hx
    have : x ∈ U ⊓ Uᗮ := ⟨hx, hxN'.2⟩
    rwa [Submodule.inf_orthogonal_eq_bot] at this
  obtain ⟨n, U', hU', hsum⟩ := ih _ hlt N' hN' rfl
  obtain ⟨c, hc1, hc2⟩ := trace_mul_proj_of_minimal hρ S hS hU
  have hd : (finrank ℂ U : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.2 fun h0 => hU.ne_bot (Submodule.finrank_eq_zero.1 h0)
  refine ⟨n + 1, Fin.cons U U', fun i => Fin.cases hU hU' i, fun g => ?_⟩
  rw [Fin.sum_univ_succ, proj_eq_add_of_le hUN, mul_add, map_add, hc2 g, hsum g]
  show c * charOn ρ U g + ∑ i, LinearMap.trace ℂ E (S * proj (U' i)) / finrank ℂ (U' i) *
      charOn ρ (U' i) g = LinearMap.trace ℂ E (S * proj U) / finrank ℂ U * charOn ρ U g +
      ∑ i, LinearMap.trace ℂ E (S * proj (U' i)) / finrank ℂ (U' i) * charOn ρ (U' i) g
  rw [hc1, mul_div_cancel_right₀ _ hd]

end Kpz.Rep
