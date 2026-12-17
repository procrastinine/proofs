import Kpz.Yangian.RootSpan
import Kpz.Yangian.VectorWeight

/-!
# Highest weight seen by a linear map on the spin algebra

For a linear map which is nonzero on the represented Lie algebra,
choose a weight of greatest height on which it is nonzero. Applying
any raising operator to the input now gives zero after the map.
This works also when the maximal weight is zero or a negative root.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] (R : RootBasis V I J)

def AdjointWeight (M : One d) (ν : I → ℝ) : Prop :=
  ∀ a, adM (R.H a) M = (ν a : ℂ) • M

def rootOrZero (ν : I → ℝ) : Prop :=
  ν = 0 ∨ (∃ i, ν = R.rootWeight i) ∨ ∃ i, ν = -R.rootWeight i

theorem finite_rootOrZero : {ν | R.rootOrZero ν}.Finite := by
  apply Set.Finite.subset (((Set.finite_range R.rootWeight).union
    (Set.finite_range (fun i => -R.rootWeight i))).insert 0)
  rintro ν (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩)
  · exact Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩)

theorem adjoint_cartan (a : I) : R.AdjointWeight (R.H a) 0 := by
  intro b
  rw [R.abelian, Pi.zero_apply, Complex.ofReal_zero, zero_smul]

theorem adjoint_raise (i : J) : R.AdjointWeight (R.E i) (R.rootWeight i) :=
  fun a => R.eig a i

theorem adjoint_lower (i : J) : R.AdjointWeight (R.F i) (-R.rootWeight i) := by
  intro a
  rw [R.eig_lower, Pi.neg_apply, Complex.ofReal_neg, rootWeight]

theorem lie_expansion {M : One d} (hm : M ∈ lieImage V) :
    (V.cT : ℂ) • M =
    (∑ a, ntr (R.H a * M) • R.H a) +
      ∑ i, (ntr (R.F i * M) • R.E i + ntr (R.E i * M) • R.F i) := by
  rw [← coupling_project hm, R.dual_basis]
  simp only [add_mul, Finset.sum_mul, trR_add, trR_sum, ← mul_kronecker_mul,
    trR_kron, mul_one, RootBrackets.F]

variable {R} {M L : One d} {ν μ : I → ℝ}

theorem AdjointWeight.orthogonal (hm : R.AdjointWeight M ν)
    (hl : R.AdjointWeight L μ) (hne : ν ≠ -μ) : ntr (L * M) = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  have he := ntr_ad (R.H a) L M
  rw [hl, hm, smul_mul_assoc, mul_smul_comm, ntr_smul, ntr_smul,
    ← add_eq_zero_iff_eq_neg, ← add_mul] at he
  have hn : μ a + ν a ≠ 0 := by
    rw [add_comm, Ne, add_eq_zero_iff_eq_neg]
    exact ha
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn)

theorem AdjointWeight.mem (hw : R.AdjointWeight M ν)
    (hV : V.cT ≠ 0) (hm : M ∈ lieImage V) (hn : M ≠ 0) : R.rootOrZero ν := by
  by_contra he
  unfold rootOrZero at he
  push Not at he
  obtain ⟨h₀,hp,hm'⟩ := he
  have hc (a : I) := hw.orthogonal (R.adjoint_cartan a) (by rwa [neg_zero])
  have hp' (i : J) := hw.orthogonal (R.adjoint_lower i) (by rw [neg_neg]; exact hp i)
  have hm'' (i : J) := hw.orthogonal (R.adjoint_raise i) (hm' i)
  have he := R.lie_expansion hm
  simp only [hc, hp', hm'', zero_smul, add_zero, Finset.sum_const_zero] at he
  exact (smul_ne_zero (by exact_mod_cast hV : (V.cT : ℂ) ≠ 0) hn) he

theorem AdjointWeight.raised (hw : R.AdjointWeight M ν) (i : J) :
    R.AdjointWeight (adM (R.E i) M) (R.rootWeight i + ν) := by
  intro a
  rw [ad_derivation, R.eig, hw a, ad_smul_left, map_smul, ← add_smul,
    Pi.add_apply, Complex.ofReal_add, rootWeight]

variable (R) {U : Type*} [AddCommGroup U] [Module ℂ U] (T : One d →ₗ[ℂ] U)

lemma nonzero_component (hV : V.cT ≠ 0) {b : Fin N} (hb : T (V.T b) ≠ 0) :
    ∃ ν X, X ∈ lieImage V ∧ R.AdjointWeight X ν ∧ T X ≠ 0 := by
  by_contra! h
  have hc (a : I) := h 0 _ (R.cartan a) (R.adjoint_cartan a)
  have hp (i : J) := h _ _ (R.root i) (R.adjoint_raise i)
  have hm (i : J) := h _ _ (lieImage_star (R.root i)) (R.adjoint_lower i)
  have he := congrArg T (R.spin_expansion b)
  simp only [map_add, map_sum, map_smul, hc, hp, RootBrackets.F, hm,
    smul_zero, add_zero, Finset.sum_const_zero] at he
  exact smul_ne_zero (by exact_mod_cast hV : (V.cT : ℂ) ≠ 0) hb he

/-- A nonzero weight component with all higher components killed. -/
theorem maximal_component_in (hV : V.cT ≠ 0) {b : Fin N} (hb : T (V.T b) ≠ 0)
    {u : I → ℝ} (hu : ∀ i, 0 < R.values u i) :
    ∃ ν X, X ∈ lieImage V ∧ R.AdjointWeight X ν ∧ T X ≠ 0 ∧
      ∀ i, T (adM (R.E i) X) = 0 := by
  classical
  let W : Set (I → ℝ) := {ν | ∃ X, X ∈ lieImage V ∧ R.AdjointWeight X ν ∧ T X ≠ 0}
  have hf : W.Finite := by
    apply R.finite_rootOrZero.subset
    rintro ν ⟨X,hx,hw,ht⟩
    exact hw.mem hV hx (fun h => ht (h ▸ T.map_zero))
  have hn : W.Nonempty := R.nonzero_component T hV hb
  obtain ⟨ν,hν,hmax⟩ := hf.exists_maximalFor (fun w : I → ℝ => ∑ a, u a * w a) W hn
  obtain ⟨X,hx,hw,ht⟩ := hν
  refine ⟨ν,X,hx,hw,ht,?_⟩
  intro i
  by_contra he
  have hm : R.rootWeight i + ν ∈ W :=
    ⟨_, lieImage_ad (R.root i) hx, hw.raised i, he⟩
  have hlt : (∑ a, u a * ν a) < (∑ a, u a * (R.rootWeight i + ν) a) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact lt_add_of_pos_left _ (hu i)
  exact (not_le_of_gt hlt) (hmax hm hlt.le)

theorem maximal_component (hV : V.cT ≠ 0) {b : Fin N} (hb : T (V.T b) ≠ 0)
    {u : I → ℝ} (hu : ∀ i, 0 < R.values u i) :
    ∃ ν X, R.rootOrZero ν ∧ R.AdjointWeight X ν ∧ T X ≠ 0 ∧
      ∀ i, T (adM (R.E i) X) = 0 := by
  obtain ⟨ν,X,hx,hw,ht,hm⟩ := R.maximal_component_in T hV hb hu
  exact ⟨ν,X,hw.mem hV hx (fun h => ht (h ▸ T.map_zero)),hw,ht,hm⟩

end Kpz.Yangian.RootBasis
