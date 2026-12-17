import Kpz.Yangian.Descendants

/-!
# The adjoint exclusion from Dynkin labels

The argument needs only the eigenvalues on the highest line.
Equality of lowering-word inner products transports the weighted
operators to the adjoint action, where a perpendicular Cartan
direction gives a strictly positive pairing.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {R : RootBasis V I J}
    {v : One d} {θ : J}

namespace RootBasis.Desc

lemma lowered (hV : V.cT ≠ 0) (ht : R.E θ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c • R.linearH (R.rootWeight θ) = -adM (R.E θ) (R.F θ) ∧
      R.Desc v θ (R.F θ * v) (c • R.linearH (R.rootWeight θ)) := by
  have hz : ntr (R.F θ * R.E θ) ≠ 0 := by
    intro hz
    have hp := re_ntr_conjTranspose_mul_self_pos _ ht
    rw [RootBrackets.F] at hz
    rw [hz] at hp
    simp at hp
  have hc : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
  let c := -((V.cT : ℂ)⁻¹ * ntr (R.F θ * R.E θ))
  have he : c • R.linearH (R.rootWeight θ) = -adM (R.E θ) (R.F θ) := by
    unfold c rootWeight
    rw [neg_smul,← smul_smul,← R.coroot_formula,inv_smul_smul₀ hc]
  refine ⟨c,neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc) hz),he,?_⟩
  rw [he,← ad_skew]
  exact .lower θ .highest

lemma weighted (hv : R.RootEigen v θ) (hV : V.cT ≠ 0)
    (hE : ∀ i, R.E i * v = 0) (hg : R.Grading θ (R.values (R.rootWeight θ)))
    {c : ℂ} (hl : R.Desc v θ (R.F θ * v) (c • R.linearH (R.rootWeight θ))) (u : I → ℝ) :
    R.Desc v θ (R.K (R.values u) * (R.F θ * v))
      (c • Adjoint.weightedCoroots R (R.rootWeight θ) u) := by
  rw [RootBrackets.K,RootBrackets.weighted,Finset.sum_mul,Adjoint.weightedCoroots,Finset.smul_sum]
  apply sum
  intro i
  have he := (hl.raise hv hV hE hg i).lower i
  rw [map_smul,ad_skew (R.E i),R.linearH_eig,map_smul,map_neg,map_smul,
    ad_skew (R.F i),← mul_assoc] at he
  simp only [smul_neg,neg_neg] at he
  rw [smul_mul_assoc,← smul_smul,smul_comm c (R.values u i : ℂ)]
  exact he.smul _

theorem adjoint_exclusion (hv : R.RootEigen v θ) (hV : V.cT ≠ 0)
    (hE : R.Highest v) (hn : v ≠ 0) (hg : R.Grading θ (R.values (R.rootWeight θ)))
    (ht : R.E θ ≠ 0) {i j : J} (hi : R.E i ≠ 0) (hij : R.N i j θ ≠ 0)
    {s : I → ℝ} (hs : R.values s i ≠ R.values s j) : ¬ R.Commuting := by
  intro hk
  obtain ⟨u,hθ,hu⟩ := hg.perpendicular hij hs
  obtain ⟨c,hc,he,hl⟩ := lowered (v := v) hV ht
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp
    (hE.eigenline hg hV (hk (R.rootWeight θ) u))
  have hp := hl.weighted hv hV hE.annihilated hg u
  rw [← hz] at hp
  have hj := (hl.smul z).unique hp hv hV hE.annihilated hg hn
  rw [he] at hj
  have hh := congrArg (fun X => ntr (R.linearH u * X)) hj
  rw [smul_neg,← neg_smul,mul_smul_comm,ntr_smul,R.trace_coroot,hθ,Complex.ofReal_zero,
    zero_mul,mul_zero,mul_smul_comm,ntr_smul] at hh
  have hz' := (mul_eq_zero.mp hh.symm).resolve_left hc
  have hp' := Adjoint.positive hg hi (by rw [(hg.split hij).1]; norm_num) hu
  rw [hz'] at hp'
  simp at hp'

end RootBasis.Desc

namespace SimpleRoots

variable {D : SimpleRoots R K}

/-- A highest weight agreeing with the highest root on the simple
roots agrees on every root. -/
lemma rootEigen {ν : I → ℝ} (hx : R.HasWeight v ν)
    (he : ∀ i, R.values ν (D.α i) = R.values (R.rootWeight D.θ) (D.α i)) :
    R.RootEigen v D.θ := by
  intro i
  rw [hx.linear]
  have hsum (u : I → ℝ) :
      R.values u i = ∑ j, (D.m j i : ℝ) * R.values u (D.α j) := by
    change (∑ a, u a * R.rootWeight i a) = _
    rw [D.coordinates i]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RootBasis.values]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  have hi : R.values ν i = R.values (R.rootWeight D.θ) i := by
    rw [hsum,hsum]
    simp only [he]
  rw [R.values_swap i,← hi]
  simp only [RootBasis.rootWeight,RootBasis.values,mul_comm]

/-- In rank at least two, the adjoint highest weight is excluded.
There is no assumption identifying the module with the adjoint
representation as a matrix space. -/
theorem adjoint_exclusion [Nontrivial K] {f : K → ℕ}
    (H : D.HighestWeight f v) (hV : 0 < V.cT)
    (he : ∀ i, D.pairing f (D.α i) = R.values (R.rootWeight D.θ) (D.α i)) :
    ¬ R.Commuting := by
  obtain ⟨i,hi⟩ := D.simple_positive
  obtain ⟨k,hk⟩ := exists_ne i
  have hne : D.α i ≠ D.θ := by
    intro h
    have hm := D.highest k
    rw [← h,D.other k i hk] at hm
    exact lt_irrefl _ hm
  obtain ⟨j,hj⟩ := D.complement hV hi hne
  obtain ⟨u,hu⟩ := R.distinguish D.distinct hj
  have hv := rootEigen H.eigen (fun i => (H.coefficients _).trans (he i))
  exact RootBasis.Desc.adjoint_exclusion hv hV.ne' H.highest H.nonzero D.grading
    (D.faithful _) (D.faithful _) hj hu

end SimpleRoots

end Kpz.Yangian
