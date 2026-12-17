import Kpz.Yangian.HighestSlice

/-!
# Multiplicity one from commuting root operators

The highest-root line detects every covariant endomorphism
on the Lie algebra. Its single Cartan expectation determines the
whole spin copy, without knowledge of the support of the highest
weight or of any other representations.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian
namespace RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {θ : J} {u w : I → ℝ}
    {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

private lemma weighted_zero (b r : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hs : ∑ j, b j * r j * r j = 0) (i : J) (hi : 0 < b i) : r i = 0 := by
  have hn (j : J) (_ : j ∈ univ) : 0 ≤ b j * r j * r j := by
    rw [mul_assoc]
    exact mul_nonneg (hb j) (mul_self_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs i (mem_univ _)
  rw [mul_assoc] at hz
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')

lemma root_pairing_zero (R : RootBasis V I J) (L : One d →ₗ[ℂ] ℂ)
    {b : J → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hs : ∀ u, ∑ j, (b j:ℂ) * (R.values u j:ℂ) * L (R.linearH (R.rootWeight j)) = 0)
    (i : J) (hi : 0 < b i) : L (R.linearH (R.rootWeight i)) = 0 := by
  let r (a : I) := (L (R.H a)).re
  let s (a : I) := (L (R.H a)).im
  have hr (j : J) : (L (R.linearH (R.rootWeight j))).re = R.values r j := by
    simp only [linearH, rootWeight, map_sum, map_smul, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul, values, r, mul_comm (R.w _ _)]
  have hi' (j : J) : (L (R.linearH (R.rootWeight j))).im = R.values s j := by
    simp only [linearH, rootWeight, map_sum, map_smul, smul_eq_mul, Complex.im_sum,
      Complex.im_ofReal_mul, values, s, mul_comm (R.w _ _)]
  have ha := congrArg Complex.re (hs r)
  have hc := congrArg Complex.im (hs s)
  simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hr, Complex.zero_re] at ha
  simp only [Complex.im_sum, ← Complex.ofReal_mul, Complex.im_ofReal_mul, hi', Complex.zero_im] at hc
  exact Complex.ext ((hr i).trans (weighted_zero _ _ hb ha i hi))
    ((hi' i).trans (weighted_zero _ _ hb hc i hi))

variable {T : Module.End ℂ (One d)}

/-- A covariant map is determined on the Lie image by its highest-root
expectation. -/
theorem Peak.detects (hp : R.Peak θ w) (hV : V.cT ≠ 0) (hx : R.HighestColumn ν x)
    (hc : R.Commuting)
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (h0 : expectation x (T (R.linearH (R.rootWeight θ))) = 0)
    (B : One d) (hb : B ∈ lieImage V) : T B = 0 := by
  let L := expectation x ∘ₗ T
  have hv (j : J) (hj : R.values w j ≠ 0) : L (R.linearH (R.rootWeight j)) = 0 := by
    by_cases he : j = θ
    · subst j
      exact h0
    refine R.root_pairing_zero L (b:=fun k => ms (adM (R.F θ) (R.E k)))
      (fun _ => ms_nonneg _) ?_ j (ms_pos (hp.active j he hj))
    intro u
    simp only [L,LinearMap.comp_apply]
    exact root_sum hV hx hp hc ht h0 u
  have hz := tangent_scalar hV hp.nonzero L hv
  refine hx.separates hV ht ?_ B hb
  intro M hm
  change L M = 0
  refine R.functional_zero hV hz ?_ ?_ hm
  · intro j
    obtain ⟨a, ha⟩ := R.nonzero j
    change expectation x (T (R.E j)) = 0
    apply hx.off_diagonal (a := a) (Y := T (R.E j)) (z := (R.w a j : ℂ)) (by exact_mod_cast ha)
    rw [← ht _ (R.cartan a) _ (R.root j), R.eig, map_smul]
  · intro j
    obtain ⟨a, ha⟩ := R.nonzero j
    change expectation x (T (R.F j)) = 0
    apply hx.off_diagonal (a := a) (Y := T (R.F j)) (z := -(R.w a j : ℂ))
      (neg_ne_zero.mpr (by exact_mod_cast ha))
    rw [← ht _ (R.cartan a) _ (R.F_mem j), R.eig_lower, map_smul]

theorem HighestColumn.scalar_of_commuting [Nonempty J] (hx : R.HighestColumn ν x)
    (hV : V.cT ≠ 0) (hr : ∀ j, R.E j ≠ 0) (hpos : ∃ u, ∀ j, 0 < R.values u j)
    (hc : R.Commuting)
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B)) :
    ∃ z : ℂ, ∀ B ∈ lieImage V, T B = z • B := by
  obtain ⟨θ,w,hp⟩ := exists_peak hV hr hpos
  let M := R.linearH (R.rootWeight θ)
  have hn : expectation x M ≠ 0 := by
    intro hz
    exact hr θ (hp.detects hV hx hc (T:=LinearMap.id) (fun _ _ _ _ => rfl) hz _ (R.root θ))
  let z := expectation x (T M) / expectation x M
  let U : Module.End ℂ (One d) := T - z • LinearMap.id
  have he (A : One d) (ha : A ∈ lieImage V) (B : One d) (hb : B ∈ lieImage V) :
      U (adM A B) = adM A (U B) := by
    simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, ht _ ha _ hb]
  have hs : expectation x (U M) = 0 := by
    change expectation x (T M - z • M) = 0
    unfold z
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  exact ⟨z, fun B hb => sub_eq_zero.mp (hp.detects hV hx hc he hs B hb)⟩

end RootBasis
end Kpz.Yangian
