import Kpz.Yangian.HighestRoot
import Kpz.Yangian.HighestFunctional

/-!
# The highest-root line tests a spin multiplet

Pairing the weighted root operators on a single lowered highest
vector with an arbitrary covariant multiplet expresses each summand
in terms of its Cartan expectations. The coefficient is the squared
norm of a root bracket. No tensor product of fundamental modules is
needed for this calculation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian
namespace RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {θ : J} {u w : I → ℝ}
    {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

lemma HighestColumn.outer (hx : R.HighestColumn ν x) : R.Highest (x*xᴴ) where
  annihilated i := by rw [← Matrix.mul_assoc, hx.raised, Matrix.zero_mul]
  eigen a := by
    rw [← Matrix.mul_assoc, hx.cartan, Matrix.smul_mul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

lemma expectation_trace (x : Matrix (Fin d) Unit ℂ) (A : One d) :
    expectation x A = trace (A * (x*xᴴ)) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace, expectation]

lemma expectation_line (A : One d) {Z W : One d} {c : ℂ}
    (he : c • (Z * (x*xᴴ)) = W * (x*xᴴ)) :
    expectation x (A*W) = c * expectation x (A*Z) := by
  rw [expectation_trace, expectation_trace, Matrix.mul_assoc, ← he, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.mul_assoc, smul_eq_mul]

variable {T : Module.End ℂ (One d)}

lemma peel_left (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    {B Z : One d} (hb : B ∈ lieImage V) (hz : Z ∈ lieImage V)
    (hx : xᴴ * Z = 0) (W : One d) :
    expectation x (T B * (Z * W)) = expectation x (T (adM B Z) * W) := by
  rw [ad_skew B, map_neg, ht Z hz B hb, ad_apply, neg_sub, Matrix.sub_mul, map_sub]
  have h0 : expectation x (Z*T B*W) = 0 := by
    rw [expectation_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hx, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul]
  rw [h0, sub_zero, Matrix.mul_assoc]

lemma peel_right (B Z : One d) {A : One d} (hx : A * x = 0) :
    expectation x (B * (A * Z)) = expectation x (B * adM A Z) := by
  rw [ad_apply, Matrix.mul_sub, map_sub]
  have h0 : expectation x (B * (Z * A)) = 0 := by
    rw [expectation_zero, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hx,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
  rw [h0, sub_zero]

lemma root_test (hV : V.cT ≠ 0) (hx : R.HighestColumn ν x)
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (h0 : expectation x (T (R.linearH (R.rootWeight θ))) = 0) :
    expectation x (T (R.E θ) * R.F θ) = 0 := by
  have he := peel_left ht (R.root θ) (R.F_mem θ) (hx.lower_left θ) 1
  rw [Matrix.mul_one, Matrix.mul_one] at he
  rw [he]
  have hm := congrArg (fun M => expectation x (T M)) (R.coroot_formula θ)
  unfold rootWeight at h0
  simp only [map_smul, smul_eq_mul, h0, mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast hV)

lemma bracket_cartan {A B : One d} (ha : A ∈ lieImage V) (hb : B ∈ lieImage V)
    (ha' : ∀ i, adM (R.H i) A = ((u i:ℂ) - w i) • A)
    (hb' : ∀ i, adM (R.H i) B = ((w i:ℂ) - u i) • B) :
    (V.cT:ℂ) • adM A B = ntr (A*B) • (R.linearH u - R.linearH w) := by
  have he (i : I) : adM (R.H i) (adM A B) = 0 := by
    rw [ad_derivation, ha', ad_smul_left, hb', map_smul, ← add_smul,
      sub_add_sub_cancel, sub_self, zero_smul]
  rw [R.cartan_projection (lieImage_ad ha hb) he, linearH, linearH, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ntr_ad_swap, ha', smul_mul_assoc, ntr_smul, ← sub_smul, smul_smul, mul_comm]

lemma root_pair (R : RootBasis V I J) (θ j : J) :
    (V.cT : ℂ) • adM (adM (R.E θ) (R.F j)) (adM (R.E j) (R.F θ)) =
      (ms (adM (R.F θ) (R.E j)) : ℂ) •
        (R.linearH (R.rootWeight θ) - R.linearH (R.rootWeight j)) := by
  have ha : adM (R.E θ) (R.F j) = (adM (R.E j) (R.F θ))ᴴ := by
    simp only [ad_apply, RootBrackets.F, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have ht : ntr (adM (R.E θ) (R.F j) * adM (R.E j) (R.F θ)) =
      (ms (adM (R.F θ) (R.E j)) : ℂ) := by
    rw [ha, ad_skew (R.E j), conjTranspose_neg, neg_mul, mul_neg, neg_neg]
    exact Complex.ext rfl (norm_im _)
  rw [← ht]
  apply bracket_cartan (lieImage_ad (R.root θ) (R.F_mem j)) (lieImage_ad (R.root j) (R.F_mem θ))
  all_goals
    intro a
    rw [ad_derivation, R.eig, R.eig_lower, ad_smul_left, map_smul, ← add_smul, ← sub_eq_add_neg]
    rfl

lemma root_lower_left (hx : R.HighestColumn ν x) (hp : R.Peak θ w)
    {j : J} (hne : j ≠ θ) : xᴴ * adM (R.E j) (R.F θ) = 0 := by
  have hz (i : J) : xᴴ * (R.E i)ᴴ = 0 := hx.lower_left i
  rw [ad_skew, show adM (R.F θ) (R.E j) = _ from R.mixed θ j hne.symm]
  simp only [hp.grade.high, Complex.ofReal_zero, zero_smul, zero_add, Matrix.mul_neg,
    Matrix.mul_sum, Matrix.mul_smul, hz, smul_zero, Finset.sum_const_zero, neg_zero]

/-- A diagonal spin test of a single positive root on the lowered
line. The formula also holds on the top root, where both sides vanish. -/
lemma root_block (hV : V.cT ≠ 0) (hx : R.HighestColumn ν x) (hp : R.Peak θ w)
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (h0 : expectation x (T (R.linearH (R.rootWeight θ))) = 0) (j : J) :
    (V.cT:ℂ) * expectation x (T (R.E θ) * (R.block j * R.F θ)) =
      -(ms (adM (R.F θ) (R.E j)) : ℂ) * expectation x (T (R.linearH (R.rootWeight j))) := by
  by_cases hj : j = θ
  · subst j
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hx.outer.diagonal hV θ)
    have he : c • (R.F θ * (x*xᴴ)) = R.block θ * R.F θ * (x*xᴴ) := by
      rw [RootBrackets.block, Matrix.mul_assoc, Matrix.mul_assoc,
        ← hc, Matrix.mul_smul]
    rw [expectation_line _ he, root_test hV hx ht h0, h0, mul_zero, mul_zero, mul_zero]
  rw [RootBrackets.block, Matrix.mul_assoc (R.F j), peel_left ht (R.root θ) (R.F_mem j)
    (hx.lower_left j), peel_right _ _ (hx.raised j), ← Matrix.mul_one (adM (R.E j) (R.F θ)),
    peel_left ht (lieImage_ad (R.root θ) (R.F_mem j))
      (lieImage_ad (R.root j) (R.F_mem θ)) (root_lower_left hx hp hj), Matrix.mul_one]
  have he := congrArg (fun M => expectation x (T M)) (R.root_pair θ j)
  simpa only [map_smul, smul_eq_mul, map_sub, h0, zero_sub, mul_neg, neg_mul] using he

theorem root_sum (hV : V.cT ≠ 0) (hx : R.HighestColumn ν x) (hp : R.Peak θ w)
    (hc : R.Commuting)
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (h0 : expectation x (T (R.linearH (R.rootWeight θ))) = 0) (u : I → ℝ) :
    ∑ j, (ms (adM (R.F θ) (R.E j)) : ℂ) * (R.values u j : ℂ) *
      expectation x (T (R.linearH (R.rootWeight j))) = 0 := by
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp (hx.outer.eigenline hp.grade hV (hc w u))
  rw [← Matrix.mul_assoc (R.K (R.values u))] at he
  have hm := expectation_line (T (R.E θ)) he
  rw [root_test hV hx ht h0, mul_zero] at hm
  have hz := congrArg (fun z => -(V.cT:ℂ) * z) hm
  simp only [RootBrackets.K, RootBrackets.weighted, Finset.sum_mul, Matrix.smul_mul,
    Finset.mul_sum, Matrix.mul_smul, map_sum, map_smul, smul_eq_mul, mul_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro j _
  rw [neg_mul, mul_left_comm (V.cT:ℂ), root_block hV hx hp ht h0]
  ring

end RootBasis
end Kpz.Yangian
