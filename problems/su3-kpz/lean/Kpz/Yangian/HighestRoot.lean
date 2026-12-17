import Kpz.Yangian.RootOrbit
import Kpz.Yangian.SimpleRoots

/-!
# The grading at a maximal root

A positive chamber allows us to pick a highest root directly.
Two applications of the adjoint lowering operator kill every
other positive root vector. Jacobi then forces grades zero and one
after normalizing the top grade to two.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian
namespace RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {θ : J} {u w : I → ℝ}
    {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

lemma short_string {E F H B : One d} {c z : ℂ}
    (hc : c ≠ 0) (hz : z ≠ 0) (hb : B ≠ 0)
    (h : adM E F = c • H) (hF : adM H F = (-2:ℂ) • F)
    (hB : adM H B = z • B) (hEB : adM E B = 0)
    (hFF : adM F (adM F B) = 0) :
    z = 1 ∧ adM F B ≠ 0 := by
  have ha := ad_bracket E F B
  rw [h, ad_smul_left, hB, hEB, map_zero, sub_zero, smul_smul] at ha
  have hn : adM F B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact (smul_ne_zero (mul_ne_zero hc hz) hb) ha
  have hq := ad_bracket E F (adM F B)
  rw [h, ad_smul_left, ad_derivation H F, hF, ad_smul_left, hB, map_smul,
    hFF, map_zero, zero_sub, ← ha, map_smul, ← add_smul, smul_smul,
    ← neg_smul] at hq
  have hf := smul_left_injective ℂ hn hq
  exact ⟨by apply (mul_left_cancel₀ hc); linear_combination hf/2, hn⟩

lemma values_add (R : RootBasis V I J) (u : I → ℝ) : R.Weight (R.values u) := by
  intro a b c hab
  simp only [values, fun i => R.additive i a b c hab, mul_add, Finset.sum_add_distrib]

lemma root_length (R : RootBasis V I J) (i : J) : 0 < R.values (R.rootWeight i) i := by
  obtain ⟨a,ha⟩ := R.nonzero i
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨a,mem_univ _, mul_self_pos.mpr ha⟩

lemma highest_bracket (h : ∀ j k, R.N θ j k = 0) (j : J) :
    adM (R.E θ) (R.E j) = 0 := by
  simp only [R.raise, h, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]

lemma lowest_bracket (h : ∀ j k, R.N θ j k = 0) (j : J) :
    adM (R.F θ) (R.F j) = 0 := by
  have he := congrArg Matrix.conjTranspose (highest_bracket h j)
  rw [ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_zero, sub_eq_zero] at he
  exact sub_eq_zero.mpr he.symm

lemma short_lower (h : ∀ j k, R.N θ j k = 0) {j : J} (hne : j ≠ θ) :
    adM (R.F θ) (adM (R.F θ) (R.E j)) = 0 := by
  rw [show adM (R.F θ) (R.E j) = _ from R.mixed θ j hne.symm]
  simp only [h, Complex.ofReal_zero, zero_smul, zero_add, map_sum, map_smul,
    show ∀ k, adM (R.F θ) (R.E k)ᴴ = 0 from lowest_bracket h, smul_zero, Finset.sum_const_zero]

/-- A Cartan direction, a maximal root and the active root spaces. -/
structure Peak (R : RootBasis V I J) (θ : J) (w : I → ℝ) : Prop where
  grade : R.Grading θ (R.values w)
  active : ∀ j, j ≠ θ → R.values w j ≠ 0 → adM (R.F θ) (R.E j) ≠ 0
  nonzero : R.linearH w ≠ 0

lemma linearH_scale (R : RootBasis V I J) (r : ℝ) (u : I → ℝ) :
    R.linearH (r • u) = (r:ℂ) • R.linearH u := by
  simp only [linearH, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Finset.smul_sum, smul_smul]

lemma scaled_coroot (hV : V.cT ≠ 0) (ht : R.E θ ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      adM (R.E θ) (R.F θ) = c • R.linearH (r • R.rootWeight θ) := by
  have hn : ntr (R.F θ * R.E θ) ≠ 0 := by
    intro hz
    have hp := re_ntr_conjTranspose_mul_self_pos _ ht
    rw [RootBrackets.F] at hz
    rw [hz] at hp
    simp at hp
  have hv : (V.cT:ℂ) ≠ 0 := by exact_mod_cast hV
  have hs : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  refine ⟨ntr (R.F θ * R.E θ) / (V.cT * (r:ℂ)), div_ne_zero hn (mul_ne_zero hv hs), ?_⟩
  apply smul_right_injective _ hv
  dsimp only
  rw [R.coroot_formula, R.linearH_scale, smul_smul, smul_smul]
  congr 1
  field_simp

theorem exists_peak [Nonempty J] (hV : V.cT ≠ 0) (ht : ∀ j, R.E j ≠ 0)
    (hp : ∃ u, ∀ j, 0 < R.values u j) : ∃ θ w, R.Peak θ w := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image univ (R.values u) univ_nonempty
  have h (j k : J) : R.N a j k = 0 := by
    by_contra hn
    linarith [ha k (mem_univ k),hu j,R.values_add u a j k hn]
  let r := 2 / R.values (R.rootWeight a) a
  have hr : 0 < r := div_pos two_pos (R.root_length a)
  let w := r • R.rootWeight a
  have hw : R.values w a = 2 := by
    rw [show w = r • R.rootWeight a from rfl, R.values_smul]
    exact div_mul_cancel₀ _ (R.root_length a).ne'
  obtain ⟨c,hc,he⟩ := scaled_coroot hV (ht a) hr.ne'
  have hF : adM (R.linearH w) (R.F a) = (-2:ℂ) • R.F a := by
    rw [R.linearH_lower, hw]; norm_num
  have hact (j : J) (hne : j ≠ a) (hn : R.values w j ≠ 0) :
      (R.values w j : ℂ) = 1 ∧ adM (R.F a) (R.E j) ≠ 0 :=
    short_string hc (by exact_mod_cast hn) (ht j) he hF (R.linearH_eig w j)
      (highest_bracket h j) (short_lower h hne)
  refine ⟨a,w,⟨R.values_add w,hw,?_⟩,fun j hj hn => (hact j hj hn).2,?_⟩
  · intro j hj
    by_cases hn : R.values w j = 0
    · exact Or.inl hn
    exact Or.inr (by exact_mod_cast (hact j hj hn).1)
  · intro hz
    have hx := R.linearH_eig w a
    rw [hz,ad_apply,zero_mul,mul_zero,sub_zero,hw] at hx
    exact (smul_ne_zero (by norm_num : ((2:ℝ):ℂ) ≠ 0) (ht a)) hx.symm

end RootBasis
end Kpz.Yangian
