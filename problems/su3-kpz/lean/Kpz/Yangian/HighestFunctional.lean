import Kpz.Yangian.HighestSupport
import Kpz.Yangian.LeviBound
import Kpz.Yangian.RootSpectrum

/-!
# Recovering a spin multiplet from a highest vector

An intertwiner on the Lie image is determined by its expectation
on a highest vector, evaluated on the simple coroots for which
the highest weight has a nonzero label. The argument works with
any number of such labels. It only uses the root expansion, the
highest-weight conditions and the fact that lowering words span
the site representation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K}
    {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ} {f : K → ℕ} {v : One d}

namespace RootBasis

/-- Evaluation on an arbitrary column, without normalizing the column. -/
def expectation (x : Matrix (Fin d) Unit ℂ) : One d →ₗ[ℂ] ℂ where
  toFun B := (xᴴ * B * x) () ()
  map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp [Matrix.mul_smul, Matrix.smul_mul]

lemma expectation_zero {B : One d} :
    expectation x B = 0 ↔ xᴴ * B * x = 0 := by
  constructor
  · intro h
    ext i j
    exact h
  · intro h
    change (xᴴ * B * x) () () = 0
    rw [h, Matrix.zero_apply]

lemma expectation_one (hx : x ≠ 0) : expectation x 1 ≠ 0 := by
  rw [Ne, expectation_zero, Matrix.mul_one, Matrix.conjTranspose_mul_self_eq_zero]
  exact hx

lemma HighestColumn.cartan_left (hx : R.HighestColumn ν x) (a : I) :
    xᴴ * R.H a = (ν a : ℂ) • xᴴ := by
  simpa only [conjTranspose_mul, R.herm, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal] using congrArg conjTranspose (hx.cartan a)

lemma HighestColumn.lower_left (hx : R.HighestColumn ν x) (j : J) : xᴴ * R.F j = 0 := by
  simpa only [conjTranspose_mul, conjTranspose_zero, RootBrackets.F] using
    congrArg conjTranspose (hx.raised j)

lemma HighestColumn.expectation_ad (hx : R.HighestColumn ν x) (a : I) (B : One d) :
    expectation x (adM (R.H a) B) = 0 := by
  rw [expectation_zero, ad_apply, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    hx.cartan_left, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc xᴴ B (R.H a) |>.symm,
    Matrix.mul_assoc (xᴴ * B), hx.cartan, Matrix.mul_smul, sub_self]

lemma HighestColumn.expectation_linear (hx : R.HighestColumn ν x) (j : J) :
    expectation x (R.linearH (R.rootWeight j)) =
      (R.values ν j : ℂ) * expectation x 1 := by
  rw [linearH, map_sum, values, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, rootWeight, Complex.ofReal_mul, mul_comm (ν a : ℂ), mul_assoc]
  change (R.w a j : ℂ) * (xᴴ * R.H a * x) () () =
    (R.w a j : ℂ) * ((ν a : ℂ) * (xᴴ * (1 : One d) * x) () ())
  rw [hx.cartan_left, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_one]

end RootBasis

namespace SimpleRoots

lemma simple_value (D : SimpleRoots R K) (f : K → ℕ) (k : K) :
    D.pairing f (D.α k) = f k * D.scale k := by
  unfold pairing
  rw [Finset.sum_eq_single k]
  · rw [D.self, Nat.cast_one, mul_one]
  · intro i _ hi
    rw [D.other _ _ hi, Nat.cast_zero, mul_zero]
  · simp

/-- Choosing a nonzero column preserves all the highest-weight conditions. -/
theorem HighestWeight.column (H : D.HighestWeight f v) :
    ∃ x, R.HighestColumn H.ν x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp H.nonzero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  let e := Matrix.single j () (1 : ℂ)
  refine ⟨v * e, ?_, fun b => ?_, fun a => ?_⟩
  · intro hz
    have he := congrArg (fun X => X i ()) hz
    apply hj
    simpa [e, Matrix.mul_apply, Matrix.single_apply] using he
  · rw [← Matrix.mul_assoc, H.annihilated, Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, H.eigen a, Matrix.smul_mul]

/-- The simple roots suffice to determine the Cartan contribution to
a functional even if the Cartan frame has redundant directions. -/
theorem cartan_annihilator (D : SimpleRoots R K) (L : One d →ₗ[ℂ] ℂ)
    (hs : ∀ k, L (R.linearH (R.rootWeight (D.α k))) = 0) (j : J) :
    ∑ a, (R.w a j : ℂ) * L (R.H a) = 0 := by
  have he (a : I) : R.w a j = ∑ k, (D.m k j : ℝ) * R.w a (D.α k) := by
    simpa only [RootBasis.rootWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (D.coordinates j) a
  simp only [he, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum]
  have hz := hs k
  simp only [RootBasis.linearH, RootBasis.rootWeight, map_sum, map_smul, smul_eq_mul] at hz
  rw [hz, mul_zero]

end SimpleRoots

namespace SimpleRoots

theorem generators_zero (D : SimpleRoots R K) (hV : V.cT ≠ 0)
    (L : One d →ₗ[ℂ] ℂ)
    (hs : ∀ k, L (R.linearH (R.rootWeight (D.α k))) = 0)
    (he : ∀ j, L (R.E j) = 0) (hf : ∀ j, L (R.F j) = 0)
    {B : One d} (hb : B ∈ lieImage V) : L B = 0 := by
  let Z := ∑ a, L (R.H a) • R.H a
  have ha (a : I) : adM Z (R.H a) = 0 := by
    simp only [Z, ad_sum_left, ad_smul_left, R.abelian, smul_zero, Finset.sum_const_zero]
  have hr (j : J) : adM Z (R.E j) = 0 := by
    simp only [Z, ad_sum_left, ad_smul_left, R.eig, smul_smul, ← Finset.sum_smul,
      mul_comm (L (R.H _)), D.cartan_annihilator L hs j, zero_smul]
  have hl (j : J) : adM Z (R.F j) = 0 := by
    simp only [Z, ad_sum_left, ad_smul_left, R.eig_lower, smul_smul, ← Finset.sum_smul,
      neg_mul, Finset.sum_neg_distrib, mul_comm (L (R.H _)), D.cartan_annihilator L hs j,
      neg_zero, zero_smul]
  have hn : (V.cT : ℂ) ≠ 0 := by exact_mod_cast hV
  obtain ⟨z, hz⟩ := V.irred Z fun b => by
    rw [← sub_eq_zero, ← ad_apply]
    apply (smul_eq_zero.mp (show (V.cT : ℂ) • adM Z (V.T b) = 0 from ?_)).resolve_left hn
    rw [← map_smul, R.spin_expansion]
    simp only [map_add, map_sum, map_smul, ha, hr, hl, smul_zero,
      Finset.sum_const_zero, add_zero]
  obtain ⟨u, rfl⟩ := hb
  rw [V.lc_apply, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hsp : L (V.T b) = 0 := by
    have hh := congrArg L (R.spin_expansion b)
    simp only [map_smul, map_add, map_sum, smul_eq_mul, he, hf, mul_zero, add_zero,
      Finset.sum_const_zero] at hh
    have ht : ntr (Z * V.T b) = 0 := by
      rw [hz, smul_mul_assoc, one_mul, ntr_smul, V.ntr_T, mul_zero]
    simp only [Z, Finset.sum_mul, smul_mul_assoc, ntr_sum, ntr_smul,
      mul_comm (L (R.H _))] at ht
    exact (mul_eq_zero.mp (hh.trans ht)).resolve_left hn
  rw [map_smul, hsp, smul_zero]

end SimpleRoots

namespace RootBasis

variable {T : Module.End ℂ (One d)}

/-- Moving a lowering operator to the highest bra kills it and leaves
only the commutator. Induction then recovers the whole row. -/
lemma Lowered.row (hx : R.HighestColumn ν x)
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (h0 : ∀ B ∈ lieImage V, expectation x (T B) = 0)
    {M : One d} (hm : R.Lowered x M) :
    ∀ B ∈ lieImage V, xᴴ * T B * M = 0 := by
  induction hm with
  | start c =>
    intro B hb
    rw [← Matrix.mul_assoc, expectation_zero.mp (h0 B hb), Matrix.zero_mul]
  | zero => intros; rw [Matrix.mul_zero]
  | add _ _ ha hb =>
    intro B h
    rw [Matrix.mul_add, ha _ h, hb _ h, add_zero]
  | smul z _ ha => intro B h; rw [Matrix.mul_smul, ha _ h, smul_zero]
  | @lower j A _ ih =>
    intro B hb
    have he := ih _ (lieImage_ad (R.F_mem j) hb)
    rw [ht _ (R.F_mem j) _ hb, ad_apply, Matrix.mul_sub, ← Matrix.mul_assoc,
      hx.lower_left, Matrix.zero_mul, zero_sub, Matrix.neg_mul, neg_eq_zero,
      ← Matrix.mul_assoc, Matrix.mul_assoc (xᴴ * T B)] at he
    exact he

lemma Lowered.matrix
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (hr : ∀ B ∈ lieImage V, xᴴ * T B = 0) {M : One d} (hm : R.Lowered x M) :
    ∀ B ∈ lieImage V, Mᴴ * T B = 0 := by
  induction hm with
  | start c =>
    intro B hb
    rw [conjTranspose_mul, Matrix.mul_assoc, hr _ hb, Matrix.mul_zero]
  | zero => intros; rw [conjTranspose_zero, zero_mul]
  | add _ _ ha hb =>
    intro B h
    rw [conjTranspose_add, add_mul, ha _ h, hb _ h, add_zero]
  | smul z _ ha =>
    intro B h
    rw [conjTranspose_smul, smul_mul_assoc, ha _ h, smul_zero]
  | @lower j A _ ih =>
    intro B hb
    have he := ih _ (lieImage_ad (R.root j) hb)
    rw [ht _ (R.root j) _ hb, ad_apply, mul_sub, ← mul_assoc Aᴴ (T B),
      ih _ hb, zero_mul, sub_zero] at he
    rw [conjTranspose_mul, RootBrackets.F, conjTranspose_conjTranspose, mul_assoc, he]

theorem HighestColumn.separates (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0)
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (h0 : ∀ B ∈ lieImage V, expectation x (T B) = 0)
    (B : One d) (hb : B ∈ lieImage V) : T B = 0 := by
  have h1 := Lowered.all hx hV 1
  have hr (M : One d) (hm : M ∈ lieImage V) : xᴴ * T M = 0 := by
    simpa only [Matrix.mul_one] using h1.row hx ht h0 M hm
  simpa only [conjTranspose_one, one_mul] using h1.matrix ht hr B hb

end RootBasis

namespace RootBasis

/-- A nonzero root has zero expectation. -/
lemma HighestColumn.off_diagonal (hx : R.HighestColumn ν x)
    {a : I} {Y : One d} {z : ℂ} (hz : z ≠ 0)
    (he : adM (R.H a) Y = z • Y) : expectation x Y = 0 := by
  have hm := hx.expectation_ad a Y
  rw [he, map_smul, smul_eq_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left hz

/-- An absent label forces the corresponding coroot expectation to
vanish for every intertwiner. -/
lemma HighestColumn.no_label (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0)
    {T : Module.End ℂ (One d)}
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (i : J) (he : R.E i ≠ 0) (hν : R.values ν i = 0) :
    expectation x (T (R.linearH (R.rootWeight i))) = 0 := by
  have hz : ntr (R.F i * R.E i) ≠ 0 := by
    intro h
    have hp := re_ntr_conjTranspose_mul_self_pos _ he
    rw [RootBrackets.F] at h
    rw [h] at hp
    simp at hp
  have hl : xᴴ * R.E i = 0 := by
    simpa only [RootBrackets.F, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_zero] using congrArg conjTranspose (hx.orthogonal hV hν)
  have hh : expectation x (T (adM (R.E i) (R.F i))) = 0 := by
    rw [ht _ (R.root i) _ (R.F_mem i), expectation_zero, ad_apply, Matrix.mul_sub,
      ← Matrix.mul_assoc, hl, Matrix.zero_mul, zero_sub, Matrix.neg_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hx.raised, Matrix.mul_zero, Matrix.mul_zero, neg_zero]
  have h := congrArg (fun B => expectation x (T B)) (R.coroot_formula i)
  simp only [map_smul, smul_eq_mul, hh, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hz

end RootBasis

namespace SimpleRoots

open RootBasis

/-- A spin multiplet is determined by its highest-vector expectations
on the nodes in the support of the highest weight. -/
theorem supported (D : SimpleRoots R K) (hV : V.cT ≠ 0)
    (hx : R.HighestColumn ν x) (hp : ∀ i, R.values ν i = D.pairing f i)
    {T : Module.End ℂ (One d)}
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B))
    (hs : ∀ k, 0 < f k → expectation x (T (R.linearH (R.rootWeight (D.α k)))) = 0)
    (B : One d) (hb : B ∈ lieImage V) : T B = 0 := by
  apply hx.separates hV ht _ B hb
  intro M hm
  apply D.generators_zero hV (expectation x ∘ₗ T) _ _ _ hm
  · intro k
    by_cases hk : f k = 0
    · apply hx.no_label hV ht _ (D.faithful _)
      rw [hp, D.simple_value, hk, Nat.cast_zero, zero_mul]
    · exact hs k (Nat.pos_of_ne_zero hk)
  · intro j
    obtain ⟨a, ha⟩ := R.nonzero j
    apply hx.off_diagonal (a := a) (Y := T (R.E j)) (z := (R.w a j : ℂ)) (by exact_mod_cast ha)
    rw [← ht _ (R.cartan a) _ (R.root j), R.eig, map_smul]
  · intro j
    obtain ⟨a, ha⟩ := R.nonzero j
    apply hx.off_diagonal (a := a) (Y := T (R.F j)) (z := -(R.w a j : ℂ))
      (neg_ne_zero.mpr (by exact_mod_cast ha))
    rw [← ht _ (R.cartan a) _ (R.F_mem j), R.eig_lower, map_smul]

theorem HighestWeight.nontrivial (H : D.HighestWeight f v) (hV : V.cT ≠ 0) :
    f ≠ 0 := by
  intro hf
  obtain ⟨x, hx⟩ := H.column
  apply D.faithful D.θ
  exact D.supported hV hx H.coefficients (T := LinearMap.id) (fun _ _ _ _ => rfl)
    (fun i hi => by simp [hf] at hi) _ (R.root D.θ)

/-- For a single supported node, evaluation there determines the
coefficient of the unique spin copy. -/
theorem HighestWeight.scalar (H : D.HighestWeight f v) (hV : V.cT ≠ 0)
    (k : K) (hk : 0 < f k) (hu : ∀ j, 0 < f j → j = k)
    {T : Module.End ℂ (One d)}
    (ht : ∀ A ∈ lieImage V, ∀ B ∈ lieImage V, T (adM A B) = adM A (T B)) :
    ∃ z : ℂ, ∀ B ∈ lieImage V, T B = z • B := by
  obtain ⟨x, hx⟩ := H.column
  let M := R.linearH (R.rootWeight (D.α k))
  have hn : expectation x M ≠ 0 := by
    have hp := D.scale_pos k
    have hpos : 0 < (f k : ℝ) * D.scale k := by positivity
    unfold M
    rw [hx.expectation_linear, H.coefficients, D.simple_value]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (expectation_one hx.nonzero)
  let z := expectation x (T M) / expectation x M
  let U : Module.End ℂ (One d) := T - z • LinearMap.id
  have he (A : One d) (ha : A ∈ lieImage V) (B : One d) (hb : B ∈ lieImage V) :
      U (adM A B) = adM A (U B) := by
    simp only [U, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, ht _ ha _ hb]
  have hs (j : K) (hj : 0 < f j) :
      expectation x (U (R.linearH (R.rootWeight (D.α j)))) = 0 := by
    rw [hu j hj]
    change expectation x (T M - z • M) = 0
    unfold z
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  refine ⟨z, fun B hb => ?_⟩
  exact sub_eq_zero.mp (D.supported hV hx H.coefficients he hs B hb)

end SimpleRoots

end Kpz.Yangian
