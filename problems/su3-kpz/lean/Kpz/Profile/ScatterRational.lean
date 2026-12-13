import Kpz.Profile.ScatterPolynomial

/-!
# Degree estimates along a real parameter

The real parameter is later a coordinate on a circle of rotations.
Polynomial functions may be complex valued. Conjugation preserves
the degree bound because the parameter is real. Rational functions
are represented by a numerator and a denominator without real zeros.
-/

noncomputable section

open Matrix Polynomial
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

/-- Restriction of a complex polynomial to the real axis. -/
def PolyBound (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval (t : ℂ) = f t

namespace PolyBound

variable {m n : ℕ} {f g : ℝ → ℂ}

lemma const (c : ℂ) : PolyBound n (fun _ => c) :=
  ⟨C c, by simp, fun _ => eval_C⟩

lemma parameter : PolyBound 1 (fun t => (t : ℂ)) :=
  ⟨X, by simp, fun _ => eval_X⟩

lemma mono (h : PolyBound m f) (he : m ≤ n) : PolyBound n f := by
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨p, hp.trans he, hf⟩

lemma add (hf : PolyBound n f) (hg : PolyBound n g) :
    PolyBound n (fun t => f t + g t) := by
  obtain ⟨p, hp, hfp⟩ := hf
  obtain ⟨q, hq, hgq⟩ := hg
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq),
    fun t => by rw [eval_add, hfp, hgq]⟩

lemma sub (hf : PolyBound n f) (hg : PolyBound n g) :
    PolyBound n (fun t => f t - g t) := by
  obtain ⟨p, hp, hfp⟩ := hf
  obtain ⟨q, hq, hgq⟩ := hg
  exact ⟨p - q, (natDegree_sub_le _ _).trans (max_le hp hq),
    fun t => by rw [eval_sub, hfp, hgq]⟩

lemma mul (hf : PolyBound m f) (hg : PolyBound n g) :
    PolyBound (m + n) (fun t => f t * g t) := by
  obtain ⟨p, hp, hfp⟩ := hf
  obtain ⟨q, hq, hgq⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t => by rw [eval_mul, hfp, hgq]⟩

lemma const_mul (hf : PolyBound n f) (c : ℂ) : PolyBound n (fun t => c * f t) := by
  simpa only [zero_add] using (const (n := 0) c).mul hf

lemma mul_const (hf : PolyBound n f) (c : ℂ) : PolyBound n (fun t => f t * c) :=
  hf.mul (const (n := 0) c)

lemma neg (hf : PolyBound n f) : PolyBound n (fun t => -f t) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

lemma conjugate (hf : PolyBound n f) : PolyBound n (fun t => conj (f t)) := by
  obtain ⟨p, hp, he⟩ := hf
  refine ⟨p.map conj, natDegree_map_le.trans hp, ?_⟩
  intro t
  simpa only [Complex.conj_ofReal, he] using eval_map_apply (p := p) conj (t : ℂ)

lemma sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℂ} (h : ∀ i, PolyBound n (F i)) :
    PolyBound n (fun t => ∑ i, F i t) := by
  choose p hp he using h
  exact ⟨∑ i, p i, natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i),
    fun t => by simp only [eval_finsetSum, he]⟩

lemma prod {ι : Type} [Fintype ι] {F : ι → ℝ → ℂ} (h : ∀ i, PolyBound n (F i)) :
    PolyBound (Fintype.card ι * n) (fun t => ∏ i, F i t) := by
  choose p hp he using h
  refine ⟨∏ i, p i, (natDegree_prod_le _ _).trans ?_, fun t => by simp only [eval_prod, he]⟩
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans_eq (by simp)

end PolyBound

/-- A matrix of polynomials of common degree bound along a real parameter. -/
def MatrixBound {e d : Type} (n : ℕ) (A : ℝ → Matrix e d ℂ) : Prop :=
  ∀ i j, PolyBound n (fun t => A t i j)

namespace MatrixBound

variable {e d k : Type} {m n : ℕ} {A B : ℝ → Matrix e d ℂ}

lemma const (M : Matrix e d ℂ) : MatrixBound n (fun _ => M) := fun _ _ => PolyBound.const _

lemma add (ha : MatrixBound n A) (hb : MatrixBound n B) :
    MatrixBound n (fun t => A t + B t) := fun i j => (ha i j).add (hb i j)

lemma sub (ha : MatrixBound n A) (hb : MatrixBound n B) :
    MatrixBound n (fun t => A t - B t) := fun i j => (ha i j).sub (hb i j)

lemma smul_const {f : ℝ → ℂ} (hf : PolyBound n f) (M : Matrix e d ℂ) :
    MatrixBound n (fun t => f t • M) := fun i j => hf.mul_const (M i j)

lemma const_smul (ha : MatrixBound n A) (c : ℂ) :
    MatrixBound n (fun t => c • A t) := fun i j => (ha i j).const_mul c

lemma adjoint (ha : MatrixBound n A) : MatrixBound n (fun t => (A t)ᴴ) :=
  fun i j => (ha j i).conjugate

lemma mul [Fintype d] {M : ℝ → Matrix d k ℂ} (ha : MatrixBound m A) (hm : MatrixBound n M) :
    MatrixBound (m + n) (fun t => A t * M t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact PolyBound.sum (F := fun l t => A t i l * M t l j)
    (fun l => (ha i l).mul (hm l j))

lemma mulVec [Fintype d] {v : ℝ → d → ℂ} (ha : MatrixBound m A)
    (hv : ∀ j, PolyBound n (fun t => v t j)) (i : e) :
    PolyBound (m + n) (fun t => (A t *ᵥ v t) i) :=
  PolyBound.sum (F := fun l t => A t i l * v t l) (fun l => (ha i l).mul (hv l))

lemma updateCol [DecidableEq d] {v : ℝ → e → ℂ} (ha : MatrixBound n A)
    (hv : ∀ i, PolyBound n (fun t => v t i)) (j : d) :
    MatrixBound n (fun t => (A t).updateCol j (v t)) := by
  intro i k
  by_cases hk : k = j
  · simpa only [Matrix.updateCol_apply, hk, ite_true] using hv i
  · simpa only [Matrix.updateCol_apply, hk, ite_false] using ha i k

lemma det [Fintype d] [DecidableEq d] {M : ℝ → Matrix d d ℂ} (hm : MatrixBound n M) :
    PolyBound (Fintype.card d * n) (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  exact PolyBound.sum (F := fun σ t =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M t (σ i) i)
    (fun σ => (PolyBound.prod (F := fun i t => M t (σ i) i) (fun i => hm _ _)).const_mul _)

end MatrixBound

/-- Degree of a quotient with a denominator nonvanishing on the real line. -/
def RatioBound (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ a b : ℝ → ℂ, PolyBound n a ∧ PolyBound n b ∧ (∀ t, b t ≠ 0) ∧ ∀ t, a t = b t * f t

namespace RatioBound

variable {m n : ℕ} {f g : ℝ → ℂ}

lemma const (c : ℂ) : RatioBound n (fun _ => c) :=
  ⟨_, _, PolyBound.const c, PolyBound.const 1, fun _ => one_ne_zero, fun _ => (one_mul _).symm⟩

lemma mono (h : RatioBound m f) (he : m ≤ n) : RatioBound n f := by
  obtain ⟨a, b, ha, hb, h₀, hf⟩ := h
  exact ⟨a, b, ha.mono he, hb.mono he, h₀, hf⟩

lemma sub (hf : RatioBound m f) (hg : RatioBound n g) :
    RatioBound (m + n) (fun t => f t - g t) := by
  obtain ⟨a, b, ha, hb, h₀, h₁⟩ := hf
  obtain ⟨c, d, hc, hd, h₂, h₃⟩ := hg
  exact ⟨_, _, (ha.mul hd).sub (hb.mul hc), hb.mul hd, fun t => mul_ne_zero (h₀ t) (h₂ t),
    fun t => by simp only [h₁, h₃]; ring⟩

lemma const_mul (hf : RatioBound n f) (c : ℂ) : RatioBound n (fun t => c * f t) := by
  obtain ⟨a, b, ha, hb, h₀, h₁⟩ := hf
  exact ⟨_, _, ha.const_mul c, hb, h₀, fun t => by simp only [h₁]; ring⟩

lemma conjugate (hf : RatioBound n f) : RatioBound n (fun t => conj (f t)) := by
  obtain ⟨a, b, ha, hb, h₀, h₁⟩ := hf
  exact ⟨_, _, ha.conjugate, hb.conjugate, fun t => by simpa using h₀ t,
    fun t => by simp only [h₁, map_mul]⟩

lemma realPart (hf : RatioBound n f) : RatioBound (2 * n) (fun t => ((f t).re : ℂ)) := by
  have he : (fun t => ((f t).re : ℂ)) = fun t => (1 / 2 : ℂ) * (f t - (-1) * conj (f t)) := by
    funext t
    rw [Complex.re_eq_add_conj]
    ring
  rw [he, two_mul]
  exact (hf.sub (hf.conjugate.const_mul _)).const_mul _

lemma imagPart (hf : RatioBound n f) : RatioBound (2 * n) (fun t => ((f t).im : ℂ)) := by
  have he : (fun t => ((f t).im : ℂ)) = fun t => ((-Complex.I * f t).re : ℂ) := by
    funext t
    simp
  rw [he]
  exact (hf.const_mul _).realPart

end RatioBound

end Kpz.Profile.Scatter
