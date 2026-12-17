import Kpz.Yangian.Levi

/-!
# A projection detecting two separate lowerings

Consider a highest vector that becomes a product under a tensor
embedding. Lowering one factor and leaving the other alone is
orthogonal to lowering both factors. Distinct roots give orthogonal
single lowerings, so a projection onto two prescribed lowerings
selects one unordered splitting of the highest root.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker ComplexOrder

namespace Kpz.Yangian

variable {d m n : ℕ} {J : Type*} [Fintype J]

namespace RootBrackets

variable {A : RootBrackets m J} {x : One m}

lemma lower_orth (hx : ∀ i, A.E i * x = 0) (i : J) :
    (A.F i * x)ᴴ * x = 0 := by
  rw [conjTranspose_mul,F,conjTranspose_conjTranspose,mul_assoc,hx,mul_zero]

lemma lower_orth' (hx : ∀ i, A.E i * x = 0) (i : J) :
    xᴴ * (A.F i * x) = 0 := by
  rw [← mul_assoc,F,← conjTranspose_mul,hx,conjTranspose_zero,zero_mul]

lemma lower_orthogonal (hx : ∀ i, A.E i * x = 0) {i j : J} (hij : i ≠ j) :
    (A.F i * x)ᴴ * (A.F j * x) = 0 := by
  have he : A.E i * (A.F j * x) = -(adM (A.F j) (A.E i) * x) := by
    rw [ad_apply, sub_mul, mul_assoc, mul_assoc, hx, mul_zero, zero_sub, neg_neg]
  rw [conjTranspose_mul, mul_assoc, show (A.F i)ᴴ = A.E i from conjTranspose_conjTranspose _,
    he, mul_neg, F, A.mixed j i hij.symm]
  have hz (k : J) : xᴴ * ((A.E k)ᴴ * x) = 0 := lower_orth' hx k
  simp only [Finset.sum_mul, Finset.mul_sum, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, hx, hz, mul_zero, smul_zero, add_zero, Finset.sum_const_zero, neg_zero]

def lowerNorm (A : RootBrackets m J) (x : One m) (i : J) : ℂ :=
  trace ((A.F i * x)ᴴ * (A.F i * x))

lemma lowerNorm_ne {i : J} (hi : A.F i * x ≠ 0) : A.lowerNorm x i ≠ 0 :=
  mt (trace_conjTranspose_mul_self_eq_zero_iff.mp) hi

lemma lower_pair [DecidableEq J] (hx : ∀ i, A.E i * x = 0) (i j : J) :
    trace ((A.F i * x)ᴴ * (A.F j * x)) = if i = j then A.lowerNorm x i else 0 := by
  by_cases hij : i = j
  · subst j
    simp [lowerNorm]
  rw [lower_orthogonal hx hij, trace_zero, ite_eq_right hij]

end RootBrackets

/-- Only the two lowering actions and a linear embedding are needed.
For a usual isometry U on vectors, one can take L(M) = U M Uᴴ and
put the highest projectors in v, x and y. -/
structure SplitProduct (R : RootBrackets d J) (v : One d)
    (A : RootBrackets m J) (B : RootBrackets n J) (x : One m) (y : One n) where
  L : One d →ₗ[ℂ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ
  product : L v = x ⊗ₖ y
  lower : ∀ i M, L (R.F i * M) = (A.F i ⊗ₖ 1 + 1 ⊗ₖ B.F i) * L M
  left : ∀ i, A.E i * x = 0
  right : ∀ i, B.E i * y = 0

namespace SplitProduct

variable {R : RootBrackets d J} {A : RootBrackets m J} {B : RootBrackets n J}
    {v : One d} {x : One m} {y : One n} (P : SplitProduct R v A B x y)

def project (a b : J) : One d →ₗ[ℂ] ℂ where
  toFun M := trace (((A.F a * x) ⊗ₖ (B.F b * y))ᴴ * P.L M)
  map_add' M N := by rw [map_add, mul_add,trace_add]
  map_smul' z M := by rw [map_smul, mul_smul_comm, trace_smul, RingHom.id_apply]

lemma lower_once (i : J) :
    P.L (R.F i * v) = (A.F i * x) ⊗ₖ y + x ⊗ₖ (B.F i * y) := by
  rw [P.lower,P.product,add_mul,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]

lemma project_one (a b i : J) : P.project a b (R.F i * v) = 0 := by
  simp only [project,LinearMap.coe_mk, AddHom.coe_mk, P.lower_once,conjTranspose_kronecker,
    mul_add,← mul_kronecker_mul,RootBrackets.lower_orth P.left,
    RootBrackets.lower_orth P.right,zero_kronecker,kronecker_zero,add_zero,trace_zero]

lemma project_two [DecidableEq J] (a b i j : J) :
    P.project a b (R.F i * (R.F j * v)) =
      (if i = a ∧ j = b then A.lowerNorm x a * B.lowerNorm y b else 0) +
      (if i = b ∧ j = a then A.lowerNorm x a * B.lowerNorm y b else 0) := by
  simp only [project, LinearMap.coe_mk, AddHom.coe_mk, P.lower, P.product,
    conjTranspose_kronecker, mul_add, add_mul, ← mul_kronecker_mul, one_mul,
    RootBrackets.lower_orth P.left, RootBrackets.lower_orth P.right, zero_kronecker,
    kronecker_zero, zero_add, add_zero, trace_add, trace_kronecker,
    RootBrackets.lower_pair P.left, RootBrackets.lower_pair P.right]
  rw [add_comm]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and]
  simp only [show b = j ∧ a = i ↔ i = a ∧ j = b by aesop,
    show b = i ∧ a = j ↔ i = b ∧ j = a by aesop]

theorem project_sum (a b θ : J) (u : J → ℝ) :
    P.project a b (∑ i, ∑ j, ((u i : ℂ) * R.N i j θ) • (R.F i * (R.F j * v))) =
    ((u a : ℂ) - u b) * R.N a b θ * (A.lowerNorm x a * B.lowerNorm y b) := by
  classical
  rw [Finset.sum_comm]
  simp only [map_sum, map_smul, P.project_two, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [R.anti b a, Complex.ofReal_neg]
  ring

end SplitProduct

namespace RootBasis

variable {N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {I : Type*} [Fintype I]
    {R : RootBasis V I J} {v : One d} {θ a b : J}
    {A : RootBrackets m J} {B : RootBrackets n J} {x : One m} {y : One n}

/-- The projected amplitude is the weight difference times the
root bracket and the squared norms of the two single lowerings. -/
theorem Highest.projected (hv : R.Highest v) (hV : V.cT ≠ 0)
    (P : SplitProduct R.toRootBrackets v A B x y) (θ a b : J) (u : J → ℝ) :
    P.project a b (R.K u * (R.F θ * v)) =
      -(((u a : ℂ) - u b) * R.N a b θ * (A.lowerNorm x a * B.lowerNorm y b)) := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hv.diagonal hV θ)
  rw [hv.splitting hc.symm, map_sub, map_smul, P.project_one, smul_zero, P.project_sum, zero_sub]

theorem Highest.not_commuting_of_split (hv : R.Highest v) {w : I → ℝ} (hg : R.Grading θ (R.values w))
    (P : SplitProduct R.toRootBrackets v A B x y) (ha : A.F a * x ≠ 0) (hb : B.F b * y ≠ 0)
    (hab : R.N a b θ ≠ 0) {u : I → ℝ} (hd : R.values u a ≠ R.values u b)
    (hV : V.cT ≠ 0) : ¬ R.Commuting := by
  intro ht
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hv.eigenline hg hV (ht w u))
  have hp := congrArg (P.project a b) hc
  rw [map_smul,P.project_one,smul_zero,hv.projected hV P] at hp
  exact (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hd)) (by exact_mod_cast hab))
    (mul_ne_zero (RootBrackets.lowerNorm_ne ha) (RootBrackets.lowerNorm_ne hb)))) hp.symm

theorem Highest.forbidden_split (hv : R.Highest v) {w : I → ℝ} (hg : R.Grading θ (R.values w))
    (P : SplitProduct R.toRootBrackets v A B x y) (ha : A.F a * x ≠ 0) (hb : B.F b * y ≠ 0)
    (hab : R.N a b θ ≠ 0) {u : I → ℝ} (hd : R.values u a ≠ R.values u b)
    {h : Two d} (hi : Invariant V h) (hh : hᴴ = h) (hV : V.cT ≠ 0)
    {σ : ℝ} {y' : Fin N → ℝ} (hy : y' ≠ 0) (hσ : σ ≠ 0) :
    ¬ Test V h σ (V.act y') :=
  fun ht => hv.not_commuting_of_split hg P ha hb hab hd hV
    (R.commuting_root_operators hi hh hV hy hσ ht)

end RootBasis

end Kpz.Yangian
