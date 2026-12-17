import Kpz.Yangian.Weights

/-!
# The oriented contribution of a pair to the level-one generator

Write the correction to the rapidity-weighted spin as a bilinear
function of an ordered pair of commuting site actions. Reversing their
order changes its sign, and an invariant gate commutes with the sum
of the two contributions involving a spectator site.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Contribution of the ordered pair `(L,R)` to the level-one spin. -/
def twist (G : LieAlg N) (L R : Fin N → Mat ι) (a : Fin N) : Mat ι :=
  ∑ b, ∑ c, ((-1/2 : ℂ) * G.f a b c) • (L c * R b)

lemma twist_map (φ : Mat ι →ₐ[ℂ] Mat κ) (L R : Fin N → Mat ι) (a : Fin N) :
    φ (twist G L R a) = twist G (fun b => φ (L b)) (fun b => φ (R b)) a := by
  simp only [twist, map_sum, map_smul, map_mul]

omit [DecidableEq ι] in
lemma twist_flip {L R : Fin N → Mat ι} (h : ∀ b c, L c * R b = R b * L c) (a : Fin N) :
    twist G L R a = -twist G R L a := by
  unfold twist
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [G.f_anti23 a b c, Complex.ofReal_neg, mul_neg, neg_smul, neg_neg, h]

lemma commute_twist_sum {M : Mat ι} {L R T : Fin N → Mat ι}
    (hp : ∀ b, Commute M (L b + R b)) (ht : ∀ b, Commute M (T b)) (a : Fin N) :
    Commute M (twist G L T a + twist G R T a) := by
  let f (j k : Fin N) := ((-1/2 : ℂ) * G.f a j k)
  have he : twist G L T a + twist G R T a =
      ∑ b, ∑ c, f b c • ((L c + R c) * T b) := by
    simp only [f, twist, add_mul, smul_add, Finset.sum_add_distrib]
  rw [he]
  show _ * _ = _ * _
  simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    congrArg (f b c • ·) ((hp c).mul_right (ht b)).eq

/-- Two local Lie generators on different legs of a pair. -/
def siteL (A : Rep G ι) (a : Fin N) : PairM ι κ := A.T a ⊗ₖ 1

def siteR (B : Rep G κ) (a : Fin N) : PairM ι κ := 1 ⊗ₖ B.T a

def pairX (A : Rep G ι) (B : Rep G κ) : PairM ι κ := ∑ b, A.T b ⊗ₖ B.T b

def pairY (A : Rep G ι) (B : Rep G κ) (a : Fin N) : PairM ι κ := siteL A a - siteR B a

variable (A : Rep G ι) (B : Rep G κ)

lemma pair_ad_left (a : Fin N) :
    adM (pairX A B) (siteL A a) =
    ∑ b, ∑ c, (-Complex.I * G.f a b c) • (A.T c ⊗ₖ B.T b) := by
  simp only [ad_apply, pairX, siteL, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← mul_kronecker_mul, one_mul, mul_one]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sub_kron, A.comm, smul_kronecker, sum_kron, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_kronecker, smul_smul, G.f_anti a b c, Complex.ofReal_neg, mul_neg, neg_mul]

lemma pair_ad_right (a : Fin N) :
    adM (pairX A B) (siteR B a) =
    ∑ b, ∑ c, (Complex.I * G.f a b c) • (A.T c ⊗ₖ B.T b) := by
  simp only [ad_apply, pairX, siteR, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← mul_kronecker_mul, one_mul, mul_one]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← kron_sub, B.comm, kronecker_smul, kron_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [kronecker_smul, smul_smul, G.f_cyc b a c]

/-- Explicit conversion between the commutator and the structure constants. -/
theorem twist_pair (a : Fin N) :
    (-Complex.I/4 : ℂ) • adM (pairX A B) (pairY A B a) =
      twist G (siteL A) (siteR B) a := by
  rw [pairY, map_sub, pair_ad_left, pair_ad_right, twist]
  simp only [siteL, siteR, ← mul_kronecker_mul, one_mul, mul_one,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← sub_smul, smul_smul]
  congr 1
  linear_combination (G.f a b c : ℂ) / 2 * Complex.I_mul_I

/-- Algebraic identities for a pair gate at a real rapidity difference. -/
structure GateAt (u : ℝ) (M : PairM ι κ) : Prop where
  total : ∀ a, Commute M (siteL A a + siteR B a)
  intertwine : ∀ a,
    M * ((u : ℂ) • pairY A B a - (Complex.I / 2) • adM (pairX A B) (pairY A B a)) =
      ((u : ℂ) • pairY A B a + (Complex.I / 2) • adM (pairX A B) (pairY A B a)) * M

variable {A B}

/-- A gate changes the relative order of two spins in the level-one generator. -/
theorem GateAt.exchange {u v : ℝ} {M : PairM ι κ} (h : GateAt A B (u-v) M) (a : Fin N) :
    M * ((u : ℂ) • siteL A a + (v : ℂ) • siteR B a + twist G (siteL A) (siteR B) a) =
      ((u : ℂ) • siteL A a + (v : ℂ) • siteR B a - twist G (siteL A) (siteR B) a) * M := by
  have hc := (h.total a).eq
  have hi := h.intertwine a
  rw [← twist_pair]
  simp only [Complex.ofReal_sub, pairY, mul_add, mul_sub, add_mul, sub_mul,
    mul_smul_comm, smul_mul_assoc] at hc hi ⊢
  linear_combination (norm := module) ((u + v : ℂ) / 2) • hc + (1/2 : ℂ) • hi

end Kpz.Yangian
