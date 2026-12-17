import Kpz.Yangian.SupportedPeak

/-!
# Raising a symmetric product at a simple root

The first raising operator has simple root s. Commuting it through a
product of two lowerings gives a Cartan term and a sum of grade-zero
lowerings. A second raising operator picks out a single coefficient.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}
namespace SymmetricSquare

variable {T : J → J → ℂ} {z : J}

variable [DecidableEq J] {s : J}

def delta (a b : J) : ℂ := if a = b then 1 else 0

lemma compare_lower (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (ha : D.degree f a = 1) (hb : D.degree f b = 1) :
    R.E a * (R.F b * v) = delta a b • ((D.pairing f a:ℂ) • v) := by
  by_cases he : a = b
  · subst b
    simp [delta,H.raise_same fr]
  rw [H.raise_other fr he (hb.trans_le ha.ge),delta,ite_eq_right he,zero_smul]

lemma mixed_simple (D : SimpleRoots R K) (fr : RootFrame R ρ) (i : K) (a : J) :
    adM (R.E (D.α i)) (R.F a) =
      delta (D.α i) a • R.linearH (R.rootWeight (D.α i)) +
      ∑ z, (R.N z (D.α i) a : ℂ) • R.F z := by
  have : Nonempty J := ⟨a⟩
  have hz (a k : J) : R.N a k (D.α i) = 0 := by
    by_contra hn
    have := D.height_add hn
    have := D.height_pos a
    have := D.height_pos k
    have := D.height_one i
    omega
  by_cases he : D.α i = a
  · subst a
    simp [fr.coroot,delta,hz]
  rw [delta,ite_eq_right he,zero_smul,zero_add,ad_skew,RootBrackets.F,R.mixed a (D.α i) (Ne.symm he),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hz,Complex.ofReal_zero,zero_smul,zero_add,R.anti z (D.α i),Complex.ofReal_neg,
    neg_smul,RootBrackets.F]

lemma neutral_product (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hz : D.degree f z = 0) (hb : D.degree f b = 1) (hc : D.degree f c = 1) :
    R.E c * (R.F z * (R.F b * v)) =
      -(R.N z b c : ℂ) • ((D.pairing f c:ℂ) • v) := by
  have he : R.F z * (R.F b * v) = adM (R.F z) (R.F b) * v := by
    rw [ad_apply,sub_mul,mul_assoc,mul_assoc,H.lower_zero fr hz,mul_zero,sub_zero]
  rw [he,R.lower,neg_mul,Finset.sum_mul,mul_neg,Finset.mul_sum,Finset.sum_eq_single c]
  · rw [smul_mul_assoc,mul_smul_comm,H.raise_same fr,neg_smul]
  · intro j _ hj
    by_cases hn : R.N z b j = 0
    · rw [hn,Complex.ofReal_zero,zero_smul,zero_mul,mul_zero]
    have := D.degree_add f hn
    rw [smul_mul_assoc,mul_smul_comm,H.raise_other fr (Ne.symm hj) (by omega),smul_zero]
  exact fun h => (h (mem_univ c)).elim

lemma mixed_action (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hs : D.degree f (D.α i) = 1) (ha : D.degree f a = 1)
    (hb : D.degree f b = 1) (hc : D.degree f c = 1) :
    R.E c * (adM (R.E (D.α i)) (R.F a) * (R.F b * v)) =
      (delta (D.α i) a * ((D.pairing f (D.α i):ℂ) -
        R.values (R.rootWeight (D.α i)) b) * delta c b -
        ∑ z, (R.N z (D.α i) a:ℂ) * R.N z b c) • ((D.pairing f c:ℂ) • v) := by
  have hw := (H.eigen.lower b).linear (R.rootWeight (D.α i))
  have hp : (∑ k, R.rootWeight (D.α i) k * (H.ν - R.rootWeight b) k) =
      D.pairing f (D.α i) - R.values (R.rootWeight (D.α i)) b := by
    change R.rootWeight (D.α i) ⬝ᵥ (H.ν - R.rootWeight b) = _
    rw [dotProduct_sub,dotProduct_comm _ H.ν,← H.coefficients]
    rfl
  rw [mixed_simple D fr,add_mul,mul_add,smul_mul_assoc,hw,hp,Complex.ofReal_sub,
    mul_smul_comm,mul_smul_comm,compare_lower H fr hc hb,
    sub_eq_add_neg (_ * _ * _) (∑ _, _),add_smul,neg_smul,mul_smul,mul_smul]
  congr 1
  rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_smul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hn : R.N z (D.α i) a = 0
  · rw [hn,Complex.ofReal_zero,zero_smul,zero_mul,zero_mul,mul_zero,zero_smul,neg_zero]
  have hz : D.degree f z = 0 := by
    have := D.degree_add f hn
    omega
  rw [smul_mul_assoc,mul_smul_comm,neutral_product H fr hz hb hc,
    neg_smul,smul_neg,mul_smul]

lemma raise_pair (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hs : D.degree f (D.α i) = 1) (ha : D.degree f a = 1)
    (hb : D.degree f b = 1) (hc : D.degree f c = 1) :
    R.E c * (R.E (D.α i) * (R.F a * (R.F b * v))) =
      (delta (D.α i) a * ((D.pairing f (D.α i):ℂ) -
        R.values (R.rootWeight (D.α i)) b) * delta c b -
        (∑ z, (R.N z (D.α i) a:ℂ) * R.N z b c) +
        delta (D.α i) b * (D.pairing f (D.α i):ℂ) * delta c a) • ((D.pairing f c:ℂ) • v) := by
  rw [← mul_assoc (R.E (D.α i)), ← sub_add_cancel (R.E (D.α i) * R.F a)
      (R.F a * R.E (D.α i)),← ad_apply,add_mul,mul_add,mixed_action H fr hs ha hb hc,
    mul_assoc (R.F a) (R.E (D.α i)),compare_lower H fr hs hb,mul_smul_comm,
    mul_smul_comm,mul_smul_comm,mul_smul_comm,compare_lower H fr hc ha,add_smul,
    mul_smul,mul_smul]

end SymmetricSquare

end Kpz.Yangian.SimpleRoots

