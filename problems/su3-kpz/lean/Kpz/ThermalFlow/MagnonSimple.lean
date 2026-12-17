import Kpz.ThermalFlow.MagnonSaturated
import Kpz.Yangian.SupportedHeight

/-!
# One simple lowering in the ordered pair

In the root expansion of the coupling, only the Cartan term and
the term for the selected simple root contribute to the ordered
pair acting on the polarized state. Their coefficients are opposite.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian.Magnon

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K}
    {x : Matrix (Fin d) Unit ℂ} {ν u ρ : I → ℝ} {f : K → ℕ} {h : Two d}

open RootBasis Kpz.ThermalCurrent

variable {i : K}

lemma simple_action (hx : R.HighestColumn ν x) (fr : RootFrame R ρ)
    (D : SimpleRoots R K) (i : K) :
    adM (R.E (D.α i)) (R.F (D.α i)) * vacuum x =
      (R.values ν (D.α i) : ℂ) • vacuum x := by
  have : Nonempty J := ⟨D.α i⟩
  rw [fr.coroot,(vacuum_weight hx).linear]
  simp only [rootWeight,values,mul_comm]

lemma simple_other (hx : R.HighestColumn ν x) {a : J} (ha : a ≠ D.α i) :
    adM (R.E a) (R.F (D.α i)) * vacuum x = 0 := by
  have hz (b k : J) : R.N b k (D.α i) = 0 := by
    by_contra hn
    have := D.height_add hn
    have := D.height_pos b
    have := D.height_pos k
    have := D.height_one i
    omega
  rw [ad_skew,RootBrackets.F,R.mixed _ _ ha.symm]
  simp only [hz,Complex.ofReal_zero,zero_smul,add_zero,neg_mul,Finset.sum_mul,
    Matrix.smul_mul,vacuum_raised hx,smul_zero,Finset.sum_const_zero,neg_zero]

omit [Fintype I] [Fintype J] in
lemma first_ad (A B C : One d) :
    adM (A ⊗ₖ B) (C ⊗ₖ 1) = adM A C ⊗ₖ B := by
  rw [ad_skew,ad_first_kron,ad_skew,← neg_one_smul ℂ (adM A C),smul_kronecker,neg_one_smul,neg_neg]

lemma oriented_action (hx : R.HighestColumn ν x) (fr : RootFrame R ρ)
    (D : SimpleRoots R K) (i : K) :
    oriented V (R.F (D.α i)) * (vacuum x ⊗ₖ vacuum x) =
      -(R.values ν (D.α i) : ℂ) •
        ((R.F (D.α i) * vacuum x) ⊗ₖ vacuum x - vacuum x ⊗ₖ (R.F (D.α i) * vacuum x)) := by
  let b := D.α i
  let p := vacuum x
  let F := R.F b
  have hd :
      (∑ a, (adM (R.H a) F * p) ⊗ₖ (R.H a * p)) =
        -(R.values ν b:ℂ) • ((F*p) ⊗ₖ p) := by
    rw [values,Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_smul]
    refine sum_congr rfl fun a _ => ?_
    dsimp only [F,p]
    rw [R.eig_lower,Matrix.smul_mul,(vacuum_weight hx) a,smul_kronecker,kronecker_smul,
      smul_smul,Complex.ofReal_mul,neg_mul,mul_comm]
  have he :
      (∑ a, ((adM (R.E a) F * p) ⊗ₖ (R.F a * p) +
        (adM (R.F a) F * p) ⊗ₖ (R.E a * p))) =
        (R.values ν b:ℂ) • (p ⊗ₖ (F*p)) := by
    simp only [p,vacuum_raised hx,kronecker_zero,add_zero]
    rw [sum_eq_single b]
    · unfold F b
      rw [simple_action hx fr D i,smul_kronecker]
    · intro a _ ha
      rw [show adM (R.E a) F * vacuum x = 0 from simple_other hx ha,zero_kronecker]
    · simp
  change adM (coupling V) (F ⊗ₖ 1) * (p ⊗ₖ p) =
    -(R.values ν b:ℂ) • ((F*p) ⊗ₖ p - p ⊗ₖ (F*p))
  have hadd (X Y Z : Two d) : adM (X+Y) Z = adM X Z + adM Y Z := by
    rw [ad_skew,map_add,neg_add,← ad_skew,← ad_skew]
  rw [R.dual_basis,hadd,ad_sum_left,ad_sum_left]
  simp only [hadd]
  simp only [first_ad,Matrix.add_mul,Finset.sum_mul,← mul_kronecker_mul]
  rw [hd]
  erw [he,smul_sub,neg_smul,neg_smul]
  abel

end Kpz.Yangian.Magnon
