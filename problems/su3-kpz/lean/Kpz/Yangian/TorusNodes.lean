import Kpz.Yangian.TorusBasis

/-!
# Integral simple-root coordinates

The simple roots are linearly independent because they lie in an
open half-space and have pairwise nonpositive inner products.
Iterated bracket generation gives each positive root its unique
nonnegative integral coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}
namespace Chamber
variable {D : C.Chamber} {i j : D.Positive}

abbrev Node (D : C.Chamber) := {i : D.Positive // Simple i}

instance (D : C.Chamber) : Fintype D.Node := by
  classical
  exact Fintype.ofFinite _

def root (a : D.Node) : Fin r → ℝ := a.val.val

lemma independent (D : C.Chamber) : LinearIndependent ℝ (root (D:=D)) := by
  let A : LinearMap.BilinForm ℝ (Fin r → ℝ) := dotProductBilin ℝ ℝ
  have hp : A.toQuadraticMap.PosDef := by
    intro x hx
    change 0 < x ⬝ᵥ x
    exact lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (x a))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  exact A.linearIndependent_of_pairwise_le_zero hp (A D.u) root
    (fun i => i.val.prop.2)
    (fun i j hij => i.prop.obtuse j.prop (fun he => hij (Subtype.ext he)))

def combine (m : D.Node → ℕ) : Fin r → ℝ := ∑ a, (m a : ℝ) • root a

lemma combine_add (m n : D.Node → ℕ) : combine (m+n) = combine m + combine n := by
  simp only [combine,Pi.add_apply,Nat.cast_add,add_smul,Finset.sum_add_distrib]

lemma combine_injective (D : C.Chamber) : Function.Injective (combine (D:=D)) := by
  intro m n he
  have hf : (fun a => (m a:ℝ)) = (fun a => (n a:ℝ)) :=
    D.independent.fintypeLinearCombination_injective he
  funext i
  exact_mod_cast congrFun hf i

lemma combine_single [DecidableEq D.Node] (a : D.Node) : combine (Pi.single a 1) = root a := by
  simp [combine,Pi.single_apply,ite_smul]

lemma expansion (i : D.Positive) : ∃ m : D.Node → ℕ, combine m = i.val := by
  classical
  refine Chamber.induction (P:=fun j => ∃ m : D.Node → ℕ, combine m = j.val)
    (fun j hj => ⟨_,combine_single ⟨j,hj⟩⟩) ?_ i
  rintro a b c he _ _ _ _ _ ⟨m,hm⟩ ⟨n,hn⟩
  exact ⟨m+n,by rw [combine_add,hm,hn,he]⟩

def coeff (i : D.Positive) : D.Node → ℕ := (expansion i).choose

lemma coeff_eq (i : D.Positive) : combine (coeff i) = i.val := (expansion i).choose_spec

lemma coeff_single [DecidableEq D.Node] (a : D.Node) :
    coeff a.val = Pi.single a 1 := by
  apply D.combine_injective
  rw [coeff_eq,combine_single]
  rfl

lemma coeff_self (a : D.Node) : coeff a.val a = 1 := by
  classical
  rw [coeff_single,Pi.single_eq_same]

lemma coeff_other (a b : D.Node) (h : a ≠ b) : coeff b.val a = 0 := by
  classical
  rw [coeff_single,Pi.single_eq_of_ne h]

lemma coeff_add {i j k : D.Positive} (h : i.val = j.val + k.val) :
    coeff i = coeff j + coeff k := by
  apply D.combine_injective
  rw [combine_add,coeff_eq,coeff_eq,coeff_eq,h]

lemma exists_coeff (i : D.Positive) : ∃ a, 0 < coeff i a := by
  by_contra! hn
  have hz : coeff i = 0 := funext fun a => Nat.eq_zero_of_le_zero (hn a)
  apply D.nonzero i
  rw [← coeff_eq i,hz]
  simp [combine]

lemma pairing (i j : D.Positive) :
    i.val ⬝ᵥ j.val =
      ∑ a, ∑ b, ((coeff i a:ℝ) * coeff j b) * (root a ⬝ᵥ root b) := by
  rw [← coeff_eq i, ← coeff_eq j,combine,combine,sum_dotProduct]
  simp only [dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_assoc,mul_left_comm]

end Chamber

end Torus
end Kpz.Yangian.RootConstruction

