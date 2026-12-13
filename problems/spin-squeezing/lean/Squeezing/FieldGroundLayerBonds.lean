module

public import Squeezing.FieldGroundXXZ

@[expose] public section

/-!
# Reflected matrix elements of a graph of XXZ bonds

The same graph with the same real coefficients is present within each
layer. Additional bonds connect corresponding sites in the two layers.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinTraces OAT Parity
  HybridCasimir HybridCap HybridQuench
open scoped InnerProductSpace

variable {n : ℕ}

theorem first_bond (i j : Fin n) (p d : ℝ) (x y u v : Space n) :
    inner ℂ ((halves n).pair x y) (bond (first i) (first j) p d ((halves n).pair u v)) =
      inner ℂ x (bond i j p d u)*inner ℂ v y := by
  simp only [bond,axialBond,dotOp,smul_apply,add_apply,mul_apply_eq_comp,
    left_site,inner_smul_right,inner_add_right,Halves.product]
  ring

theorem second_bond (i j : Fin n) (p d : ℝ) (x y u v : Space n) :
    inner ℂ ((halves n).pair x y) (bond (second i) (second j) p d ((halves n).pair u v)) =
      inner ℂ x u*star (inner ℂ y (bond i j p d v)) := by
  simp only [bond,axialBond,dotOp,smul_apply,add_apply,mul_apply_eq_comp,
    right_x,right_y,right_z,map_neg,neg_neg,inner_smul_right,
    inner_add_right,Halves.product,star_add,star_mul,Complex.star_def,Complex.conj_ofReal,
    inner_conj_symm]
  ring

theorem vertical_bond (i : Fin n) (p d : ℝ) (x y u v : Space n) :
    (halves n).elementRe (bond (first i) (second i) p d) x y u v =
      -(p/4*(inner ℂ x (localOp X i u)*star (inner ℂ y (localOp X i v))).re +
        p/4*(inner ℂ x (localOp Y i u)*star (inner ℂ y (localOp Y i v))).re +
        d/4*(inner ℂ x (localOp Z i u)*star (inner ℂ y (localOp Z i v))).re) := by
  simp only [Halves.elementRe,bond,axialBond,dotOp,smul_apply,add_apply,mul_apply_eq_comp,
    right_x,right_y,right_z,map_neg,left_site,
    inner_smul_right,inner_add_right,inner_neg_right,Halves.product,Complex.star_def,
    inner_conj_symm,Complex.add_re,Complex.neg_re,Complex.re_ofReal_mul]
  ring

variable {ι : Type*} [Fintype ι] (l r : ι → Fin n) (p d : ι → ℝ) (a b : Fin n → ℝ)

/-- No sign restrictions apply on horizontal bonds. The field result
below will require an antiferromagnetic axial and nonpositive planar
coefficient between layers. -/
def model : Op (n+n) :=
  graph (Sum.elim (first ∘ l) (Sum.elim (second ∘ l) first))
    (Sum.elim (first ∘ r) (Sum.elim (second ∘ r) second))
    (Sum.elim p (Sum.elim p a)) (Sum.elim d (Sum.elim d b))

theorem symmetric : (model l r p d a b).toLinearMap.IsSymmetric :=
  graph_symmetric _ _ _ _

theorem conserved : Commute (model l r p d a b) (jz (n+n)) :=
  graph_charge _ _ _ _

theorem extensive :
    ‖comm (jx (n+n)) (comm (model l r p d a b) (jx (n+n)))‖ ≤
      2*(∑ i, |p i+d i|) + ∑ i, |a i+b i| := by
  unfold model
  refine (graph_bound _ _ _ _).trans ?_
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  linarith

theorem model_split :
    model l r p d a b =
      graph (first ∘ l) (first ∘ r) p d + graph (second ∘ l) (second ∘ r) p d +
      ∑ i, bond (first i) (second i) (a i) (b i) := by
  simp only [model,graph,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,add_assoc]

theorem first_graph (x y u v : Space n) :
    inner ℂ ((halves n).pair x y) (graph (first ∘ l) (first ∘ r) p d ((halves n).pair u v)) =
      inner ℂ x (graph l r p d u)*inner ℂ v y := by
  simp only [graph,sum_apply,inner_sum,Function.comp_apply,first_bond,Finset.sum_mul]

theorem second_graph (x y u v : Space n) :
    inner ℂ ((halves n).pair x y) (graph (second ∘ l) (second ∘ r) p d ((halves n).pair u v)) =
      inner ℂ x u*star (inner ℂ y (graph l r p d v)) := by
  simp only [graph,sum_apply,inner_sum,Function.comp_apply,second_bond,star_sum,Finset.mul_sum]

end Squeezing.FieldGround.Layers
