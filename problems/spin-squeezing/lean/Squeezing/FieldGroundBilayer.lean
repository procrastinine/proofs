module

public import Squeezing.FieldGroundLayerBonds

@[expose] public section

/-!
# A microscopic axial source estimate for an XXZ bilayer

Horizontal XXZ interactions can have arbitrary signs and strengths.
The vertical planar exchange is ferromagnetic or zero and the vertical
ZZ coefficient is positive. The total curvature bound is the sum of
the inverse vertical ZZ strengths, even with inhomogeneous couplings.
No lower bound on a spectral gap is used.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinTraces OAT
open scoped InnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι]

abbrev Channels (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def matrix (i : Channels n) (x u : Space n) : ℂ :=
  Sum.elim (fun j => inner ℂ x (localOp X j u))
    (Sum.elim (fun j => inner ℂ x (localOp Y j u)) (fun j => inner ℂ x (localOp Z j u))) i

def strengths (a b : Fin n → ℝ) : Channels n → ℝ :=
  Sum.elim (fun i => a i/4) (Sum.elim (fun i => a i/4) (fun i => b i/4))

def source (b : Fin n → ℝ) : Channels n → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun i => 2/b i))

variable (l r : ι → Fin n) (p d : ι → ℝ) {a b : Fin n → ℝ}

theorem charge_matrix (hb : ∀ i, 0 < b i) (a : Fin n → ℝ) (x y u v : Space n) :
    (halves n).elementRe (jz (n+n)) x y u v =
      ∑ i, strengths a b i*source b i*
        (matrix i x u * inner ℂ v y - inner ℂ x u * star (matrix i y v)).re := by
  rw [charge_element]
  simp only [Fintype.sum_sum_type,strengths,source,matrix,Sum.elim_inl,Sum.elim_inr,
    mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show b i/4*(2/b i) = 1/2 by have := hb i; field_simp; norm_num]

theorem vertical_element (a b : Fin n → ℝ) (x y u v : Space n) :
    (halves n).elementRe (∑ i, bond (first i) (second i) (a i) (b i)) x y u v =
      -∑ i, strengths a b i * (matrix i x u * star (matrix i y v)).re := by
  have he : (halves n).elementRe (∑ i, bond (first i) (second i) (a i) (b i)) x y u v =
      ∑ i, (halves n).elementRe (bond (first i) (second i) (a i) (b i)) x y u v := by
    rw [Halves.elementRe,sum_apply,inner_sum,Complex.re_sum]
    rfl
  rw [he]
  simp only [vertical_bond,Finset.sum_neg_distrib,Fintype.sum_sum_type,strengths,matrix,
    Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,add_assoc]

theorem horizontal_element (h : ℝ) (x y u v : Space n) :
    inner ℂ ((halves n).pair x y)
      (field (graph (first ∘ l) (first ∘ r) p d + graph (second ∘ l) (second ∘ r) p d)
        (jx (n+n)) h ((halves n).pair u v)) =
      inner ℂ x (field (graph l r p d) (jx n) h u)*inner ℂ v y +
        inner ℂ x u*star (inner ℂ y (field (graph l r p d) (jx n) h v)) := by
  simp only [field,sub_apply,add_apply,smul_apply,inner_sub_right,inner_add_right,
    inner_smul_right,first_graph,second_graph,planar_element,star_sub,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  ring

def interface (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (h : ℝ) :
    Halves.Interface (halves n) (field (model l r p d a b) (jx (n+n)) h)
      (jz (n+n)) (strengths a b) (source b) where
  core x u := inner ℂ x (field (graph l r p d) (jx n) h u)
  channel := matrix
  weights := by
    rintro (i|i|i)
    · exact div_nonneg (ha i) (by norm_num)
    · exact div_nonneg (ha i) (by norm_num)
    exact div_nonneg (hb i).le (by norm_num)
  charge := charge_matrix hb a
  energy := by
    intro x y u v
    rw [model_split,sub_eq_add_neg,←vertical_element,←horizontal_element]
    have hid (A B X : Op (n+n)) : field (A+B) X h = field A X h + B := by
      unfold field
      abel
    rw [hid,Halves.elementRe,add_apply,inner_add_right,Complex.add_re]
    rfl

theorem interface_weight (a : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    Halves.weight (strengths a b) (source b) = ∑ i, 1/b i := by
  simp only [Halves.weight,Fintype.sum_sum_type,strengths,source,Sum.elim_inl,Sum.elim_inr,
    zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hb i
  field_simp
  norm_num

theorem axial_control (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    {χ : ℝ} (hχ : ∑ i, 1/b i ≤ χ*((n+n:ℕ):ℝ)) :
    AxialControl (model l r p d a b) χ := by
  exact AxialControl.of_interface (halves n) (strengths a b) (source b)
    (interface l r p d ha hb) ((interface_weight a hb).le.trans hχ)

theorem axial_uniform (ha : ∀ i, 0 ≤ a i)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ i, δ ≤ b i) :
    AxialControl (model l r p d a b) (1/(2*δ)) := by
  apply axial_control l r p d ha (fun i => hδ.trans_le (hb i))
  refine (Finset.sum_le_sum (fun i _ => one_div_le_one_div_of_le hδ (hb i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
  field_simp
  linarith

end Squeezing.FieldGround.Layers
