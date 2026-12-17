import Kpz.Yangian.HighestFunctional

/-!
# Two realizations of the same highest column

Let a linear change of generators preserve brackets and adjoints.
If there is still a highest column of the original weight, then the
two representations are unitarily equivalent. To construct the
intertwiner it suffices to compare Gram matrices of lowering words.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {x y : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}
    {Q : Module.End ℂ (One d)}

structure Match (R : RootBasis V I J) (ν : I → ℝ) (Q : Module.End ℂ (One d))
    (y : Matrix (Fin d) Unit ℂ) : Prop where
  bracket : ∀ A B, Q (adM A B) = adM (Q A) (Q B)
  star : ∀ A, Q Aᴴ = (Q A)ᴴ
  nonzero : y ≠ 0
  raised : ∀ j, Q (R.E j) * y = 0
  cartan : ∀ a, Q (R.H a) * y = (ν a:ℂ) • y

inductive PairedWords (R : RootBasis V I J) (Q : Module.End ℂ (One d))
    (x y : Matrix (Fin d) Unit ℂ) : One d → One d → Prop
  | start (c : Matrix Unit (Fin d) ℂ) : PairedWords R Q x y (x * c) (y * c)
  | zero : PairedWords R Q x y 0 0
  | add {A B C D} : PairedWords R Q x y A B → PairedWords R Q x y C D →
      PairedWords R Q x y (A+C) (B+D)
  | smul (z : ℂ) {A B} : PairedWords R Q x y A B → PairedWords R Q x y (z • A) (z • B)
  | lower (j : J) {A B} : PairedWords R Q x y A B →
      PairedWords R Q x y (R.F j * A) (Q (R.F j) * B)

namespace PairedWords

variable {A B C D : One d}

lemma lift (h : R.Lowered x A) (Q : Module.End ℂ (One d)) (y : Matrix (Fin d) Unit ℂ) :
    ∃ B, R.PairedWords Q x y A B := by
  induction h with
  | start c => exact ⟨_,.start c⟩
  | zero => exact ⟨_,.zero⟩
  | add _ _ h k =>
    obtain ⟨_,ha⟩ := h
    obtain ⟨_,hb⟩ := k
    exact ⟨_,.add ha hb⟩
  | smul z _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.smul z h⟩
  | lower j _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.lower j h⟩

lemma sum {L : Type*} [Fintype L] {f g : L → One d}
    (h : ∀ i, R.PairedWords Q x y (f i) (g i)) :
    R.PairedWords Q x y (∑ i, f i) (∑ i, g i) := by
  classical
  induction (univ : Finset L) using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact .add (h i) ih

variable (h : R.PairedWords Q x y A B) (hx : R.HighestColumn ν x) (hy : R.Match ν Q y)

include h hx hy

lemma cartan (a : I) : R.PairedWords Q x y (R.H a * A) (Q (R.H a) * B) := by
  induction h with
  | start c =>
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx.cartan,hy.cartan,
      Matrix.smul_mul,Matrix.smul_mul]
    exact .smul _ (.start _)
  | zero => rw [mul_zero,mul_zero]; exact .zero
  | add _ _ h k => rw [mul_add,mul_add]; exact .add h k
  | smul z _ h => rw [mul_smul_comm,mul_smul_comm]; exact h.smul z
  | lower j h ih =>
    have he := R.eig_lower a j
    have hf := congrArg Q he
    rw [hy.bracket,map_smul,ad_apply,sub_eq_iff_eq_add] at hf
    rw [ad_apply,sub_eq_iff_eq_add] at he
    simp only [← mul_assoc (R.H a),← mul_assoc (Q (R.H a)),he,hf,add_mul,
      smul_mul_assoc,mul_assoc (R.F j),mul_assoc (Q (R.F j))]
    exact .add (.smul _ (.lower j h)) (.lower j ih)

lemma raising (hv : V.cT ≠ 0) (i : J) :
    R.PairedWords Q x y (R.E i * A) (Q (R.E i) * B) := by
  induction h generalizing i with
  | start c =>
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx.raised,hy.raised,
      Matrix.zero_mul]
    exact .zero
  | zero => rw [mul_zero,mul_zero]; exact .zero
  | add _ _ h k => rw [mul_add,mul_add]; exact .add (h i) (k i)
  | smul z _ h => rw [mul_smul_comm,mul_smul_comm]; exact (h i).smul z
  | @lower j M Z h ih =>
    have he (X Y : One d) : X * Y = adM X Y + Y * X := by rw [ad_apply,sub_add_cancel]
    rw [← mul_assoc,← mul_assoc,he (R.E i) (R.F j),he (Q (R.E i)) (Q (R.F j)),
      add_mul,add_mul,mul_assoc (R.F j),mul_assoc (Q (R.F j)),← hy.bracket]
    refine .add ?_ (.lower j (ih i))
    by_cases ht : i = j
    · subst i
      obtain ⟨z,hz⟩ := R.coroot hv j
      rw [hz,map_sum,Finset.sum_mul,Finset.sum_mul]
      apply sum
      intro a
      rw [map_smul,smul_mul_assoc,smul_mul_assoc]
      exact .smul _ (h.cartan hx hy a)
    rw [ad_skew,RootBrackets.F,R.mixed j i (Ne.symm ht),map_neg,neg_mul,neg_mul,
      map_sum,Finset.sum_mul,Finset.sum_mul]
    refine (show ∀ {U V : One d}, R.PairedWords Q x y U V → R.PairedWords Q x y (-U) (-V)
      from fun h => by simpa only [neg_one_smul] using h.smul (-1)) ?_
    apply sum
    intro k
    simp only [add_mul,smul_mul_assoc,map_add,map_smul]
    exact .add (.smul _ (ih k)) (.smul _ (.lower k h))

lemma spin (hv : V.cT ≠ 0) (a : Fin N) :
    R.PairedWords Q x y (V.T a * A) (Q (V.T a) * B) := by
  have hn := Complex.ofReal_ne_zero.mpr hv
  rw [← inv_smul_smul₀ hn (V.T a),R.spin_expansion,map_smul,smul_mul_assoc,smul_mul_assoc]
  apply PairedWords.smul
  rw [map_add,map_sum,map_sum,add_mul,add_mul]
  simp only [Finset.sum_mul,map_add,map_smul,add_mul,smul_mul_assoc]
  exact .add (sum fun b => .smul _ (h.cartan hx hy b))
    (sum fun j => .add (.smul _ (h.raising hx hy hv j)) (.smul _ (.lower j h)))

lemma row {z : ℂ} (hz : yᴴ * y = z • (xᴴ * x)) : yᴴ * B = z • (xᴴ * A) := by
  induction h with
  | start c =>
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.smul_mul]
  | zero => simp
  | add _ _ h k => rw [Matrix.mul_add,Matrix.mul_add,h,k,smul_add]
  | smul w _ h => rw [Matrix.mul_smul,Matrix.mul_smul,h,smul_comm]
  | lower j _ _ =>
    have h₁ : yᴴ * Q (R.F j) = 0 := by
      rw [RootBrackets.F,hy.star,← conjTranspose_mul,hy.raised,conjTranspose_zero]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁,hx.lower_left,Matrix.zero_mul,Matrix.zero_mul,smul_zero]

theorem gram {z : ℂ} (hz : yᴴ * y = z • (xᴴ * x)) (hv : V.cT ≠ 0)
    (g : R.PairedWords Q x y C D) : Bᴴ * D = z • (Aᴴ * C) := by
  induction h generalizing C D with
  | start c =>
    rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      g.row hx hy hz,Matrix.mul_smul]
  | zero => simp
  | add _ _ h k =>
    rw [conjTranspose_add,conjTranspose_add,add_mul,add_mul,h g,k g,smul_add]
  | smul r _ h =>
    rw [conjTranspose_smul,conjTranspose_smul,smul_mul_assoc,smul_mul_assoc,h g,smul_comm]
  | lower j _ ih =>
    rw [conjTranspose_mul,conjTranspose_mul,← hy.star,RootBrackets.F,
      conjTranspose_conjTranspose,mul_assoc,mul_assoc]
    exact ih (g.raising hx hy hv j)

end PairedWords

theorem HighestColumn.equivalent (hx : R.HighestColumn ν x) (hy : R.Match ν Q y)
    (hv : V.cT ≠ 0) :
    ∃ W Z : One d, Z * W = 1 ∧ W * Z = 1 ∧ ∀ a, Z * Q (V.T a) * W = V.T a := by
  let z := expectation y 1 / expectation x 1
  have hz : yᴴ * y = z • (xᴴ * x) := by
    have he : z * expectation x 1 = expectation y 1 :=
      div_mul_cancel₀ _ (expectation_one hx.nonzero)
    ext i j
    cases i; cases j
    simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_one] at he
    exact he.symm
  have hn : z ≠ 0 := div_ne_zero (expectation_one hy.nonzero) (expectation_one hx.nonzero)
  obtain ⟨W,hw⟩ := PairedWords.lift (Lowered.all hx hv 1) Q y
  have hu : (z⁻¹ • Wᴴ) * W = 1 := by
    rw [smul_mul_assoc,hw.gram hx hy hz hv hw,inv_smul_smul₀ hn,conjTranspose_one,one_mul]
  refine ⟨W,z⁻¹ • Wᴴ,hu,mul_eq_one_comm.mp hu,?_⟩
  intro a
  rw [mul_assoc,smul_mul_assoc,hw.gram hx hy hz hv (hw.spin hx hy hv a),inv_smul_smul₀ hn,
    conjTranspose_one,one_mul,mul_one]

end Kpz.Yangian.RootBasis

