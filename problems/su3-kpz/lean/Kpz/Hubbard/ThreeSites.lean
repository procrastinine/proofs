import Kpz.Hubbard.Quadratic
import Mathlib.Tactic.NoncommRing

/-!
# Two bonds with a common site

The sum of the terms that contain the currents of two neighbouring bonds and the ordered spins of the three sites vanishes. All commutators in these terms are commutators of
quadratic operators, except for one identity on the two sites of a bond, which is a hypothesis here.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Yangian.Corrected
open Axis
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The standard matrices of a doublet. -/
def doublet : Axis → Matrix (Fin 2) (Fin 2) ℂ
  | e => !![0,1;0,0]
  | f => !![0,0;1,0]
  | h => !![1,0;0,-1]

theorem doublet_products : doublet e*doublet e = 0 ∧ doublet f*doublet f = 0 ∧ doublet e*doublet f-doublet f*doublet e = doublet h ∧ doublet e*doublet h = -doublet e ∧
    doublet h*doublet e = doublet e ∧ doublet f*doublet h = doublet f ∧ doublet h*doublet f = -doublet f ∧ doublet h*doublet h = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [doublet,Matrix.mul_apply,Fin.sum_univ_two]

variable {P A : Type*} [Fintype P] [DecidableEq P] [Ring A] [Algebra ℂ A] (m : Modes (P × Fin 2) A)

namespace Modes

/-- The three operators for a matrix on the positions. -/
def triple (D : Matrix P P ℂ) : Triple A := fun a => m.quad (D ⊗ₖ doublet a)

theorem triple_apply (D : Matrix P P ℂ) (a : Axis) : m.triple D a = m.quad (D ⊗ₖ doublet a) := rfl

theorem triple_add (D D' : Matrix P P ℂ) : m.triple (D+D') = m.triple D+m.triple D' := by
  funext a
  change m.quad _ = m.quad _+m.quad _
  rw [← quad_add,Matrix.add_kronecker]

theorem triple_smul (c : ℂ) (D : Matrix P P ℂ) : m.triple (c•D) = c•m.triple D := by
  funext a
  change m.quad _ = c•m.quad _
  rw [← quad_smul,Matrix.smul_kronecker]

theorem triple_zero : m.triple (0 : Matrix P P ℂ) = 0 := by
  funext a
  change m.quad _ = 0
  rw [Matrix.zero_kronecker,quad_zero]

theorem triple_neg (D : Matrix P P ℂ) : m.triple (-D) = -m.triple D := by
  have h := m.triple_add D (-D)
  rw [add_neg_cancel,triple_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem triple_sum {ι : Type*} (s : Finset ι) (D : ι → Matrix P P ℂ) : m.triple (∑ i ∈ s, D i) = ∑ i ∈ s, m.triple (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [triple_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,triple_add,ih]

theorem triple_cubic (D : Matrix P P ℂ) : ⁅⁅m.triple D e,m.triple D f⁆,m.triple D h⁆ = 0 := m.quad_cubic D doublet_products.2.2.1

variable (D D' : Matrix P P ℂ)

/-- The commutators of these operators. -/
theorem triple_ee : ⁅m.triple D e,m.triple D' e⁆ = 0 := by
  rw [triple_apply,triple_apply,quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,doublet_products.1,kronecker_zero,kronecker_zero,sub_self,quad_zero]

theorem triple_ff : ⁅m.triple D f,m.triple D' f⁆ = 0 := by
  rw [triple_apply,triple_apply,quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,doublet_products.2.1,kronecker_zero,kronecker_zero,sub_self,quad_zero]

theorem triple_eh : ⁅m.triple D e,m.triple D' h⁆ = -m.triple (D*D'+D'*D) e := by
  rw [triple_apply,triple_apply,quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,doublet_products.2.2.2.1,doublet_products.2.2.2.2.1,← Pi.neg_apply (m.triple _),← triple_neg]
  congr 1
  ext x y
  simp only [Matrix.sub_apply,kroneckerMap_apply,Matrix.neg_apply,Matrix.add_apply]
  ring

theorem triple_fh : ⁅m.triple D f,m.triple D' h⁆ = m.triple (D*D'+D'*D) f := by
  rw [triple_apply,triple_apply,quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,doublet_products.2.2.2.2.2.1,doublet_products.2.2.2.2.2.2.1]
  change _ = m.quad _
  congr 1
  ext x y
  simp only [Matrix.sub_apply,kroneckerMap_apply,Matrix.neg_apply,Matrix.add_apply]
  ring

theorem triple_pair : ⁅m.triple D e,m.triple D' f⁆+⁅m.triple D' e,m.triple D f⁆ = m.triple (D*D'+D'*D) h := by
  simp only [triple_apply]
  rw [quad_commutator,quad_commutator,← quad_add]
  congr 1
  simp only [← mul_kronecker_mul]
  rw [← doublet_products.2.2.1]
  ext x y
  simp only [Matrix.sub_apply,kroneckerMap_apply,Matrix.add_apply]
  ring

theorem triple_apart (h₁ : D*D' = 0) (h₂ : D'*D = 0) : Apart (m.triple D) (m.triple D') := by
  intro a b
  change ⁅m.quad _,m.quad _⁆ = 0
  rw [quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,h₁,h₂,zero_kronecker,zero_kronecker,sub_self,quad_zero]

/-- A projection on the positions of a matrix gives its rotations. -/
theorem triple_covariant {Q D : Matrix P P ℂ} (h₁ : Q*D = D) (h₂ : D*Q = D) : Covariant (m.triple Q) (m.triple D) := by
  have key (a b : Axis) : ⁅m.triple Q a,m.triple D b⁆ = m.quad (D ⊗ₖ (doublet a*doublet b-doublet b*doublet a)) := by
    rw [triple_apply,triple_apply,quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,h₁,h₂]
    congr 1
    ext x y
    simp only [Matrix.sub_apply,kroneckerMap_apply]
    ring
  have two (X : A) : (2:A)*X = (2:ℂ)•X := by rw [two_mul,two_smul]
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈⟩ := doublet_products
  constructor <;> rw [key] <;> simp only [p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,sub_self,Matrix.kronecker_zero,quad_zero,triple_apply,two]
  · rw [← neg_smul,← quad_smul,← Matrix.kronecker_smul]; congr 2; module
  · rw [← neg_one_smul ℂ,← quad_smul,← Matrix.kronecker_smul,← p₃]; congr 2; module
  · rw [← quad_smul,← Matrix.kronecker_smul]; congr 2; module
  · rw [← quad_smul,← Matrix.kronecker_smul]; congr 2; module
  · rw [← neg_smul,← quad_smul,← Matrix.kronecker_smul]; congr 2; module

end Modes

omit [Algebra ℂ A] in
/-- The change of the ordered spins of an interval by a correction inside it, if another spin is on the right. -/
theorem outer_right {q p y : Triple A} (hy : Covariant q y) (hp : Apart p y) : ⁅twist q p e,y f⁆+⁅y e,twist q p f⁆ = 2*(y e*p f-y f*p e) := by
  have hs := hp.symm
  have h₁ := hy.flip
  simp only [twist,sub_lie,lie_sub,prod_lie,lie_prod,hp _ _,hs _ _,hy.hf,hy.ef,h₁.ef,h₁.eh,mul_zero,add_zero,zero_add]
  have c₁ := hp.mul f e
  have c₂ := hp.mul e f
  have c₃ := hp.mul h h
  simp only [neg_mul,mul_assoc]
  noncomm_ring

omit [Algebra ℂ A] in
theorem outer_left {q p z : Triple A} (hz : Covariant p z) (hq : Apart q z) : ⁅twist q p e,z f⁆+⁅z e,twist q p f⁆ = 2*(q e*z f-q f*z e) := by
  have hs := hq.symm
  have h₁ := hz.flip
  simp only [twist,sub_lie,lie_sub,prod_lie,lie_prod,hq _ _,hs _ _,hz.hf,hz.ef,h₁.ef,h₁.eh,zero_mul,add_zero,zero_add]
  noncomm_ring

/-- The terms with two corrections vanish on three sites if the operators have the commutators of two neighbouring bonds. -/
theorem mixed_three {s₀ s₁ s₂ y z w : Triple A} (hy : Covariant (s₀+s₁) y) (hz : Covariant (s₁+s₂) z) (ay : Apart s₂ y) (az : Apart s₀ z) (aw : Apart s₁ w)
    (iy : ⁅twist s₀ s₁ e,y f⁆+⁅y e,twist s₀ s₁ f⁆ = 0) (iz : ⁅twist s₁ s₂ e,z f⁆+⁅z e,twist s₁ s₂ f⁆ = 0) (hw : ⁅y e,z f⁆+⁅z e,y f⁆ = w h)
    (w₀e : ⁅w h,s₀ e⁆ = w e) (w₀f : ⁅w h,s₀ f⁆ = -w f) (w₂e : ⁅w h,s₂ e⁆ = w e) (w₂f : ⁅w h,s₂ f⁆ = -w f)
    (yz : ⁅y e,z h⁆ = -w e) (yz' : ⁅y f,z h⁆ = w f) (zy : ⁅z e,y h⁆ = -w e) (zy' : ⁅z f,y h⁆ = w f)
    (s₂z : ⁅s₂ e,z h⁆ = -z e) (s₂z' : ⁅s₂ f,z h⁆ = z f) (s₀y : ⁅s₀ e,y h⁆ = -y e) (s₀y' : ⁅s₀ f,y h⁆ = y f) :
    mixed (twist s₀ s₁+twist (s₀+s₁) s₂) y z = 0 := by
  let x := twist s₀ s₁+twist (s₀+s₁) s₂
  have hx : x = twist s₁ s₂+twist s₀ (s₁+s₂) := by
    funext a
    cases a <;> simp only [x,twist,Pi.add_apply] <;> noncomm_ring
  have u₁ : ⁅x e,y f⁆+⁅y e,x f⁆ = 2*(y e*s₂ f-y f*s₂ e) := by
    rw [← outer_right hy ay,← zero_add (⁅twist (s₀+s₁) s₂ e,y f⁆+_),← iy]
    simp only [x,Pi.add_apply,add_lie,lie_add]
    abel
  have u₂ : ⁅x e,z f⁆+⁅z e,x f⁆ = 2*(s₀ e*z f-s₀ f*z e) := by
    rw [← outer_left hz az,← zero_add (⁅twist s₀ (s₁+s₂) e,z f⁆+_),← iz,hx]
    simp only [Pi.add_apply,add_lie,lie_add]
    abel
  have two (a b : A) : ⁅(2:A)*a,b⁆ = 2*⁅a,b⁆ := by rw [two_mul,add_lie,two_mul]
  have two' (a b : A) : ⁅a,(2:A)*b⁆ = 2*⁅a,b⁆ := by rw [two_mul,lie_add,two_mul]
  have c (a : Axis) : ⁅w h,s₁ a⁆ = 0 := aw.symm h a
  have t₁ : ⁅w h,x h⁆ = 2*(w e*s₂ f-s₀ e*w f+w f*s₂ e-s₀ f*w e) := by
    have k₁ := aw.mul e f
    have k₂ := aw.mul f e
    simp only [x,Pi.add_apply,twist,lie_add,two',lie_sub,lie_prod,add_mul,w₀e,w₀f,w₂e,w₂f,c,mul_zero,add_zero,mul_neg,neg_mul,k₁,k₂]
    noncomm_ring
  have t₂ : ⁅2*(y e*s₂ f-y f*s₂ e),z h⁆ = 2*(y e*z f-w e*s₂ f+y f*z e-w f*s₂ e) := by
    simp only [two,sub_lie,prod_lie,yz,yz',s₂z,s₂z']
    noncomm_ring
  have t₃ : ⁅2*(s₀ e*z f-s₀ f*z e),y h⁆ = 2*(s₀ e*w f-y e*z f+s₀ f*w e-y f*z e) := by
    simp only [two,sub_lie,prod_lie,zy,zy',s₀y,s₀y']
    noncomm_ring
  change ⁅⁅y e,z f⁆+⁅z e,y f⁆,x h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,z h⁆+⁅⁅x e,z f⁆+⁅z e,x f⁆,y h⁆ = 0
  rw [hw,u₁,u₂,t₁,t₂,t₃]
  noncomm_ring

/-- The terms with the currents of two neighbouring bonds vanish on the three sites of the bonds. -/
theorem Modes.mixed_bonds {p₀ p₁ p₂ : P} (h₀₁ : p₀ ≠ p₁) (h₁₂ : p₁ ≠ p₂) (h₀₂ : p₀ ≠ p₂) (α β γ δ : ℂ) :
    let s := fun p => m.triple (single p p 1)
    let y := m.triple (single p₀ p₁ α+single p₁ p₀ β)
    let z := m.triple (single p₁ p₂ γ+single p₂ p₁ δ)
    ⁅twist (s p₀) (s p₁) e,y f⁆+⁅y e,twist (s p₀) (s p₁) f⁆ = 0 → ⁅twist (s p₁) (s p₂) e,z f⁆+⁅z e,twist (s p₁) (s p₂) f⁆ = 0 →
      Kpz.Yangian.Corrected.mixed (twist (s p₀) (s p₁)+twist (s p₀+s p₁) (s p₂)) y z = 0 := by
  intro s y z iy iz
  have h₁₀ := h₀₁.symm
  have h₂₁ := h₁₂.symm
  have h₂₀ := h₀₂.symm
  let Y : Matrix P P ℂ := single p₀ p₁ α+single p₁ p₀ β
  let Z : Matrix P P ℂ := single p₁ p₂ γ+single p₂ p₁ δ
  let W := Y*Z+Z*Y
  have hW : W = single p₀ p₂ (α*γ)+single p₂ p₀ (δ*β) := by
    simp only [W,Y,Z,Matrix.add_mul,Matrix.mul_add,single_mul_single_same,single_mul_single_of_ne,ne_eq,h₀₁,h₁₂,h₀₂,h₁₀,h₂₁,h₂₀,not_false_eq_true,add_zero,zero_add]
  have fe (Q D : Matrix P P ℂ) (h₁ : Q*D+D*Q = D) : ⁅m.triple Q e,m.triple D h⁆ = -m.triple D e ∧ ⁅m.triple Q f,m.triple D h⁆ = m.triple D f ∧
      ⁅m.triple D h,m.triple Q e⁆ = m.triple D e ∧ ⁅m.triple D h,m.triple Q f⁆ = -m.triple D f := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [triple_eh,h₁]
    · rw [triple_fh,h₁]
    · rw [← lie_skew,triple_eh,h₁,neg_neg]
    · rw [← lie_skew,triple_fh,h₁]
  have k₀W : single p₀ p₀ 1*W+W*single p₀ p₀ 1 = W := by
    rw [hW]; simp [Matrix.mul_add,Matrix.add_mul,single_mul_single_of_ne,h₀₂,h₂₀]
  have k₂W : single p₂ p₂ 1*W+W*single p₂ p₂ 1 = W := by
    rw [hW]; simp [Matrix.mul_add,Matrix.add_mul,single_mul_single_of_ne,h₀₂,h₂₀,add_comm]
  have k₂Z : single p₂ p₂ 1*Z+Z*single p₂ p₂ 1 = Z := by
    simp [Z,Matrix.mul_add,Matrix.add_mul,single_mul_single_of_ne,h₁₂,h₂₁,add_comm]
  have k₀Y : single p₀ p₀ 1*Y+Y*single p₀ p₀ 1 = Y := by
    simp [Y,Matrix.mul_add,Matrix.add_mul,single_mul_single_of_ne,h₀₁,h₁₀]
  have cY : Covariant (s p₀+s p₁) y := by
    change Covariant (m.triple _+m.triple _) _
    rw [← triple_add]
    refine m.triple_covariant ?_ ?_ <;> simp [Matrix.mul_add,Matrix.add_mul,single_mul_single_of_ne,h₀₁,h₁₀,add_comm]
  have cZ : Covariant (s p₁+s p₂) z := by
    change Covariant (m.triple _+m.triple _) _
    rw [← triple_add]
    refine m.triple_covariant ?_ ?_ <;> simp [Matrix.mul_add,Matrix.add_mul,single_mul_single_of_ne,h₁₂,h₂₁,add_comm]
  have aY : Apart (s p₂) y := m.triple_apart _ _ (by simp [Matrix.mul_add,single_mul_single_of_ne,h₂₀,h₂₁]) (by simp [Matrix.add_mul,single_mul_single_of_ne,h₀₂,h₁₂])
  have aZ : Apart (s p₀) z := m.triple_apart _ _ (by simp [Matrix.mul_add,single_mul_single_of_ne,h₀₁,h₀₂]) (by simp [Matrix.add_mul,single_mul_single_of_ne,h₁₀,h₂₀])
  have aW : Apart (s p₁) (m.triple W) := m.triple_apart _ _ (by rw [hW]; simp [Matrix.mul_add,single_mul_single_of_ne,h₁₀,h₁₂]) (by rw [hW]; simp [Matrix.add_mul,single_mul_single_of_ne,h₀₁,h₂₁])
  have f₀ := fe _ _ k₀W
  have f₂ := fe _ _ k₂W
  have g₂ := fe _ _ k₂Z
  have g₀ := fe _ _ k₀Y
  have hZY : Z*Y+Y*Z = W := add_comm _ _
  exact mixed_three cY cZ aY aZ aW iy iz (m.triple_pair Y Z) f₀.2.2.1 f₀.2.2.2 f₂.2.2.1 f₂.2.2.2 (m.triple_eh Y Z) (m.triple_fh Y Z)
    ((m.triple_eh Z Y).trans (by rw [hZY])) ((m.triple_fh Z Y).trans (by rw [hZY])) g₂.1 g₂.2.1 g₀.1 g₀.2.1

end Kpz.Hubbard
