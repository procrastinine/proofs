import Kpz.YangianCorrected.RotorClass

/-!
# The join of two windows

The matrix of a window differs from the product of the matrices of its two
parts by a unitary at the cut. Up to small operators this unitary is one,
because the action of a rotation on the window is the product of the actions
on the two parts.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Probe
variable {K : ℝ} {h : ℕ} {I : Type*} {P : I → Probe K h} {ω : Type} [Fintype ω] [DecidableEq ω]

theorem sum_hs {α : Type} {E : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (s : Finset E) (f : E → Mat α) :
    normalizedHS (∑ e ∈ s, f e) ≤ ∑ e ∈ s, normalizedHS (f e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,← zero_smul ℂ (0 : Mat α),hs_smul,norm_zero,zero_mul]
  | insert e s he ih =>
    rw [Finset.sum_insert he,Finset.sum_insert he]
    exact (normalizedHS_add_le _ _).trans (add_le_add le_rfl ih)

/-- A family of window matrices with entries in the algebra of regular families. -/
def Represents (Y : Matrix ω ω (tame P)) (U : ∀ t, PairM (P t).α ω) : Prop :=
  ∀ t, Y.map (member P t) = blocks (U t)

theorem Represents.mul {Y Y' : Matrix ω ω (tame P)} {U U' : ∀ t, PairM (P t).α ω} (h : Represents Y U)
    (h' : Represents Y' U') : Represents (Y*Y') fun t => U t*U' t := fun t => by
  rw [Matrix.map_mul,h t,h' t,map_mul]

theorem Represents.one : Represents (1 : Matrix ω ω (tame P)) fun _ => 1 := fun t => by
  rw [map_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem Represents.entry {Y : Matrix ω ω (tame P)} {U : ∀ t, PairM (P t).α ω} (h : Represents Y U) (t : I) (x y : ω) :
    (Y x y).1 t = blocks (U t) x y := congrFun (congrFun (h t) x) y

/-- Equal families have equal representing matrices. -/
theorem Represents.unique {Y Y' : Matrix ω ω (tame P)} {U : ∀ t, PairM (P t).α ω} (h : Represents Y U)
    (h' : Represents Y' U) : Y = Y' := by
  ext1 x y
  apply Subtype.ext
  funext t
  rw [h.entry,h'.entry]

/-- The adjoints of a family of unitary matrices. -/
theorem Represents.inverse {Y : Matrix ω ω (tame P)} {U : ∀ t, PairM (P t).α ω} (hY : Represents Y U)
    (hU : ∀ t, U t*(U t)ᴴ = 1) (hU' : ∀ t, (U t)ᴴ*U t = 1) :
    ∃ Y' : Matrix ω ω (tame P), Represents Y' (fun t => (U t)ᴴ) ∧ Y'*Y = 1 ∧ Y*Y' = 1 := by
  choose C hC using fun x y => (Y x y).2
  let D := ∑ x, ∑ y, C x y
  have hD (x y : ω) (t : I) : (P t).Tame D (blocks (U t) x y) := by
    rw [← hY.entry]
    refine (hC x y t).mono ?_
    have h₁ (x y) : 0 ≤ C x y := (hC x y t).nonneg
    exact (Finset.single_le_sum (f:=fun y => C x y) (fun y _ => h₁ x y) (mem_univ y)).trans
      (Finset.single_le_sum (f:=fun x => ∑ y, C x y) (fun x _ => Finset.sum_nonneg fun y _ => h₁ x y) (mem_univ x))
  have hn (t : I) (x y : ω) : ‖blocks (U t)ᴴ x y‖ ≤ 1 :=
    (blocks_norm _ x y).trans (Rotor.norm_of_unit (by rw [conjTranspose_conjTranspose]; exact hU t))
  have hc (t : I) (Z : Mat (P t).α) (x y : ω) : ⁅blocks (U t)ᴴ x y,Z⁆ =
      -∑ z, ∑ w, blocks (U t)ᴴ x z*⁅blocks (U t) z w,Z⁆*blocks (U t)ᴴ w y := by
    have h₁ : blocks (U t)ᴴ*blocks (U t) = 1 := by rw [← map_mul,hU',map_one]
    have h₂ : blocks (U t)*blocks (U t)ᴴ = 1 := by rw [← map_mul,hU,map_one]
    let L : Matrix ω ω (Mat (P t).α) := Matrix.diagonal fun _ => Z
    have h₃ : blocks (U t)ᴴ*L-L*blocks (U t)ᴴ = -(blocks (U t)ᴴ*(blocks (U t)*L-L*blocks (U t))*blocks (U t)ᴴ) := by
      rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,h₁,Matrix.one_mul,Matrix.mul_assoc _ (L*_),
        Matrix.mul_assoc L,h₂,Matrix.mul_one,neg_sub]
    have h₄ := congrFun (congrFun h₃ x) y
    rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,Matrix.mul_apply] at h₄
    rw [Ring.lie_def,h₄,Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Ring.lie_def]
  let E := (Fintype.card ω:ℝ)*(Fintype.card ω*D)
  have hT (t : I) (x y : ω) : (P t).Tame (1+E) (blocks (U t)ᴴ x y) := by
    have hD₀ : 0 ≤ D := (hD x y t).nonneg
    have hE : 0 ≤ E := by positivity
    have hl := (P t).load_nonneg
    have hδ := (P t).pos
    refine ⟨(hn t x y).trans (by linarith),?_,fun i j => ?_⟩
    · rw [hc]
      have h₁ : normalizedHS (-∑ z, ∑ w, blocks (U t)ᴴ x z*⁅blocks (U t) z w,(P t).F⁆*blocks (U t)ᴴ w y) ≤
          ∑ z : ω, ∑ w : ω, D*(P t).load := by
        rw [← neg_one_smul ℂ,hs_smul,norm_neg,norm_one,one_mul]
        refine (sum_hs _ _).trans (Finset.sum_le_sum fun z _ => (sum_hs _ _).trans (Finset.sum_le_sum fun w _ => ?_))
        have h₂ := hs_mul_right (blocks (U t)ᴴ x z*⁅blocks (U t) z w,(P t).F⁆) (blocks (U t)ᴴ w y)
        have h₃ := hs_mul_left (blocks (U t)ᴴ x z) ⁅blocks (U t) z w,(P t).F⁆
        have h₄ := (hD z w t).load
        have h₅ := normalizedHS_nonneg ⁅blocks (U t) z w,(P t).F⁆
        have h₆ := normalizedHS_nonneg (blocks (U t)ᴴ x z*⁅blocks (U t) z w,(P t).F⁆)
        nlinarith [mul_le_mul_of_nonneg_left (hn t w y) h₆,mul_le_mul_of_nonneg_right (hn t x z) h₅]
      refine h₁.trans ?_
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have : (Fintype.card ω:ℝ)*(Fintype.card ω*(D*(P t).load)) = E*(P t).load := by simp only [E]; ring
      rw [this]
      nlinarith
    · rw [← lie_skew,hc,neg_neg]
      have h₁ : ‖∑ z, ∑ w, blocks (U t)ᴴ x z*⁅blocks (U t) z w,(P t).G.at' 0 i j⁆*blocks (U t)ᴴ w y‖ ≤
          ∑ z : ω, ∑ w : ω, D*(P t).δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_))
        have h₂ := (hD z w t).regular i j
        rw [← lie_skew,norm_neg] at h₂
        calc _ ≤ ‖blocks (U t)ᴴ x z‖*‖⁅blocks (U t) z w,(P t).G.at' 0 i j⁆‖*‖blocks (U t)ᴴ w y‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1*(D*(P t).δ)*1 := by
              gcongr
              · exact hn t x z
              · exact hn t w y
          _ = _ := by ring
      refine h₁.trans ?_
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have : (Fintype.card ω:ℝ)*(Fintype.card ω*(D*(P t).δ)) = E*(P t).δ := by simp only [E]; ring
      rw [this]
      nlinarith
  let Y' : Matrix ω ω (tame P) := Matrix.of fun x y => ⟨fun t => blocks (U t)ᴴ x y,1+E,fun t => hT t x y⟩
  have hY' : Represents Y' fun t => (U t)ᴴ := fun t => rfl
  refine ⟨Y',hY',?_,?_⟩
  · refine Represents.unique (hY'.mul hY) ?_
    have := Represents.one (P:=P) (ω:=ω)
    simpa only [hU'] using this
  · refine Represents.unique (hY.mul hY') ?_
    have := Represents.one (P:=P) (ω:=ω)
    simpa only [hU] using this

end Probe

section Parts
set_option linter.unusedSectionVars false
variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Fintype ω₂] [DecidableEq ω₂]

/-- A matrix on the first part of a window. -/
def onFirst {A : Type*} [Ring A] (Y : Matrix ω₁ ω₁ A) : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A :=
  Matrix.of fun x y => if x.2 = y.2 then Y x.1 y.1 else 0

/-- A matrix on the second part of a window. -/
def onSecond {A : Type*} [Ring A] (Y : Matrix ω₂ ω₂ A) : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A :=
  Matrix.of fun x y => if x.1 = y.1 then Y x.2 y.2 else 0

theorem onFirst_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (Y : Matrix ω₁ ω₁ A) :
    (onFirst Y : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A).map f = onFirst (Y.map f) := by
  ext x y
  simp only [onFirst,Matrix.map_apply,Matrix.of_apply]
  split_ifs
  · rfl
  · exact map_zero f

theorem onSecond_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (Y : Matrix ω₂ ω₂ A) :
    (onSecond Y : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A).map f = onSecond (Y.map f) := by
  ext x y
  simp only [onSecond,Matrix.map_apply,Matrix.of_apply]
  split_ifs
  · rfl
  · exact map_zero f

theorem parts_mul {A : Type*} [Ring A] (Y : Matrix ω₁ ω₁ A) (Z : Matrix ω₂ ω₂ A) (x y : ω₁ × ω₂) :
    (onSecond Z*onFirst Y : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A) x y = Z x.2 y.2*Y x.1 y.1 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (x.1,y.2)]
  · simp [onFirst,onSecond]
  · rintro ⟨a,b⟩ - h
    simp only [onFirst,onSecond,Matrix.of_apply]
    by_cases h₁ : x.1 = a
    · by_cases h₂ : b = y.2
      · exact absurd (by rw [h₁,h₂]) h
      · rw [ite_eq_right h₂,mul_zero]
    · rw [ite_eq_right h₁,zero_mul]
  · exact fun h => absurd (mem_univ _) h

variable {α : Type} [Fintype α] [DecidableEq α]

theorem blocks_first (U : PairM α ω₁) : blocks (amplify α (auxStar ω₁ ω₂) U) = onFirst (blocks U) := by
  ext x y a b
  change auxStar ω₁ ω₂ (Matrix.of fun j k => U (a,j) (b,k)) x y = _
  change ((Matrix.of fun j k => U (a,j) (b,k)) ⊗ₖ (1 : Mat ω₂)) x y = _
  rw [kronecker_apply,Matrix.one_apply]
  simp only [onFirst,Matrix.of_apply]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

theorem blocks_second (U : PairM α ω₂) : blocks (amplify α (siteStar ω₁ ω₂) U) = onSecond (blocks U) := by
  ext x y a b
  change siteStar ω₁ ω₂ (Matrix.of fun j k => U (a,j) (b,k)) x y = _
  change ((1 : Mat ω₁) ⊗ₖ (Matrix.of fun j k => U (a,j) (b,k))) x y = _
  rw [kronecker_apply,Matrix.one_apply]
  simp only [onSecond,Matrix.of_apply]
  split_ifs
  · exact one_mul _
  · exact zero_mul _

variable {S₁ : Triple (Mat ω₁)} {S₂ : Triple (Mat ω₂)}

/-- The action of a rotation on a window is the product of the actions on its parts. -/
theorem act_parts {Q : Type*} [Ring Q] [Algebra ℂ Q] (t : Turn Q) (A₁ : Spin.Atlas S₁) (A₂ : Spin.Atlas S₂)
    (A : Spin.Atlas (Spin.pairSpin S₁ S₂)) : t.act A = onSecond (t.act A₂)*onFirst (t.act A₁) := by
  have h : A.action t.matrix = A₁.action t.matrix ⊗ₖ A₂.action t.matrix :=
    (A.unique (A₁.pair A₂) t.matrix_det).trans (A₁.pair_action A₂)
  ext x y
  rw [parts_mul,Turn.act,h,Matrix.map_apply,kronecker_apply,mul_comm,map_mul]
  rfl

theorem parts_class {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) (t : Turn Q)
    {A₁ : Spin.Atlas S₁} {A₂ : Spin.Atlas S₂} {A₀ : Spin.Atlas (Spin.pairSpin S₁ S₂)}
    {Y : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A} {Y₁ : Matrix ω₁ ω₁ A} {Y₂ : Matrix ω₂ ω₂ A} (h : Y.map f = t.act A₀)
    (h₁ : Y₁.map f = t.act A₁) (h₂ : Y₂.map f = t.act A₂) : Y.map f =
      (onSecond Y₂ : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A).map f*(onFirst Y₁ : Matrix (ω₁ × ω₂) (ω₁ × ω₂) A).map f := by
  have e₁ := onFirst_map (ω₁:=ω₁) (ω₂:=ω₂) f.toRingHom Y₁
  have e₂ := onSecond_map (ω₁:=ω₁) (ω₂:=ω₂) f.toRingHom Y₂
  rw [h,act_parts t A₁ A₂ A₀,← h₁,← h₂]
  exact congrArg₂ (· * ·) e₂.symm e₁.symm

end Parts

namespace StringAtlas
open Probe
variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Fintype ω₂] [DecidableEq ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K : ℝ} {h : ℕ} {I : Type*} {P : I → Probe K h}

/-- The unitary at the cut between the two parts of a window. -/
def joint {α : Type} [Fintype α] [DecidableEq α] (U : PairM α (ω₁ × ω₂)) (V : PairM α ω₁) (R : PairM α ω₂) :
    PairM α (ω₁ × ω₂) := (amplify α (siteStar ω₁ ω₂) R)ᴴ*U*(amplify α (auxStar ω₁ ω₂) V)ᴴ

theorem reduce_join {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) {ν : Type} [Fintype ν]
    [DecidableEq ν] {Y X₁ X₂ X₁' X₂' : Matrix ν ν A} (h : Y.map f = X₂.map f*X₁.map f) (h₂ : X₂'*X₂ = 1)
    (h₁ : X₁*X₁' = 1) : (X₂'*Y*X₁').map f = 1 := by
  have e : (1 : Matrix ν ν A).map f = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul,Matrix.map_mul,h,← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul,← Matrix.mul_assoc X₂',h₂,
    Matrix.one_mul,h₁,e]

/-- Up to small operators the join of the two parts is one. -/
theorem join_class {C : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {U : ∀ t, PairM (P t).α (ω₁ × ω₂)}
    {V : ∀ t, PairM (P t).α ω₁} {R : ∀ t, PairM (P t).α ω₂}
    (hU : ∀ t, W.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (U t))
    (hV : ∀ t, W₁.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (V t))
    (hR : ∀ t, W₂.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (R t))
    (uV : ∀ t, V t*(V t)ᴴ = 1 ∧ (V t)ᴴ*V t = 1) (uR : ∀ t, R t*(R t)ᴴ = 1 ∧ (R t)ᴴ*R t = 1) :
    ∃ Z : Matrix (ω₁ × ω₂) (ω₁ × ω₂) (tame P), Represents Z (fun t => joint (U t) (V t) (R t)) ∧
      ∀ b, Z.map (reduce P b) = 1 := by
  obtain ⟨Y,hY,cY⟩ := window_class hC hK hU
  obtain ⟨Y₁,hY₁,cY₁⟩ := window_class hC hK hV
  obtain ⟨Y₂,hY₂,cY₂⟩ := window_class hC hK hR
  have r₁ : Represents (P:=P) (onFirst Y₁ : Matrix (ω₁ × ω₂) (ω₁ × ω₂) (tame P))
      (fun t => amplify (P t).α (auxStar ω₁ ω₂) (V t)) := fun t => by
    rw [blocks_first,← hY₁ t]
    exact onFirst_map (member P t).toRingHom Y₁
  have r₂ : Represents (P:=P) (onSecond Y₂ : Matrix (ω₁ × ω₂) (ω₁ × ω₂) (tame P))
      (fun t => amplify (P t).α (siteStar ω₁ ω₂) (R t)) := fun t => by
    rw [blocks_second,← hY₂ t]
    exact onSecond_map (member P t).toRingHom Y₂
  have hs {α ω ν : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω] [Fintype ν] [DecidableEq ν]
      (ψ : Mat ω →⋆ₐ[ℂ] Mat ν) {X : PairM α ω} (h₁ : X*Xᴴ = 1) (h₂ : Xᴴ*X = 1) :
      amplify α ψ X*(amplify α ψ X)ᴴ = 1 ∧ (amplify α ψ X)ᴴ*amplify α ψ X = 1 := by
    have e : (amplify α ψ X)ᴴ = amplify α ψ Xᴴ := (map_star (amplify α ψ) X).symm
    rw [e,← map_mul,← map_mul,h₁,h₂,map_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨Y₁',h₁',-,l₁⟩ := r₁.inverse (fun t => (hs _ (uV t).1 (uV t).2).1) (fun t => (hs _ (uV t).1 (uV t).2).2)
  obtain ⟨Y₂',h₂',l₂,-⟩ := r₂.inverse (fun t => (hs _ (uR t).1 (uR t).2).1) (fun t => (hs _ (uR t).1 (uR t).2).2)
  refine ⟨Y₂'*Y*Y₁',(h₂'.mul hY).mul h₁',fun b => ?_⟩
  refine reduce_join (reduce P b) ?_ l₂ l₁
  exact parts_class (reduce P b) (turn P b hK) (cY b) (cY₁ b) (cY₂ b)

end StringAtlas
end Kpz.Yangian.Corrected
