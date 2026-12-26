import Kpz.YangianCorrected.RotorObserve

/-!
# Regular tests and the entries of a join

A pairing on the registers and a window is a sum over the entries of the
window. The tests that commute well with the rotor form a vector space, and
the entries of a join are regular, with a small difference from one.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Probe
variable {K : ℝ} {h : ℕ} {x : Probe K h} {b : Bool} {Q Q' : Mat x.α} {q q' : ℝ}

theorem Test.zero : x.Test b (0 : Mat x.α) 0 := by
  have h : normalizedHS (0 : Mat x.α) = 0 := by rw [← zero_smul ℂ (0 : Mat x.α),hs_smul,norm_zero,zero_mul]
  refine Test.of_drift h.le ((Rotor.drift_trivial _ _).trans ?_)
  rw [h]
  simp

theorem Test.mono (h : x.Test b Q q) (hq : q ≤ q') : x.Test b Q q' :=
  ⟨h.size.trans hq,fun i j k l => (h.regular i j k l).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (x.pos.le.trans (x.le_slope b))) (by norm_num))⟩

theorem Test.add (h : x.Test b Q q) (h' : x.Test b Q' q') : x.Test b (Q+Q') (q+q') := by
  refine ⟨(normalizedHS_add_le _ _).trans (add_le_add h.size h'.size),?_⟩
  intro i j k l
  rw [lie_add]
  exact (normalizedHS_add_le _ _).trans
    ((add_le_add (h.regular i j k l) (h'.regular i j k l)).trans_eq (by ring))

end Probe

section Blocks
variable {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]

theorem blocks_ntr (M : PairM α ω) : ntr M = (Fintype.card ω:ℂ)⁻¹*∑ x, ntr (blocks M x x) := by
  have h : trace M = ∑ x, trace (blocks M x x) := by
    rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  simp only [ntr]
  rw [h,Fintype.card_prod,Nat.cast_mul,mul_inv,← Finset.mul_sum]
  ring

/-- A pairing on the registers and the window, entry by entry. -/
theorem blocks_pairing (M Q : PairM α ω) :
    ntr (M*Q) = (Fintype.card ω:ℂ)⁻¹*∑ x, ∑ y, ntr (blocks M x y*blocks Q y x) := by
  rw [blocks_ntr,map_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  simp only [ntr,Matrix.trace_sum,Finset.mul_sum]

end Blocks

namespace StringAtlas
open Probe
variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Fintype ω₂] [DecidableEq ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K : ℝ} {h : ℕ} {I : Type*} {P : I → Probe K h}

theorem class_sub_one {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) {ν : Type}
    [Fintype ν] [DecidableEq ν] {Z : Matrix ν ν A} (h : Z.map f = 1) (x y : ν) : f ((Z-1) x y) = 0 := by
  have h₁ := congrFun (congrFun h x) y
  rw [Matrix.map_apply] at h₁
  rw [Matrix.sub_apply,map_sub,h₁,Matrix.one_apply,Matrix.one_apply]
  split_ifs
  · rw [map_one,sub_self]
  · rw [map_zero,sub_self]

theorem joint_unit {α : Type} [Fintype α] [DecidableEq α] {U : PairM α (ω₁ × ω₂)} {V : PairM α ω₁} {R : PairM α ω₂}
    (uU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (uV : V*Vᴴ = 1 ∧ Vᴴ*V = 1) (uR : R*Rᴴ = 1 ∧ Rᴴ*R = 1) :
    joint U V R*(joint U V R)ᴴ = 1 ∧ (joint U V R)ᴴ*joint U V R = 1 := by
  have hs {ω ν : Type} [Fintype ω] [DecidableEq ω] [Fintype ν] [DecidableEq ν]
      (ψ : Mat ω →⋆ₐ[ℂ] Mat ν) {X : PairM α ω} (h₁ : X*Xᴴ = 1) (h₂ : Xᴴ*X = 1) :
      amplify α ψ X*(amplify α ψ X)ᴴ = 1 ∧ (amplify α ψ X)ᴴ*amplify α ψ X = 1 := by
    have e : (amplify α ψ X)ᴴ = amplify α ψ Xᴴ := (map_star (amplify α ψ) X).symm
    rw [e,← map_mul,← map_mul,h₁,h₂,map_one]
    exact ⟨rfl,rfl⟩
  have h₁ := hs (auxStar ω₁ ω₂) uV.1 uV.2
  have h₂ := hs (siteStar ω₁ ω₂) uR.1 uR.2
  rw [joint]
  generalize amplify α (auxStar ω₁ ω₂) V = V' at *
  generalize amplify α (siteStar ω₁ ω₂) R = R' at *
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose]
  constructor
  · calc R'ᴴ*U*V'ᴴ*(V'*(Uᴴ*R')) = R'ᴴ*(U*(V'ᴴ*V')*Uᴴ)*R' := by noncomm_ring
      _ = 1 := by rw [h₁.2,Matrix.mul_one,uU.1,Matrix.mul_one,h₂.2]
  · calc V'*(Uᴴ*R')*(R'ᴴ*U*V'ᴴ) = V'*(Uᴴ*(R'*R'ᴴ)*U)*V'ᴴ := by noncomm_ring
      _ = 1 := by rw [h₂.1,Matrix.mul_one,uU.2,Matrix.mul_one,h₁.1]

/-- The entries of the join and of its adjoint are regular, and those of its difference from one are small. -/
theorem join_small {C : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {U : ∀ t, PairM (P t).α (ω₁ × ω₂)}
    {V : ∀ t, PairM (P t).α ω₁} {R : ∀ t, PairM (P t).α ω₂}
    (hU : ∀ t, W.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (U t))
    (hV : ∀ t, W₁.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (V t))
    (hR : ∀ t, W₂.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (R t)) (uU : ∀ t, U t*(U t)ᴴ = 1 ∧ (U t)ᴴ*U t = 1)
    (uV : ∀ t, V t*(V t)ᴴ = 1 ∧ (V t)ᴴ*V t = 1) (uR : ∀ t, R t*(R t)ᴴ = 1 ∧ (R t)ᴴ*R t = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t x y, (P t).Tame c (blocks (joint (U t) (V t) (R t))ᴴ x y) ∧
      ∀ b, (P t).Small b c (blocks (joint (U t) (V t) (R t)-1) x y) := by
  obtain ⟨Z,hZ,cZ⟩ := join_class hC hK hU hV hR uV uR
  obtain ⟨Z',hZ',-,-⟩ := hZ.inverse (fun t => (joint_unit (uU t) (uV t) (uR t)).1)
    (fun t => (joint_unit (uU t) (uV t) (uR t)).2)
  choose c hc hs using fun b x y => small_of_reduce P b (class_sub_one (reduce P b) (cZ b) x y)
  choose e he using fun x y => (Z' x y).2
  have he₀ (t : I) (x y) : 0 ≤ e x y := (he x y t).nonneg
  by_cases hI : IsEmpty I
  · exact ⟨0,le_rfl,fun t => hI.elim t⟩
  obtain ⟨t₀⟩ := not_isEmpty_iff.mp hI
  let D := ∑ x, ∑ y, (e x y+∑ b, c b x y)
  have hn (x y) : 0 ≤ e x y+∑ b, c b x y := add_nonneg (he₀ t₀ x y) (Finset.sum_nonneg fun b _ => (hc b x y).le)
  have hD (x y) : e x y+∑ b, c b x y ≤ D :=
    (Finset.single_le_sum (f:=fun y => e x y+∑ b, c b x y) (fun y _ => hn x y) (mem_univ y)).trans
      (Finset.single_le_sum (f:=fun x => ∑ y, (e x y+∑ b, c b x y))
        (fun x _ => Finset.sum_nonneg fun y _ => hn x y) (mem_univ x))
  refine ⟨D,Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn x y,fun t x y => ⟨?_,fun b => ?_⟩⟩
  · rw [← hZ'.entry]
    exact (he x y t).mono ((le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => (hc b x y).le)).trans (hD x y))
  · have h₁ : blocks (joint (U t) (V t) (R t)-1) x y = ((Z-1) x y).1 t := by
      have h₂ : (1 : Matrix (ω₁ × ω₂) (ω₁ × ω₂) (tame P)).map (member P t) = 1 := (Represents.one (P:=P) t).trans (map_one _)
      rw [map_sub,map_one,← hZ t,← h₂]
      rfl
    rw [h₁]
    refine (hs b x y t).mono (le_trans ?_ (hD x y))
    exact (Finset.single_le_sum (f:=fun b => c b x y) (fun b _ => (hc b x y).le) (mem_univ b)).trans
      (le_add_of_nonneg_left (he₀ t₀ x y))

end StringAtlas
end Kpz.Yangian.Corrected
