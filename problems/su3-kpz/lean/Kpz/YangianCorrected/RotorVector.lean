import Kpz.YangianCorrected.RotorObserve
import Kpz.YangianCorrected.RotorCommute
import Kpz.ThermalRegister.TracePair

/-!
# The rotation of a vector of window operators

Four window operators form a two by two matrix. If this matrix commutes with the total spin of the doublet and the window, then a window matrix that follows
a rotor rotates the four operators with the entries of the rotor, up to an error of the size of its rate. The currents of the components of the spin have
this form. A second bound concerns an operator on the registers. Its commutator with the window matrix is small if its commutators with
the entries of the rotor are small.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings Probe
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)}

/-- A two by two matrix of window operators as one operator on the doublet and the window. -/
def couple (X : Block (Mat ω)) : Mat (Fin 2 × ω) := Matrix.of fun a b => X a.1 b.1 a.2 b.2

/-- Four window operators that commute with the total spin of the doublet and the window. -/
def Scalar (S : Triple (Mat ω)) (X : Block (Mat ω)) : Prop := ∀ a, Commute (Spin.pairSpin Fundamental.T S a) (couple X)

theorem Turn.act_doublet {Q : Type*} [Ring Q] [Algebra ℂ Q] (t : Turn Q) : t.act Pointer.doublet = t.r := by
  rw [Turn.act,Pointer.doublet_action]
  rfl

/-- The entries of the rotation of a window commute with the rotation of the doublet. -/
theorem Turn.act_commute {Q : Type*} [Ring Q] [Algebra ℂ Q] (t : Turn Q) (A : Spin.Atlas S) (x y : ω) (i j : Fin 2) :
    Commute (t.act A x y) (t.r i j) :=
  congrArg t.entries.val (mul_comm (A.action t.matrix x y) (t.matrix i j))

/-- A rotation of the window is also a rotation of a scalar combination. -/
theorem Scalar.turn {X : Block (Mat ω)} (h : Scalar S X) {Q : Type*} [Ring Q] [Algebra ℂ Q] (t : Turn Q) (A : Spin.Atlas S) (i l : Fin 2) (x y : ω) :
    ∑ k, ∑ z, X i k x z•(t.r k l*t.act A z y) = ∑ k, ∑ z, X k l z y•(t.r i k*t.act A x z) := by
  have h₁ := t.natural (Pointer.doublet.pair A) (Pointer.doublet.pair A) h
  rw [act_parts t Pointer.doublet A,t.act_doublet] at h₁
  have h₂ := congrFun (congrFun h₁ (i,x)) (l,y)
  rw [constant_mul,mul_constant,Fintype.sum_prod_type,Fintype.sum_prod_type] at h₂
  simp only [parts_mul] at h₂
  refine Eq.trans ?_ (h₂.trans ?_)
  · refine sum_congr rfl fun k _ => sum_congr rfl fun z _ => ?_
    rw [(t.act_commute A z y k l).eq]
    rfl
  · refine sum_congr rfl fun k _ => sum_congr rfl fun z _ => ?_
    rw [(t.act_commute A x z i k).eq]
    rfl

/-- The two orders of the rotation and the window operators have the same class. -/
theorem Scalar.class_zero {X : Block (Mat ω)} (h : Scalar S X) {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) (t : Turn Q)
    (B : Spin.Atlas S) {Y : Matrix ω ω A} {G : Block A} (hG : ∀ i j, f (G i j) = t.r i j) (hY : ∀ x y, f (Y x y) = t.act B x y) (i l : Fin 2) (x y : ω) :
    f (∑ k, ∑ z, X i k x z•(G k l*Y z y)-∑ k, ∑ z, X k l z y•(G i k*Y x z)) = 0 ∧
    f (∑ k, ∑ z, X i k x z•(Y z y*G k l)-∑ k, ∑ z, X k l z y•(Y x z*G i k)) = 0 := by
  constructor
  · simp only [map_sub,map_sum,map_smul,map_mul,hG,hY]
    rw [h.turn t B i l x y,sub_self]
  · simp only [map_sub,map_sum,map_smul,map_mul,hG,hY,(t.act_commute B _ _ _ _).eq]
    rw [h.turn t B i l x y,sub_self]

section Entries
variable {α : Type} [Fintype α] [DecidableEq α]

theorem blocks_aux (F : Mat α) : blocks (auxHom α ω F) = Matrix.diagonal fun _ => F := by
  ext x y a b
  change (F ⊗ₖ (1 : Mat ω)) (a,x) (b,y) = _
  rw [kronecker_apply,Matrix.one_apply,Matrix.diagonal_apply]
  split_ifs <;> simp

theorem blocks_left (F : Mat α) (X : Mat ω) (U : PairM α ω) (x y : ω) :
    blocks (auxHom α ω F*(siteHom α ω X*U)) x y = ∑ z, X x z•(F*blocks U z y) := by
  rw [map_mul,map_mul,blocks_aux,blocks_site,Matrix.diagonal_mul,constant_mul,mul_sum]
  exact sum_congr rfl fun z _ => mul_smul_comm _ _ _

theorem blocks_middle (F : Mat α) (X : Mat ω) (U : PairM α ω) (x y : ω) :
    blocks (auxHom α ω F*(U*siteHom α ω X)) x y = ∑ z, X z y•(F*blocks U x z) := by
  rw [map_mul,map_mul,blocks_aux,blocks_site,Matrix.diagonal_mul,mul_constant,mul_sum]
  exact sum_congr rfl fun z _ => mul_smul_comm _ _ _

theorem blocks_left' (F : Mat α) (X : Mat ω) (U : PairM α ω) (x y : ω) :
    blocks (siteHom α ω X*U*auxHom α ω F) x y = ∑ z, X x z•(blocks U z y*F) := by
  rw [map_mul,map_mul,blocks_aux,blocks_site,Matrix.mul_diagonal,constant_mul,sum_mul]
  exact sum_congr rfl fun z _ => smul_mul_assoc _ _ _

theorem blocks_middle' (F : Mat α) (X : Mat ω) (U : PairM α ω) (x y : ω) :
    blocks (U*siteHom α ω X*auxHom α ω F) x y = ∑ z, X z y•(blocks U x z*F) := by
  rw [map_mul,map_mul,blocks_aux,blocks_site,Matrix.mul_diagonal,mul_constant,sum_mul]
  exact sum_congr rfl fun z _ => smul_mul_assoc _ _ _

/-- The entries of the two differences, computed from families with the given members. -/
theorem blocks_family {A : Type*} [Ring A] [Algebra ℂ A] (f : A →ₐ[ℂ] Mat α) {Y : Matrix ω ω A} {G : Block A} {g : Block (Mat α)} {U : PairM α ω}
    (hG : ∀ i j, f (G i j) = g i j) (hY : ∀ x y, f (Y x y) = blocks U x y) (X : Block (Mat ω)) (i l : Fin 2) (x y : ω) :
    blocks (∑ k, auxHom α ω (g k l)*(siteHom α ω (X i k)*U)-∑ k, auxHom α ω (g i k)*(U*siteHom α ω (X k l))) x y =
      f (∑ k, ∑ z, X i k x z•(G k l*Y z y)-∑ k, ∑ z, X k l z y•(G i k*Y x z)) ∧
    blocks (∑ k, siteHom α ω (X i k)*U*auxHom α ω (g k l)-∑ k, U*siteHom α ω (X k l)*auxHom α ω (g i k)) x y =
      f (∑ k, ∑ z, X i k x z•(Y z y*G k l)-∑ k, ∑ z, X k l z y•(Y x z*G i k)) := by
  constructor
  · rw [map_sub blocks,map_sum blocks,map_sum blocks,Matrix.sub_apply,Matrix.sum_apply,Matrix.sum_apply]
    simp only [blocks_left,blocks_middle,map_sub,map_sum,map_smul,map_mul,hG,hY]
  · rw [map_sub blocks,map_sum blocks,map_sum blocks,Matrix.sub_apply,Matrix.sum_apply,Matrix.sum_apply]
    simp only [blocks_left',blocks_middle',map_sub,map_sum,map_smul,map_mul,hG,hY]

/-- Bounds for the entries give a bound for an operator. -/
theorem blocks_bound {M : PairM α ω} {c : ω → ω → ℝ} {r A : ℝ} (h : ∀ x y, ‖blocks M x y‖ ≤ c x y*r) (hA : ∑ x, ∑ y, c x y ≤ A) (hr : 0 ≤ r) : ‖M‖ ≤ A*r := by
  refine (norm_blocks M).trans ((sum_le_sum fun x _ => sum_le_sum fun y _ => h x y).trans ?_)
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right hA hr

end Entries

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {K δ : ℝ} (G : Rotor α K δ)

theorem _root_.Kpz.Yangian.Corrected.flatten_injective {α : Type} [Fintype α] [DecidableEq α] : Function.Injective (flatten : Block (Mat α) → PairM α (Fin 2)) := fun X Y h => by
  ext i j a b
  exact congrFun (congrFun h (a,i)) (b,j)

theorem entries_left (m k : Fin 2) : ∑ i, (G.at' 0 i m)ᴴ*G.at' 0 i k = if m = k then 1 else 0 := by
  have h : (G.at' 0)ᴴ*G.at' 0 = 1 := flatten_injective (by rw [map_mul,flatten_adjoint,at_zero,G.unit,map_one])
  have := congrFun (congrFun h m) k
  rwa [Matrix.mul_apply,Matrix.one_apply] at this

theorem entries_right (k m : Fin 2) : ∑ l, G.at' 0 k l*(G.at' 0 m l)ᴴ = if k = m then 1 else 0 := by
  have h : G.at' 0*(G.at' 0)ᴴ = 1 := flatten_injective (by rw [map_mul,flatten_adjoint,G.unit_right,map_one])
  have := congrFun (congrFun h k) m
  rwa [Matrix.mul_apply,Matrix.one_apply] at this

/-- The matrix of the rotation of four operators. -/
def wheel (m l i k : Fin 2) : Mat α := (G.at' 0 i m)ᴴ*G.at' 0 k l

/-- The matrix of the inverse rotation of four operators. -/
def wheel' (i m k l : Fin 2) : Mat α := G.at' 0 i k*(G.at' 0 m l)ᴴ

theorem wheel_norm (m l i k : Fin 2) : ‖G.wheel m l i k‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (G.entry_norm _ _)).trans ?_)
  rw [l2_opNorm_conjTranspose]
  exact G.entry_norm _ _

theorem wheel'_norm (m l i k : Fin 2) : ‖G.wheel' m l i k‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (G.entry_norm _ _)).trans ?_)
  rw [l2_opNorm_conjTranspose]
  exact G.entry_norm _ _

end Rotor

section Contract
variable {α : Type} [Fintype α] [DecidableEq α] {U : PairM α ω} {g : Block (Mat α)}

theorem contract_left (hU : U*Uᴴ = 1) (hg : ∀ m k, ∑ i, (g i m)ᴴ*g i k = if m = k then 1 else 0) (X : Block (Mat ω)) (m l : Fin 2) :
    turnBy U (siteHom α ω (X m l))-∑ i, ∑ k, auxHom α ω ((g i m)ᴴ*g k l)*siteHom α ω (X i k) =
      -∑ i, auxHom α ω (g i m)ᴴ*(∑ k, auxHom α ω (g k l)*(siteHom α ω (X i k)*U)-∑ k, auxHom α ω (g i k)*(U*siteHom α ω (X k l)))*Uᴴ := by
  have h₁ : ∑ i, ∑ k, auxHom α ω (g i m)ᴴ*(auxHom α ω (g i k)*(U*siteHom α ω (X k l)))*Uᴴ = turnBy U (siteHom α ω (X m l)) := by
    rw [sum_comm]
    have h₂ (k : Fin 2) : ∑ i, auxHom α ω (g i m)ᴴ*(auxHom α ω (g i k)*(U*siteHom α ω (X k l)))*Uᴴ =
        auxHom α ω (if m = k then 1 else 0)*turnBy U (siteHom α ω (X k l)) := by
      rw [← hg,map_sum,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul,turnBy]
      simp only [Matrix.mul_assoc]
    simp only [h₂]
    rw [sum_eq_single m]
    · rw [ite_eq_left rfl,map_one,Matrix.one_mul]
    · intro k _ hk
      rw [ite_eq_right (Ne.symm hk),map_zero,Matrix.zero_mul]
    · exact fun h => absurd (mem_univ m) h
  have h₂ : ∑ i, ∑ k, auxHom α ω (g i m)ᴴ*(auxHom α ω (g k l)*(siteHom α ω (X i k)*U))*Uᴴ = ∑ i, ∑ k, auxHom α ω ((g i m)ᴴ*g k l)*siteHom α ω (X i k) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [map_mul]
    simp only [Matrix.mul_assoc]
    rw [hU,Matrix.mul_one]
  rw [← h₁,← h₂]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]
  abel

theorem contract_right (hU : Uᴴ*U = 1) (hg : ∀ k m, ∑ l, g k l*(g m l)ᴴ = if k = m then 1 else 0) (X : Block (Mat ω)) (i m : Fin 2) :
    turnBy Uᴴ (siteHom α ω (X i m))-∑ k, ∑ l, siteHom α ω (X k l)*auxHom α ω (g i k*(g m l)ᴴ) =
      ∑ l, Uᴴ*(∑ k, siteHom α ω (X i k)*U*auxHom α ω (g k l)-∑ k, U*siteHom α ω (X k l)*auxHom α ω (g i k))*auxHom α ω (g m l)ᴴ := by
  have h₁ : ∑ l, ∑ k, Uᴴ*(siteHom α ω (X i k)*U*auxHom α ω (g k l))*auxHom α ω (g m l)ᴴ = turnBy Uᴴ (siteHom α ω (X i m)) := by
    rw [sum_comm]
    have h₂ (k : Fin 2) : ∑ l, Uᴴ*(siteHom α ω (X i k)*U*auxHom α ω (g k l))*auxHom α ω (g m l)ᴴ =
        turnBy Uᴴ (siteHom α ω (X i k))*auxHom α ω (if k = m then 1 else 0) := by
      rw [← hg,map_sum,mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [map_mul,turnBy,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    simp only [h₂]
    rw [sum_eq_single m]
    · rw [ite_eq_left rfl,map_one,Matrix.mul_one]
    · intro k _ hk
      rw [ite_eq_right hk,map_zero,Matrix.mul_zero]
    · exact fun h => absurd (mem_univ m) h
  have h₂ : ∑ l, ∑ k, Uᴴ*(U*siteHom α ω (X k l)*auxHom α ω (g i k))*auxHom α ω (g m l)ᴴ = ∑ k, ∑ l, siteHom α ω (X k l)*auxHom α ω (g i k*(g m l)ᴴ) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [map_mul]
    simp only [← Matrix.mul_assoc]
    rw [hU,Matrix.one_mul]
  rw [← h₁,← h₂]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,sum_sub_distrib]

end Contract

namespace StringAtlas
variable {W : StringAtlas S J} {K : ℝ} {h : ℕ}

/-- The two orders of a rotation and of four window operators agree up to the rate of the rotor. -/
theorem vector_near {C : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {X : Block (Mat ω)} (hX : Scalar S X) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Probe K h) (U : PairM x.α ω),
    W.Follows x.G C (C*(x.δ*x.δ^h)) U → ∀ i l,
      ‖∑ k, auxHom x.α ω (x.G.at' 0 k l)*(siteHom x.α ω (X i k)*U)-∑ k, auxHom x.α ω (x.G.at' 0 i k)*(U*siteHom x.α ω (X k l))‖ ≤ A*x.δ ∧
      ‖∑ k, siteHom x.α ω (X i k)*U*auxHom x.α ω (x.G.at' 0 k l)-∑ k, U*siteHom x.α ω (X k l)*auxHom x.α ω (x.G.at' 0 i k)‖ ≤ A*x.δ := by
  let I := Σ x : Probe K h, {U : PairM x.α ω // W.Follows x.G C (C*(x.δ*x.δ^h)) U}
  let P : I → Probe K h := fun t => t.1
  obtain ⟨Y,hY,cY⟩ := window_class (P:=P) (W:=W) hC hK (U:=fun t => t.2.1) fun t => t.2.2
  let G := field P hK 0
  let Q := turn P true hK
  have hG (i j) : reduce P true (G i j) = Q.r i j := rfl
  have hY' (x y) : reduce P true (Y x y) = Q.act W.atlas x y := congrFun (congrFun (cY true) x) y
  let E (i l : Fin 2) (x y : ω) : tame P := ∑ k, ∑ z, X i k x z•(G k l*Y z y)-∑ k, ∑ z, X k l z y•(G i k*Y x z)
  let E' (i l : Fin 2) (x y : ω) : tame P := ∑ k, ∑ z, X i k x z•(Y z y*G k l)-∑ k, ∑ z, X k l z y•(Y x z*G i k)
  choose c hc hs using fun i l x y => small_of_reduce P true (E:=E i l x y) (hX.class_zero (reduce P true) Q W.atlas hG hY' i l x y).1
  choose c' hc' hs' using fun i l x y => small_of_reduce P true (E:=E' i l x y) (hX.class_zero (reduce P true) Q W.atlas hG hY' i l x y).2
  let A := ∑ i, ∑ l, ∑ x, ∑ y, (c i l x y+c' i l x y)
  have hA (i l) : ∑ x, ∑ y, c i l x y ≤ A ∧ ∑ x, ∑ y, c' i l x y ≤ A := by
    have k₁ : ∑ x, ∑ y, (c i l x y+c' i l x y) ≤ A := by
      have k₂ (i l) : 0 ≤ ∑ x, ∑ y, (c i l x y+c' i l x y) := sum_nonneg fun x _ => sum_nonneg fun y _ => (add_pos (hc i l x y) (hc' i l x y)).le
      exact (single_le_sum (f:=fun l => ∑ x, ∑ y, (c i l x y+c' i l x y)) (fun l _ => k₂ i l) (mem_univ l)).trans
        (single_le_sum (f:=fun i => ∑ l, ∑ x, ∑ y, (c i l x y+c' i l x y)) (fun i _ => sum_nonneg fun l _ => k₂ i l) (mem_univ i))
    constructor
    · exact (sum_le_sum fun x _ => sum_le_sum fun y _ => le_add_of_nonneg_right (hc' i l x y).le).trans k₁
    · exact (sum_le_sum fun x _ => sum_le_sum fun y _ => le_add_of_nonneg_left (hc i l x y).le).trans k₁
  refine ⟨A,sum_nonneg fun i _ => sum_nonneg fun l _ => sum_nonneg fun x _ => sum_nonneg fun y _ => (add_pos (hc i l x y) (hc' i l x y)).le,
    fun x U hU i l => ?_⟩
  let t : I := ⟨x,U,hU⟩
  have hU' (a b) : member P t (Y a b) = blocks U a b := congrFun (congrFun (hY t) a) b
  have hG' (i j) : member P t (G i j) = x.G.at' 0 i j := rfl
  have he (a b) := blocks_family (member P t) hG' hU' X i l a b
  constructor
  · refine blocks_bound (fun a b => ?_) (hA i l).1 x.pos.le
    rw [(he a b).1]
    exact (hs i l a b t).norm
  · refine blocks_bound (fun a b => ?_) (hA i l).2 x.pos.le
    rw [(he a b).2]
    exact (hs' i l a b t).norm

/-- A window matrix that follows a rotor rotates four operators with the entries of the rotor. -/
theorem vector_turn {C : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {X : Block (Mat ω)} (hX : Scalar S X) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Probe K h) (U : PairM x.α ω),
    W.Follows x.G C (C*(x.δ*x.δ^h)) U → U*Uᴴ = 1 ∧ Uᴴ*U = 1 → ∀ m l,
      ‖turnBy U (siteHom x.α ω (X m l))-∑ i, ∑ k, auxHom x.α ω (x.G.wheel m l i k)*siteHom x.α ω (X i k)‖ ≤ A*x.δ ∧
      ‖turnBy Uᴴ (siteHom x.α ω (X m l))-∑ i, ∑ k, siteHom x.α ω (X i k)*auxHom x.α ω (x.G.wheel' m l i k)‖ ≤ A*x.δ := by
  obtain ⟨A,hA,H⟩ := vector_near (W:=W) (h:=h) hC hK hX
  refine ⟨2*A,by positivity,fun x U hU hu m l => ?_⟩
  have hu₁ : ‖U‖ ≤ 1 := Rotor.norm_of_unit hu.2
  have hu₂ : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hδ := x.pos
  have hg (i j) : ‖auxHom x.α ω (x.G.at' 0 i j)ᴴ‖ ≤ 1 := by
    refine (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar x.α ω) _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact x.G.entry_norm i j
  have hp {a b c : PairM x.α ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ A*x.δ) (hc : ‖c‖ ≤ 1) : ‖a*b*c‖ ≤ A*x.δ := by
    refine (norm_mul_le _ _).trans ?_
    have k₁ : ‖a*b‖ ≤ A*x.δ := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans k₁
  constructor
  · rw [show (∑ i, ∑ k, auxHom x.α ω (x.G.wheel m l i k)*siteHom x.α ω (X i k)) = ∑ i, ∑ k, auxHom x.α ω ((x.G.at' 0 i m)ᴴ*x.G.at' 0 k l)*siteHom x.α ω (X i k) from rfl,
      contract_left hu.1 x.G.entries_left X m l,norm_neg]
    refine (norm_sum_le_of_le _ fun i _ => hp (hg i m) (H x U hU i l).1 hu₂).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin]
    ring
  · rw [show (∑ i, ∑ k, siteHom x.α ω (X i k)*auxHom x.α ω (x.G.wheel' m l i k)) = ∑ k, ∑ i, siteHom x.α ω (X k i)*auxHom x.α ω (x.G.at' 0 m k*(x.G.at' 0 l i)ᴴ) from rfl,
      contract_right hu.2 x.G.entries_right X m l]
    refine (norm_sum_le_of_le _ fun i _ => hp hu₂ (H x U hU m i).2 (hg l i)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin]
    ring

/-- An operator on the registers that almost commutes with the rotor almost commutes with the window matrices. -/
theorem register_commute {C : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Probe K h) (U : PairM x.α ω), W.Follows x.G C (C*(x.δ*x.δ^h)) U →
    normalizedHS ⁅U,auxHom x.α ω x.F⁆ ≤ A*x.load := by
  let I := Σ x : Probe K h, {U : PairM x.α ω // W.Follows x.G C (C*(x.δ*x.δ^h)) U}
  let P : I → Probe K h := fun t => t.1
  obtain ⟨Y,hY,-⟩ := window_class (P:=P) (W:=W) hC hK (U:=fun t => t.2.1) fun t => t.2.2
  choose c hc using fun x y => (Y x y).2
  refine ⟨∑ x, ∑ y, |c x y|,by positivity,fun x U hU => ?_⟩
  let t : I := ⟨x,U,hU⟩
  have hx := x.load_nonneg
  rcases isEmpty_or_nonempty ω with hω | hω
  · have k₁ : normalizedHS ⁅U,auxHom x.α ω x.F⁆ = 0 := by
      rw [show ⁅U,auxHom x.α ω x.F⁆ = 0 from Matrix.ext fun a _ => (hω.false a.2).elim]
      simp [normalizedHS,hn]
    rw [k₁]
    positivity
  · refine (hs_blocks _).trans ?_
    simp only [sum_mul]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [blocks_lie]
    have k₁ : (Y a b).1 t = blocks U a b := congrFun (congrFun (hY t) a) b
    have k₂ := (hc a b t).load
    rw [k₁] at k₂
    exact k₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx)

end StringAtlas
end Kpz.Yangian.Corrected
