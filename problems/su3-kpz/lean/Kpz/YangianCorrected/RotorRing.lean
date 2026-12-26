import Kpz.YangianCorrected.RotorReverse
import Kpz.YangianCorrected.JointSolution
import Kpz.YangianCorrected.ReversedSeries
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Identities up to small operators

Families of regular operators form an algebra, in which the families of
small operators are a two-sided ideal. In the quotient the entries of the
rotor commute. They do not depend on the rapidity, and the determinant is
one. In this way an identity between functions on the group of rotations
gives an estimate for the operators.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Fundamental
variable {A : Type*} [Ring A]

/-- Crossing and interpolation leave a single matrix of determinant one. -/
theorem constant_of_crossing [Algebra ℂ A] {g : ℂ → Block A}
    (hc : ∀ w i j k l, Commute (g w i j) (g 0 k l))
    (hs : ∀ w, sharp (g (w-Complex.I)) * g w = 1) (hr : g 0 * sharp (g (-Complex.I)) = 1)
    (hi : ∀ w, ∃ (n : ℕ) (c : ℕ → ℂ), ∑ k ∈ range n, c k = 1 ∧
      g w = ∑ k ∈ range n, c k • g (node (2*k))) :
    (∀ w, g w = g 0) ∧ sharp (g 0) * g 0 = 1 ∧ g 0 * sharp (g 0) = 1 := by
  have h₀ : sharp (g (-Complex.I)) * g 0 = 1 := by simpa using hs 0
  have h₁ : sharp (g 0) * g (-Complex.I) = 1 := by
    have h := congrArg sharp h₀
    rwa [sharp_product (fun i j k l => Commute.eq ?_),sharp_sharp,sharp_one] at h
    have hh (i j) := hc (-Complex.I) i j k l
    rw [sharp_apply]
    fin_cases i <;> fin_cases j <;> simp [hh]
  have h₂ : g (-Complex.I) * sharp (g 0) = 1 := by
    have h := congrArg sharp hr
    rwa [sharp_product (fun i j k l => Commute.eq ?_),sharp_sharp,sharp_one] at h
    have hh (k l) := (hc (-Complex.I) k l i j).symm
    rw [sharp_apply]
    fin_cases k <;> fin_cases l <;> simp [hh]
  have hn (k : ℕ) : g (node (2*k)) = g 0 := by
    induction k with
    | zero => simp [node]
    | succ k ih =>
      have e₁ : node (2*(k+1)) = node (2*k)-Complex.I-Complex.I := by
        simp only [node]
        push_cast
        ring
      have a₁ := hs (node (2*k))
      rw [ih] at a₁
      have b₁ : sharp (g (node (2*k)-Complex.I)) = sharp (g (-Complex.I)) := left_inv_eq_right_inv a₁ hr
      have b₂ : g (node (2*k)-Complex.I) = g (-Complex.I) := by
        rw [← sharp_sharp (g (node (2*k)-Complex.I)),b₁,sharp_sharp]
      have a₂ := hs (node (2*k)-Complex.I)
      rw [b₂] at a₂
      have b₃ := left_inv_eq_right_inv a₂ h₂
      rw [e₁,← sharp_sharp (g (node (2*k)-Complex.I-Complex.I)),b₃,sharp_sharp]
  have hw (w : ℂ) : g w = g 0 := by
    obtain ⟨n,c,hc₁,h⟩ := hi w
    rw [h,Finset.sum_congr rfl fun k _ => congrArg (c k • ·) (hn k),← Finset.sum_smul,hc₁,one_smul]
  exact ⟨hw,by rwa [hw (-Complex.I)] at h₁,by rwa [hw (-Complex.I)] at h₂⟩

end Fundamental

namespace Probe
variable {K : ℝ} {h : ℕ} {I : Type*} (P : I → Probe K h)

/-- Families of regular operators with common bounds. -/
def tame : Subalgebra ℂ (∀ t, Mat (P t).α) where
  carrier := {A | ∃ C, ∀ t, (P t).Tame C (A t)}
  mul_mem' := fun ⟨C,hC⟩ ⟨D,hD⟩ => ⟨_,fun t => (hC t).mul (hD t)⟩
  add_mem' := fun ⟨C,hC⟩ ⟨D,hD⟩ => ⟨_,fun t => (hC t).add (hD t)⟩
  algebraMap_mem' z := ⟨‖z‖,fun t => by
    rw [Pi.algebraMap_apply,Algebra.algebraMap_eq_smul_one]
    exact Tame.scalar z⟩

variable (b : Bool)

/-- Families of small operators with common bounds. -/
def negligible : Ideal (tame P) where
  carrier := {E | ∃ C, ∀ t, (P t).Small b C (E.1 t)}
  add_mem' := fun ⟨C,hC⟩ ⟨D,hD⟩ => ⟨_,fun t => (hC t).add (hD t)⟩
  zero_mem' := ⟨0,fun t => by
    have := Small.scalar (x:=P t) (b:=b) (e:=0) (z:=0) (by simp)
    rwa [zero_smul] at this⟩
  smul_mem' := by
    rintro ⟨A,C,hC⟩ E ⟨D,hD⟩
    exact ⟨_,fun t => (hD t).mul_left (hC t)⟩

instance : (negligible P b).IsTwoSided where
  mul_mem_of_left := by
    rintro E ⟨A,C,hC⟩ ⟨D,hD⟩
    exact ⟨_,fun t => (hD t).mul_right (hC t)⟩

abbrev Reduced := tame P ⧸ negligible P b

/-- The class of a family of regular operators. -/
def reduce : tame P →ₐ[ℂ] Reduced P b := Ideal.Quotient.mkₐ ℂ (negligible P b)

theorem reduce_zero {E : tame P} {C : ℝ} (h : ∀ t, (P t).Small b C (E.1 t)) :
    reduce P b E = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ⟨C,h⟩

theorem small_of_reduce {E : tame P} (h : reduce P b E = 0) :
    ∃ C, 0 < C ∧ ∀ t, (P t).Small b C (E.1 t) := by
  obtain ⟨C,hC⟩ := Ideal.Quotient.eq_zero_iff_mem.mp h
  exact ⟨max C 1,by positivity,fun t => (hC t).mono (le_max_left _ _)⟩

/-- The rotor of every member, as one matrix over the algebra of families. -/
def field (hK : 0 ≤ K) (w : ℂ) : Block (tame P) := fun i j =>
  ⟨fun t => (P t).G.at' w i j,by
    obtain ⟨C,_,hC⟩ := tame_entry hK h ‖w‖
    exact ⟨C,fun t => hC (P t) w le_rfl i j⟩⟩

/-- The class of the rotor in the quotient. -/
def rotation (hK : 0 ≤ K) (w : ℂ) : Block (Reduced P b) := (field P hK w).map (reduce P b)

def member (t : I) : tame P →ₐ[ℂ] Mat (P t).α :=
  (Pi.evalAlgHom ℂ (fun t => Mat (P t).α) t).comp (tame P).val

theorem field_member (hK : 0 ≤ K) (w : ℂ) (t : I) :
    (field P hK w).map (member P t) = (P t).G.at' w := rfl

theorem scale_small (hK : 0 ≤ K) (w : ℂ) (t : I) :
    ‖(P t).G.scale w-1‖ ≤ K*(1+‖w‖)*Real.exp (K*(1+‖w‖))*(P t).rate b := by
  have hδ := (P t).pos
  have hy₀ : 0 ≤ K*(P t).δ*(1+‖w‖) := by positivity
  have hy : K*(P t).δ*(1+‖w‖) ≤ K*(1+‖w‖) := by
    have := mul_le_of_le_one_right (mul_nonneg hK (by positivity : 0 ≤ 1+‖w‖)) (P t).small
    linarith
  have hx : Real.exp (K*(P t).δ*(1+‖w‖))-1 ≤
      K*(P t).δ*(1+‖w‖)*Real.exp (K*(P t).δ*(1+‖w‖)) := by
    have h₁ := Real.add_one_le_exp (-(K*(P t).δ*(1+‖w‖)))
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg (K*(P t).δ*(1+‖w‖)))
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₂
    linarith
  calc _ ≤ _ := (P t).G.scale_near w
    _ ≤ _ := hx
    _ ≤ K*(P t).δ*(1+‖w‖)*Real.exp (K*(1+‖w‖)) := by gcongr
    _ = K*(1+‖w‖)*Real.exp (K*(1+‖w‖))*(P t).δ := by ring
    _ ≤ _ := by gcongr; exact (P t).le_rate b

variable {P b} in
theorem reduce_block {X Y : Block (tame P)} {C : ℝ}
    (hh : ∀ t i j, (P t).Small b C (((X.map (member P t)) - Y.map (member P t)) i j)) :
    X.map (reduce P b) = Y.map (reduce P b) := by
  ext i j
  rw [Matrix.map_apply,Matrix.map_apply,← sub_eq_zero,← map_sub]
  exact reduce_zero P b (C:=C) fun t => hh t i j

theorem map_sharp_mul {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (f : B →ₐ[ℂ] C)
    (X Y : Block B) : (sharp X*Y).map f = sharp (X.map f)*Y.map f := by
  change f.mapMatrix _ = sharp (f.mapMatrix X)*f.mapMatrix Y
  rw [map_mul,map_sharp]

theorem map_mul_sharp {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (f : B →ₐ[ℂ] C)
    (X Y : Block B) : (Y*sharp X).map f = Y.map f*sharp (X.map f) := by
  change f.mapMatrix _ = f.mapMatrix Y*sharp (f.mapMatrix X)
  rw [map_mul,map_sharp]

theorem scale_entry (hK : 0 ≤ K) (w : ℂ) (t : I) (i j : Fin 2) :
    (P t).Small b (K*(1+‖w‖)*Real.exp (K*(1+‖w‖)))
      (((P t).G.scale w • (1 : Block (Mat (P t).α)) - 1) i j) := by
  have hc := scale_small P b hK w t
  have hp := (norm_nonneg _).trans hc
  have he : ((P t).G.scale w • (1 : Block (Mat (P t).α)) - 1) i j =
      (if i = j then (P t).G.scale w-1 else 0) • 1 := by
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
    split_ifs
    · rw [sub_smul,one_smul]
    · rw [smul_zero,sub_zero,zero_smul]
  rw [he]
  apply Small.scalar
  split_ifs
  · exact hc
  · rwa [norm_zero]

theorem rotation_cross (hK : 0 ≤ K) (w : ℂ) :
    sharp (rotation P b hK (w-Complex.I)) * rotation P b hK w = 1 := by
  rw [rotation,rotation,← map_sharp_mul,← map_one (reduce P b).mapMatrix]
  refine reduce_block (C:=K*(1+‖w‖)*Real.exp (K*(1+‖w‖))) fun t i j => ?_
  have h₁ : (1 : Block (tame P)).map (member P t) = 1 := map_one (member P t).mapMatrix
  rw [map_sharp_mul,field_member,field_member,h₁]
  have h₂ : sharp ((P t).G.at' (w-Complex.I)) * (P t).G.at' w = (P t).G.scale w • 1 :=
    (P t).G.crossing w
  rw [h₂]
  exact scale_entry P b hK w t i j

theorem _root_.Kpz.Yangian.Corrected.Rotor.crossing_zero {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] {δ : ℝ} (G : Rotor α K δ) :
    G.at' 0 * sharp (G.at' (-Complex.I)) = G.scale 0 • 1 := by
  have h : sharp (G.at' (0-Complex.I)) * G.at' 0 = G.scale 0 • 1 := G.crossing 0
  rw [zero_sub] at h
  have hi : Function.Injective (flatten (α:=α)) := by
    intro A B hAB
    ext i j a b
    exact congrFun (congrFun hAB (a,i)) (b,j)
  have h₁ := congrArg flatten h
  rw [map_mul,map_smul,map_one] at h₁
  have h₂ : flatten (sharp (G.at' (-Complex.I))) = G.scale 0 • (flatten (G.at' 0))ᴴ := by
    have := congrArg (· * (flatten (G.at' 0))ᴴ) h₁
    simpa [mul_assoc,G.unit_right] using this
  apply hi
  rw [map_mul,h₂,mul_smul_comm,G.unit_right,map_smul,map_one]

theorem rotation_cross_zero (hK : 0 ≤ K) :
    rotation P b hK 0 * sharp (rotation P b hK (-Complex.I)) = 1 := by
  rw [rotation,rotation,← map_mul_sharp,← map_one (reduce P b).mapMatrix]
  refine reduce_block (C:=K*(1+‖(0:ℂ)‖)*Real.exp (K*(1+‖(0:ℂ)‖))) fun t i j => ?_
  have h₁ : (1 : Block (tame P)).map (member P t) = 1 := map_one (member P t).mapMatrix
  rw [map_mul_sharp,field_member,field_member,h₁,(P t).G.crossing_zero]
  exact scale_entry P b hK 0 t i j

theorem products_commute (hK : 0 ≤ K) (u v w z : ℂ) (i j k l a d m n : Fin 2) :
    Commute (rotation P true hK u i j*rotation P true hK v k l)
      (rotation P true hK w a d*rotation P true hK z m n) := by
  obtain ⟨c,hc⟩ := pair_entry hK h u v
  obtain ⟨e,he⟩ := pair_entry hK h w z
  have hh := reduce_zero P true (E:=⁅field P hK u i j*field P hK v k l,field P hK w a d*field P hK z m n⁆)
    (C:=2*c*e) fun t => (hc (P t) i j k l).bracket (he (P t) a d m n)
  simp only [Ring.lie_def,map_sub,map_mul,sub_eq_zero] at hh
  exact hh

theorem rotation_exchange (hK : 0 ≤ K) (v w : ℂ) (i j k l : Fin 2) :
    (v-w) • ⁅rotation P b hK v i j,rotation P b hK w k l⁆ = Complex.I •
      (rotation P b hK w k j*rotation P b hK v i l - rotation P b hK v k j*rotation P b hK w i l) := by
  have h₁ : (v-w) • ⁅field P hK v i j,field P hK w k l⁆ = Complex.I •
      (field P hK w k j*field P hK v i l - field P hK v k j*field P hK w i l) := by
    apply Subtype.ext
    funext t
    exact (P t).G.exchange v w i j k l
  exact map_exchange (reduce P b) v w _ _ _ _ _ _ h₁

theorem rotation_commute (hK : 0 ≤ K) (w : ℂ) (i j k l : Fin 2) :
    Commute (rotation P b hK w i j) (rotation P b hK 0 k l) := by
  cases b
  · obtain ⟨C,_,hC⟩ := small_bracket hK h ‖w‖
    have hh := reduce_zero P false (E:=⁅field P hK w i j,field P hK 0 k l⁆) (C:=C)
      fun t => hC (P t) w le_rfl i j k l
    rw [Ring.lie_def,map_sub,map_mul,map_mul,sub_eq_zero] at hh
    exact hh
  have hu := rotation_cross P true hK 0
  rw [zero_sub] at hu
  exact commute_of_products (g:=rotation P true hK) hu (rotation_cross_zero P true hK)
    (products_commute P hK) (rotation_exchange P true hK) w i j k l

/-- The remainder of the interpolation is below the accuracy of the estimates. -/
theorem interpolate_near (h : ℕ) (w : ℂ) : ∃ (c : ℕ → ℂ) (C : ℝ), ∑ k ∈ range (h+1), c k = 1 ∧
    ∀ (x : Probe K h) (i j : Fin 2), ‖x.G.at' w i j -
      ∑ k ∈ range (h+1), c k • x.G.at' (node (2*k)) i j‖ ≤ C*x.δ*x.δ^h := by
  let y (k : ℕ) := node (2*k)
  have hy : Function.Injective y := node_injective.comp fun a b hab => by simpa using hab
  let ρ : ℝ := ‖w‖+2*h+1
  have hρ₁ : 1 ≤ ρ := by
    have := norm_nonneg w
    have : (0:ℝ) ≤ h := by positivity
    simp only [ρ]
    linarith
  have hρ : 0 < ρ := by linarith
  have hwρ : ‖w‖ ≤ ρ := by simp only [ρ]; linarith [(by positivity : (0:ℝ) ≤ h)]
  have hb (k : ℕ) (hk : k < h+1) : ‖y k‖ ≤ ρ := by
    simp only [y]
    rw [norm_node]
    have h₁ : (k:ℝ) ≤ h := by exact_mod_cast Nat.lt_succ_iff.mp hk
    push_cast
    simp only [ρ]
    linarith [norm_nonneg w]
  obtain ⟨D,hD,hi⟩ := interpolation hy (h+1) hρ hb
  let c (k : ℕ) := weight y (h+1) k w
  let S := Real.exp ρ*(1+∑ k ∈ range (h+1), ‖c k‖)
  refine ⟨c,D*ρ^(h+1)+S*(2*ρ)^(h+1),?_,fun x i j => ?_⟩
  · simpa using weight_moment hy (Nat.succ_pos h) w
  have hδ := x.pos
  have hS : 0 ≤ S := by positivity
  have hp : 0 ≤ x.δ*x.δ^h := by positivity
  have he (z : ℂ) : value (fun n => x.G.coefficient n i j) x.G.degree z = x.G.at' z i j := by
    simp only [value,Rotor.at',Matrix.sum_apply,Matrix.smul_apply]
  by_cases hs : ρ*x.δ ≤ 1/2
  · have hv := hi _ (normSeminorm ℂ (Mat x.α)) (fun n => x.G.coefficient n i j) x.G.degree 1 1 x.δ w
      zero_le_one hδ.le zero_le_one (by linarith) hwρ (fun n => by
        rw [one_mul]
        exact (Rotor.block_norm _ i j).trans ((x.G.decay n).trans
          (div_le_self (by positivity) (by exact_mod_cast n.factorial_pos))))
    simp only [Complex.ofReal_one,one_mul,mul_one,he,coe_normSeminorm] at hv
    refine hv.trans ?_
    calc D*(ρ*x.δ)^(h+1) = D*ρ^(h+1)*(x.δ*x.δ^h) := by rw [mul_pow,pow_succ x.δ]; ring
      _ ≤ _ := by
        rw [mul_assoc _ x.δ]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · have hn (z : ℂ) (hz : ‖z‖ ≤ ρ) : ‖x.G.at' z i j‖ ≤ Real.exp ρ :=
      (Rotor.block_norm _ i j).trans ((x.G.at_norm hδ.le z).trans (Real.exp_le_exp.mpr
        ((mul_le_of_le_one_left (norm_nonneg _) x.small).trans hz)))
    have h₁ : ‖x.G.at' w i j - ∑ k ∈ range (h+1), c k • x.G.at' (node (2*k)) i j‖ ≤ S := by
      refine (norm_sub_le _ _).trans ?_
      simp only [S]
      rw [mul_add,mul_one,Finset.mul_sum]
      refine add_le_add (hn w hwρ) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_))
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hn _ (hb k (mem_range.mp hk))) (norm_nonneg _)
    have h₂ : 1 ≤ (2*ρ)^(h+1)*(x.δ*x.δ^h) := by
      have : 1 ≤ 2*ρ*x.δ := by linarith [(not_le.mp hs).le]
      calc 1 ≤ (2*ρ*x.δ)^(h+1) := one_le_pow₀ this
        _ = _ := by rw [mul_pow (2*ρ) x.δ,pow_succ x.δ]; ring
    calc _ ≤ S*1 := by rw [mul_one]; exact h₁
      _ ≤ S*((2*ρ)^(h+1)*(x.δ*x.δ^h)) := by gcongr
      _ = S*(2*ρ)^(h+1)*(x.δ*x.δ^h) := by ring
      _ ≤ _ := by
        rw [mul_assoc _ x.δ]
        gcongr
        exact le_add_of_nonneg_left (by positivity)

theorem rotation_interpolate (hK : 0 ≤ K) (w : ℂ) : ∃ (n : ℕ) (c : ℕ → ℂ),
    ∑ k ∈ range n, c k = 1 ∧ rotation P b hK w =
      ∑ k ∈ range n, c k • rotation P b hK (node (2*k)) := by
  obtain ⟨c,C,hc,hC⟩ := interpolate_near (K:=K) h w
  refine ⟨h+1,c,hc,?_⟩
  have he : ∑ k ∈ range (h+1), c k • rotation P b hK (node (2*k)) =
      (∑ k ∈ range (h+1), c k • field P hK (node (2*k))).map (reduce P b) := by
    change _ = (reduce P b).mapMatrix _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      ext i j
      exact (map_smul (reduce P b) (c k) (field P hK (node (2*k)) i j)).symm
  rw [he,rotation]
  refine reduce_block (C:=2*max C 0) fun t i j => Small.of_norm ?_
  have h₁ : ((∑ k ∈ range (h+1), c k • field P hK (node (2*k))).map (member P t)) i j =
      ∑ k ∈ range (h+1), c k • (P t).G.at' (node (2*k)) i j := by
    change (member P t).mapMatrix _ i j = _
    rw [map_sum,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,Matrix.smul_apply]
    rfl
  rw [Matrix.sub_apply,h₁,field_member]
  refine (hC (P t) i j).trans ?_
  have hδ := (P t).pos
  gcongr
  · exact le_max_left _ _
  · exact (P t).le_rate b

/-- In the quotient the rotor is a constant matrix of determinant one with commuting entries. -/
theorem rotation_constant (hK : 0 ≤ K) : (∀ w, rotation P b hK w = rotation P b hK 0) ∧
    sharp (rotation P b hK 0) * rotation P b hK 0 = 1 ∧
    rotation P b hK 0 * sharp (rotation P b hK 0) = 1 :=
  constant_of_crossing (rotation_commute P b hK) (rotation_cross P b hK)
    (rotation_cross_zero P b hK) (rotation_interpolate P b hK)

end Probe
end Kpz.Yangian.Corrected
