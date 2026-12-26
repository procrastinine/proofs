import Kpz.ThermalCorrected.StripProbe

/-!
# The physical spin before a cut, measured after a sweep

A sweep over a whole chain changes the physical spin before a cut. The
difference together with the register spin is a local operator at the cut,
seen through the row that ends there. It is a vector of the common spin,
and it is close to the register spin when the edge is close to the
identity.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b j k l e s m z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)}

section Vectors
variable {A : Type*} [Ring A] [Algebra ℂ A] {T Q X Y : Cartesian A}

lemma vector_add (h : Cartesian.Vector T X) (h' : Cartesian.Vector T Y) :
    Cartesian.Vector T (X+Y) := by
  constructor <;> simp only [Pi.add_apply,lie_add,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,
    h'.xx,h'.xy,h'.xz,h'.yx,h'.yy,h'.yz,h'.zx,h'.zy,h'.zz,smul_add,neg_add,add_zero]

lemma vector_sub (h : Cartesian.Vector T X) (h' : Cartesian.Vector T Y) :
    Cartesian.Vector T (X-Y) := by
  constructor <;> simp only [Pi.sub_apply,lie_sub,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz,
    h'.xx,h'.xy,h'.xz,h'.yx,h'.yy,h'.yz,h'.zx,h'.zy,h'.zz,smul_sub,neg_sub,sub_zero] <;> abel

lemma vector_zero : Cartesian.Vector T (0 : Cartesian A) := by
  constructor <;> simp

/-- Adding generators that commute with the vector does not matter. -/
lemma vector_extend (h : Cartesian.Vector T X) (hc : ∀ i k, Commute (Q i) (X k)) :
    Cartesian.Vector (T+Q) X := by
  have he (i k) : ⁅(T+Q) i,X k⁆ = ⁅T i,X k⁆ := by
    rw [Pi.add_apply,add_lie,Ring.lie_def (Q i),(hc i k).eq,sub_self,add_zero]
  constructor <;> simp only [he,h.xx,h.xy,h.xz,h.yx,h.yy,h.yz,h.zx,h.zy,h.zz]

end Vectors

omit [NeZero d] in
lemma site_vector (hS : Cartesian.Vector S S) (x : ℕ) :
    Cartesian.Vector (spinOn S n x (x+1)) (spinOn S n x (x+1)) := by
  have h (i) : spinOn S n x (x+1) i = if h : x < n then loc ⟨x,h⟩ (S i) else 0 := by
    rw [spinOn,Nat.Ico_succ_singleton,Finset.sum_singleton]
  by_cases hx : x < n
  · have he (i) : spinOn S n x (x+1) i = loc ⟨x,hx⟩ (S i) := by rw [h,dite_eq_left hx]
    have hl (A B : One d) : ⁅loc (⟨x,hx⟩ : Fin n) A,loc ⟨x,hx⟩ B⁆ = loc ⟨x,hx⟩ ⁅A,B⁆ := by
      rw [Ring.lie_def,Ring.lie_def,loc_sub,loc_mul_loc,loc_mul_loc]
    constructor <;> simp only [he,hl,hS.xx,hS.xy,hS.xz,hS.yx,hS.yy,hS.yz,hS.zx,hS.zy,hS.zz,
      loc_smul,loc_neg,loc_zero]
  · have he : spinOn S n x (x+1) = 0 := by
      funext i
      rw [h,dite_eq_right hx]
      rfl
    rw [he]
    exact vector_zero

lemma spinOn_commute (h : k ≤ a) (i i' : Fin 3) :
    Commute (spinOn S n l k i) (spinOn S n a b i') :=
  commute_separate (p:=k) ((spinOn_avoid l k i).mono fun _ h => .inr h)
    ((spinOn_avoid a b i').mono fun _ h' => .inl (h'.trans_le h))

lemma spinOn_vector (hS : Cartesian.Vector S S) (h : l ≤ k) :
    Cartesian.Vector (spinOn S n l k) (spinOn S n l k) := by
  induction k, h using Nat.le_induction with
  | base =>
    have he : spinOn S n l l = 0 := by
      funext i
      rw [spinOn,Finset.Ico_self,Finset.sum_empty]
      rfl
    rw [he]
    exact vector_zero
  | succ k hk ih =>
    have he : spinOn S n l (k+1) = spinOn S n l k + spinOn S n k (k+1) :=
      funext fun i => spinOn_split hk (Nat.le_succ k) i
    rw [he]
    refine vector_add (vector_extend ih fun i i' => (spinOn_commute le_rfl i' i).symm) ?_
    rw [add_comm]
    exact vector_extend (site_vector hS k) fun i i' => spinOn_commute le_rfl i i'

lemma spinOn_inner (hS : Cartesian.Vector S S) (hl : l ≤ a) (ha : a ≤ k) (hb : k ≤ b) :
    Cartesian.Vector (spinOn S n l b) (spinOn S n a k) := by
  have he : spinOn S n l b = spinOn S n a k + (spinOn S n l a + spinOn S n k b) := by
    funext i
    rw [spinOn_split (hl.trans ha) hb,spinOn_split hl ha]
    simp only [Pi.add_apply]
    abel
  rw [he]
  exact vector_extend (spinOn_vector hS ha) fun i i' =>
    (spinOn_commute le_rfl i i').add_left (spinOn_commute le_rfl i' i).symm

lemma joint_vector {Q X : Cartesian (Obs d n)} (h : Cartesian.Vector Q X) :
    Cartesian.Vector (jointAux (Cfg d n) s + jointQ s Q) (jointQ s X) := by
  rw [add_comm]
  refine vector_extend ?_ fun i k => aux_site_comm _ _
  exact map_vector (siteHom (SymIdx 2 s) (Cfg d n)).toLinearMap (fun i Y => by
    change siteHom _ _ (_ * _ - _ * _) = _
    rw [map_sub,map_mul,map_mul]
    rfl) h

lemma register_vector (Q : Cartesian (Obs d n)) :
    Cartesian.Vector (jointAux (Cfg d n) s + jointQ s Q) (jointAux (Cfg d n) s) := by
  refine vector_extend ?_ fun i k => (aux_site_comm _ _).symm
  exact map_vector (auxHom (SymIdx 2 s) (Cfg d n)).toLinearMap (fun i Y => by
    change auxHom _ _ (_ * _ - _ * _) = _
    rw [map_sub,map_mul,map_mul]
    rfl) (Symmetric.vector s)

/-- The register spin with the change of the physical spin just before j. -/
def measuredAt (W : Steps (Joint (SymIdx 2 s) d n)) (S : Cartesian (One d)) (j e : ℕ) :
    Cartesian (Joint (SymIdx 2 s) d n) := fun i =>
  auxHom _ _ (spin s i) + (siteHom _ _ (spinOn S n (j-e) j i) -
    turn (edge W e j) (siteHom _ _ (spinOn S n (j-e) j i)))

namespace Strip
variable (H : Strip W S e ε)
include H

lemma measured_misses {P : Fin n → Prop} (he : e ≤ j)
    (hP : ∀ x : Fin n, P x → x.val < j-e ∨ j+e ≤ x.val) (i : Fin 3) :
    Misses P (measuredAt W S j e i) := by
  have hs : Misses P (siteHom (SymIdx 2 s) (Cfg d n) (spinOn S n (j-e) j i)) :=
    Misses.site ((spinOn_avoid (j-e) j i).mono fun x h => by have := hP x h; omega)
  exact (Misses.aux _).add (hs.sub (Misses.turn ((H.edge_support he).mono hP) hs))

lemma measured_close (hε : 0 ≤ ε) (he : e ≤ j) (hj : j+e ≤ n) (i : Fin 3) :
    ‖measuredAt W S j e i - auxHom _ _ (spin s i)‖ ≤ 2*ε*(e*‖S i‖) := by
  have h := H.edge_norm he hj (siteHom _ _ (spinOn S n (j-e) j i))
  have hx : ‖siteHom (SymIdx 2 s) (Cfg d n) (spinOn S n (j-e) j i)‖ ≤ e*‖S i‖ := by
    refine (norm_siteHom _ _).trans ((norm_sum_le_of_le _ (n:=fun _ => ‖S i‖)
      fun x _ => ?_).trans_eq ?_)
    · split
      · exact Kpz.Experiment.norm_loc_op_le _ _
      · rw [norm_zero]
        exact norm_nonneg _
    · rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,show j-(j-e) = e by omega]
  rw [measuredAt,add_sub_cancel_left,norm_sub_rev]
  exact h.trans (mul_le_mul_of_nonneg_left hx (by positivity))

theorem measured_probe (hS : Cartesian.Vector S S) (he : e ≤ j) (hj : j+e ≤ n) :
    Probe S j e (measuredAt W S j e) where
  later i := H.measured_misses he (fun _ h => .inl h) i
  vector := by
    have hv : Cartesian.Vector (totalSpin S n s (j-e) n) (jointQ s (spinOn S n (j-e) j)) :=
      joint_vector (spinOn_inner hS le_rfl (by omega) (by omega))
    have hc (i) : pull (Unitary.toUnits (edge W e j))⁻¹ (totalSpin S n s (j-e) n i) =
        totalSpin S n s (j-e) n i := by
      have h := H.edge_total (a:=j-e) (b:=n) (k:=j) (by omega) hj hj i
      change (edge W e j : Joint (SymIdx 2 s) d n) * _ *
        ((edge W e j)⁻¹ : unitary _).val = _
      rw [h.eq,Matrix.mul_assoc]
      change _ * ((edge W e j) * (edge W e j)⁻¹ : unitary _).val = _
      rw [mul_inv_cancel,OneMemClass.coe_one,Matrix.mul_one]
    have hw : Cartesian.Vector (totalSpin S n s (j-e) n)
        (pull (Unitary.toUnits (edge W e j))⁻¹ ∘ jointQ s (spinOn S n (j-e) j)) :=
      map_vector _ (fun i Y => by rw [pull_bracket,hc]) hv
    have hz : measuredAt W S j e = jointAux (Cfg d n) s +
        (jointQ s (spinOn S n (j-e) j) -
          pull (Unitary.toUnits (edge W e j))⁻¹ ∘ jointQ s (spinOn S n (j-e) j)) := by
      funext i
      rfl
    rw [hz]
    exact vector_add (register_vector _) (vector_sub hv hw)

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
