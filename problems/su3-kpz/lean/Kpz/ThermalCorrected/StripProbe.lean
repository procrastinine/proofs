import Kpz.ThermalCorrected.Strip

/-!
# One measured operator behind different starting cuts

A sweep can start at any cut before a measured operator. The resulting
operators are related by the edge at the later cut. In the free state each
of them has an expectation proportional to the register spin, and this
expectation is the response of the sweep.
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

variable {d n a b j k l e s m : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}

lemma spinOn_pad (h : a+k ≤ n) (i : Fin 3) :
    spinOn S n a (a+k) i = padL d 0 n a k (sumSpin (S i) k) := by
  rw [spinOn,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,Finset.sum_range,sumSpin,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dite_eq_left (show a+x.val < n by omega)]
  exact (padL_loc h 0 x ⟨a+x.val,by omega⟩ rfl (S i)).symm

lemma run_spin {η : Bond d} (hc : ∀ i, η.Conserves (S i)) (β : ℝ) {js : List ℕ}
    (h : a + span js 0 ≤ n) (i : Fin 3) :
    Commute (run η β n a js) (spinOn S n a (a+span js 0) i) := by
  have hl := chain_length η β js
  rw [← hl] at h ⊢
  rw [spinOn_pad h,run,commute_iff_eq,← padL_mul h,← padL_mul h,
    (segment_symmetry η β (hc i) js).eq]

lemma free_spin {η : Bond d} (hc : ∀ i, η.Conserves (S i)) (β : ℝ) (T : Scale (Z η β))
    (h : a + k ≤ n) (i : Fin 3) :
    Commute (free η β T n a k) (spinOn S n a (a+k) i) := by
  refine Commute.sum_left _ _ _ fun js hj => Commute.smul_left ?_ _
  have he := (mem_pieces _ _).mp hj
  have hr := run_spin (n:=n) (a:=a) (js:=js) hc β (by omega) i
  rwa [he] at hr

lemma selected_spin {η : Bond d} (hc : ∀ i, η.Conserves (S i)) (β : ℝ) (T : Scale (Z η β))
    (h : a + k ≤ n) (i : Fin 3) :
    Commute (selected η β T m n a k) (spinOn S n a (a+k) i) := by
  refine Commute.sum_left _ _ _ fun js hj => Commute.smul_left ?_ _
  have he := (Cell.mem_cuts.mp hj).1
  have hr := run_spin (n:=n) (a:=a) (js:=js) hc β (by omega) i
  rwa [he] at hr

/-- A vector operator beginning at the cut j-e. -/
structure Probe (S : Cartesian (One d)) (j e : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) : Prop where
  later : ∀ i, Later (j-e) (F i)
  vector : Cartesian.Vector (totalSpin S n s (j-e) n) F

/-- The operator seen by a sweep that starts at a. -/
def seen (W : Steps (Joint (SymIdx 2 s) d n)) (j : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (a : ℕ) :
    Cartesian (Joint (SymIdx 2 s) d n) := fun i => turn (row W a j)⁻¹ (F i)

namespace Strip
variable (H : Strip W S e ε)
include H

lemma seen_step (ha : a+e ≤ b) (hb : b+e ≤ j) (i : Fin 3) :
    seen W j F a i = turn (row W a b)⁻¹ (turn (edge W e b) (seen W j F b i)) := by
  have h := local_step H.memory ha (n:=j-b) (by omega)
  rw [show b+(j-b) = j by omega] at h
  rw [seen,turn,h,map_mul,map_mul]
  rfl

omit [NeZero d] H in
lemma seen_norm (a : ℕ) (i : Fin 3) : ‖seen W j F a i‖ = ‖F i‖ := turn_norm _ _

lemma seen_later (hF : Probe S j e F) (ha : a+e ≤ j) (i : Fin 3) :
    Later a (seen W j F a i) :=
  Misses.turn (((H.support a j (by omega)).mono fun _ h => .inl h).inverse)
    ((hF.later i).mono (by omega))

lemma seen_vector (hF : Probe S j e F) (ha : a+e ≤ j) (hj : j ≤ n) :
    Cartesian.Vector (totalSpin S n s a n) (seen W j F a) := by
  let V := Unitary.toUnits (row W a j)
  have hv (i) : pull V (totalSpin S n s a n i) = totalSpin S n s a n i := by
    have h := H.extended (a:=a) (l:=a) (k:=j) (b:=n) le_rfl (by omega) hj hj i
    change ((row W a j)⁻¹ : unitary _).val * _ * (row W a j : Joint (SymIdx 2 s) d n) = _
    rw [Matrix.mul_assoc,← h.eq,← Matrix.mul_assoc]
    change ((row W a j)⁻¹ * row W a j : unitary _).val * _ = _
    rw [inv_mul_cancel,OneMemClass.coe_one,Matrix.one_mul]
  have he (i k) : ⁅totalSpin S n s a n i,F k⁆ = ⁅totalSpin S n s (j-e) n i,F k⁆ := by
    have hs : totalSpin S n s a n i = totalSpin S n s (j-e) n i +
        siteHom _ _ (spinOn S n a (j-e) i) := by
      simp only [totalSpin,Pi.add_apply,jointQ,Function.comp_apply]
      rw [spinOn_split (k:=j-e) (by omega) (by omega),map_add]
      abel
    have h₀ := (commute_later (hF.later k)
      ((spinOn_avoid (S:=S) (n:=n) a (j-e) i).mono fun _ h => .inr h)).symm
    rw [hs,add_lie,Ring.lie_def (siteHom _ _ _),h₀.eq,sub_self,add_zero]
  have hF' : Cartesian.Vector (totalSpin S n s a n) F := by
    have := hF.vector
    constructor <;> simp only [he,this.xx,this.xy,this.xz,this.yx,this.yy,this.yz,this.zx,
      this.zy,this.zz]
  have h := map_vector (Z:=totalSpin S n s a n) (pull V)
    (fun i Y => by rw [pull_bracket,hv]) hF'
  have hz : seen W j F a = pull V ∘ F := by
    funext i
    change _ * _ * (((row W a j)⁻¹)⁻¹ : unitary (Joint (SymIdx 2 s) d n)).val = _
    rw [inv_inv]
    rfl
  rw [hz]
  exact h

/-- The free expectation of the operator seen from the cut a. -/
def _root_.Kpz.ThermalTransport.FiniteRow.SpinMoment.answer (η : Bond d) (β : ℝ)
    (T : Scale (Z η β)) (W : Steps (Joint (SymIdx 2 s) d n)) (j : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (a : ℕ) : ℂ :=
  SpinMoment.scalar (free η β T n a (n-a)) s (seen W j F a 2)

lemma answer_eq {η : Bond d} (hc : ∀ i, η.Conserves (S i)) (β : ℝ) (T : Scale (Z η β))
    (hs : 0 < s) (hF : Probe S j e F) (ha : a+e ≤ j) (hj : j ≤ n) :
    contract (free η β T n a (n-a)) (seen W j F a 2) = answer η β T W j F a • spin s 2 := by
  obtain ⟨z,hz⟩ := contract_vector hs (H.seen_vector hF ha hj) (fun i => by
    have h := free_spin (n:=n) (a:=a) (k:=n-a) hc β T (by omega) i
    rwa [show a+(n-a) = n by omega] at h)
  rw [hz,answer,scalar_eq hs (hz 2)]

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
