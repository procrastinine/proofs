import Kpz.ThermalCorrected.StripProduct
import Kpz.ThermalCorrected.PairAfter
import Kpz.ThermalTransport.SweepBlock

/-!
# Sweeps in chains of different lengths

The steps of a sweep are given for chains of all lengths, and a step on a
part of a chain is the corresponding step of the shorter chain. Then rows,
edges, measured operators and transfers depend only on relative positions.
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

variable {d n a b j k l e o s m x y z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)}

/-- Compatible steps in chains of all lengths. -/
structure Compatible (W : ∀ n, Steps (Joint (SymIdx 2 s) d n)) : Prop where
  shift : ∀ {n k o x y : ℕ}, o+k ≤ n → x ≤ y → y < k →
    (W n (o+x) (o+y) : Joint (SymIdx 2 s) d n) =
      pad n o (W k x y : Joint (SymIdx 2 s) d k)

section Free

lemma run_shift (h : o+k ≤ n) {js : List ℕ} (hj : a+span js 0 ≤ k) :
    padL d 0 n o k (run η β k a js) = run η β n (o+a) js := by
  rw [run,pad_nested h (by rw [chain_length]; exact hj)]
  rfl

lemma cell_shift (h : o+k ≤ n) {x : Cell m} (hx : a+Cell.size x ≤ k) :
    padL d 0 n o k (cellAt η β k a x) = cellAt η β n (o+a) x := run_shift h hx

lemma free_shift (h : o+k ≤ n) (ha : a+l ≤ k) :
    padL d 0 n o k (free η β Θ k a l) = free η β Θ n (o+a) l := by
  rw [Renewal.free,map_sum]
  refine Finset.sum_congr rfl fun js hj => ?_
  have hs := (mem_pieces _ _).mp hj
  rw [← Complex.coe_smul,map_smul,run_shift h (by omega),Complex.coe_smul]

lemma string_shift (h : o+k ≤ n) {t : List (Cell m)} (ha : a+Cell.total t ≤ k) :
    padL d 0 n o k (stringAt η β k a t) = stringAt η β n (o+a) t := by
  induction t generalizing a with
  | nil => exact padL_one _ _ _ _
  | cons x t ih =>
    rw [Cell.total_cons] at ha
    have h₁ := ih (a:=a+Cell.size x) (by omega)
    rw [stringAt,along,padL_mul h,cell_shift h (by omega)]
    change _ * padL d 0 n o k (stringAt η β k (a+Cell.size x) t) = _
    rw [h₁,← Nat.add_assoc]
    rfl

lemma spinOn_shift (h : o+k ≤ n) (hb : b ≤ k) (hab : a ≤ b) (i : Fin 3) :
    padL d 0 n o k (spinOn S k a b i) = spinOn S n (o+a) (o+b) i := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [spinOn_pad hb,pad_nested h hb,← Nat.add_assoc,spinOn_pad (by omega)]

variable {α : Type} [Fintype α] [DecidableEq α]

lemma contract_shift (h : o+k ≤ n) (P : Obs d k) (X : Joint α d k) :
    contract (padL d 0 n o k P) (pad n o X) = contract P X := by
  ext u v
  rw [contract_apply,contract_apply,block_pad,← padL_mul h,ntr_pad h]

lemma scalar_shift (h : o+k ≤ n) (P : Obs d k) (X : Joint (SymIdx 2 s) d k) :
    SpinMoment.scalar (padL d 0 n o k P) s (pad n o X) = SpinMoment.scalar P s X := by
  rw [SpinMoment.scalar,SpinMoment.scalar,LinearMap.comp_apply,LinearMap.comp_apply,
    contract_shift h]

end Free

section Turns
variable {V : unitary (Joint (SymIdx 2 s) d n)} {V' : unitary (Joint (SymIdx 2 s) d k)}

lemma inverse_shift (h : (V : Joint (SymIdx 2 s) d n) = pad n o (V' : Joint (SymIdx 2 s) d k)) :
    ((V⁻¹ : unitary _) : Joint (SymIdx 2 s) d n) =
      pad n o ((V'⁻¹ : unitary _) : Joint (SymIdx 2 s) d k) := by
  change (V : Joint (SymIdx 2 s) d n)ᴴ = pad n o (V' : Joint (SymIdx 2 s) d k)ᴴ
  rw [h,pad_star]

lemma turn_shift (ho : o+k ≤ n)
    (h : (V : Joint (SymIdx 2 s) d n) = pad n o (V' : Joint (SymIdx 2 s) d k))
    (Z : Joint (SymIdx 2 s) d k) : turn V (pad n o Z) = pad n o (turn V' Z) := by
  rw [turn_eq,turn_eq,h,inverse_shift h,pad_mul _ _ ho,pad_mul _ _ ho]

end Turns

namespace Compatible
variable {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)} (C : Compatible W)
include C

lemma row_shift (h : o+k ≤ n) (hx : x ≤ y) (hy : y ≤ k) :
    (row (W n) (o+x) (o+y) : Joint (SymIdx 2 s) d n) =
      pad n o (row (W k) x y : Joint (SymIdx 2 s) d k) := by
  induction y, hx using Nat.le_induction with
  | base =>
    have e₁ : row (W n) (o+x) (o+x) = 1 := product_empty _ le_rfl
    have e₂ : row (W k) x x = 1 := product_empty _ le_rfl
    rw [e₁,e₂]
    exact pad_one.symm
  | succ y hxy ih =>
    have e₁ : row (W n) (o+x) (o+(y+1)) = W n (o+x) (o+y) * row (W n) (o+x) (o+y) := by
      rw [row,← Nat.add_assoc,Window.product,ite_eq_left (by omega)]
      rfl
    have e₂ : row (W k) x (y+1) = W k x y * row (W k) x y := by
      rw [row,Window.product,ite_eq_left hxy]
      rfl
    rw [e₁,e₂,Submonoid.coe_mul,Submonoid.coe_mul,C.shift h hxy (by omega),ih (by omega),
      pad_mul _ _ h]

lemma edge_shift (h : o+k ≤ n) (he : e ≤ y) (hy : y+e ≤ k) :
    (edge (W n) e (o+y) : Joint (SymIdx 2 s) d n) =
      pad n o (edge (W k) e y : Joint (SymIdx 2 s) d k) := by
  refine inverse_shift ?_
  rw [join,join,Submonoid.coe_mul,Submonoid.coe_mul,Submonoid.coe_mul,Submonoid.coe_mul,
    show o+y-e = o+(y-e) by omega,Nat.add_assoc,
    inverse_shift (C.row_shift h (Nat.le_add_right y e) hy),
    C.row_shift h (by omega : y-e ≤ y+e) hy,
    inverse_shift (C.row_shift h (by omega : y-e ≤ y) (by omega)),pad_mul _ _ h,pad_mul _ _ h]

lemma measured_shift (h : o+k ≤ n) (he : e ≤ j) (hj : j+e ≤ k) (i : Fin 3) :
    measuredAt (W n) S (o+j) e i = pad n o (measuredAt (W k) S j e i) := by
  rw [measuredAt,measuredAt,map_add,map_sub,pad_aux,pad_site,
    ← turn_shift h (C.edge_shift h he hj),pad_site,spinOn_shift h (by omega) (by omega),
    show o+j-e = o+(j-e) by omega]

lemma seen_shift (h : o+k ≤ n) (ha : a ≤ j) (he : e ≤ j) (hj : j+e ≤ k) (i : Fin 3) :
    seen (W n) (o+j) (measuredAt (W n) S (o+j) e) (o+a) i =
      pad n o (seen (W k) j (measuredAt (W k) S j e) a i) := by
  rw [seen,C.measured_shift h he hj,
    turn_shift h (inverse_shift (C.row_shift h ha (by omega)))]
  rfl

/-- The response depends only on the two distances to the measured cut and
to the right end. -/
theorem answer_shift (h : o+k = n) (ha : a ≤ j) (he : e ≤ j) (hj : j+e ≤ k) :
    answer η β Θ (W n) (o+j) (measuredAt (W n) S (o+j) e) (o+a) =
      answer η β Θ (W k) j (measuredAt (W k) S j e) a := by
  rw [answer,C.seen_shift h.le ha he hj,show n-(o+a) = k-a by omega,
    ← free_shift h.le (by omega),scalar_shift h.le]
  rfl

lemma linked_shift (h : o+k ≤ n) (hm : e ≤ m+1) {t : List (Cell m)} (he : e ≤ z)
    (ht : z+Cell.total t ≤ k) (Z : Joint (SymIdx 2 s) d k) :
    linked (rotate _) (cells (W n) e (o+z) (t.map Cell.size)) (pad n o Z) =
      pad n o (linked (rotate _) (cells (W k) e z (t.map Cell.size)) Z) := by
  induction t generalizing z with
  | nil => rfl
  | cons c t ih =>
    rw [Cell.total_cons] at ht
    have hc := Cell.lower c
    have h₁ := ih (z:=z+Cell.size c) (by omega) (by omega)
    rw [List.map_cons,cells,cells,linked_step,linked_step,Nat.add_assoc,h₁]
    have h₂ := turn_shift h (inverse_shift (C.row_shift h (Nat.le_add_right z (Cell.size c))
      (by omega))) (linked (rotate _) (cells (W k) e (z+Cell.size c) (t.map Cell.size)) Z)
    have h₃ := turn_shift h (C.edge_shift h he (by omega : z+e ≤ k))
      (turn (row (W k) z (z+Cell.size c))⁻¹
        (linked (rotate _) (cells (W k) e (z+Cell.size c) (t.map Cell.size)) Z))
    change turn _ (turn _ _) - turn _ _ = pad n o (turn _ (turn _ _) - turn _ _)
    rw [h₂,h₃,map_sub]

lemma tail_shift (h : o+k ≤ n) (hm : e ≤ m+1) {t : List (Cell m)} (hy : y ≤ z) (he : e ≤ z)
    (ht : z+Cell.total t ≤ k) :
    tailOp (W n) e (o+y) (o+z) t = pad n o (tailOp (W k) e y z t) := by
  have ha : axis (spin s) (Cfg d n) = pad n o (axis (spin s) (Cfg d k)) := by
    rw [axis_eq,axis_eq,pad_aux]
  rw [tailOp_eq,tailOp_eq,ha,C.linked_shift h hm he ht,
    turn_shift h (inverse_shift (C.row_shift h hy (by omega)))]

lemma back_shift (h : o+k ≤ n) (hm : e ≤ m+1) {t : List (Cell m)}
    (ht : y+Cell.total t+e ≤ k) (Z : Joint (SymIdx 2 s) d k) :
    back (W n) e (o+y) t (pad n o Z) = pad n o (back (W k) e y t Z) := by
  induction t generalizing y with
  | nil => rfl
  | cons c t ih =>
    rw [Cell.total_cons] at ht
    have hc := Cell.lower c
    have h₁ := ih (y:=y+Cell.size c) (by omega)
    rw [back_cons,back_cons,Nat.add_assoc,h₁]
    have h₂ := turn_shift h (C.edge_shift h (by omega : e ≤ y+Cell.size c) (by omega))
      (back (W k) e (y+Cell.size c) t Z)
    have h₃ := turn_shift h (inverse_shift (C.row_shift h (Nat.le_add_right y (Cell.size c))
      (by omega))) ((turn (edge (W k) e (y+Cell.size c)) - 1)
        (back (W k) e (y+Cell.size c) t Z))
    rw [← h₃]
    congr 1
    change turn _ _ - _ = pad n o (turn _ _ - _)
    rw [h₂,map_sub]
    rfl

theorem passage_shift (h : o+k ≤ n) (hm : e ≤ m+1) {w : Cluster m}
    (hw : a+Cluster.size w ≤ k) :
    passage η β (W n) e (o+a) w = passage η β (W k) e a w := by
  rw [Cluster.size_eq] at hw
  have hc := Cell.lower w.1
  have h₁ := C.tail_shift h hm (y:=a) (z:=a+Cell.size w.1) (t:=w.2) (Nat.le_add_right ..)
    (by omega) (by omega)
  rw [tailOp,tailOp,← Nat.add_assoc] at h₁
  rw [passage,passage,h₁,← string_shift h (by rw [Cell.total_cons]; omega),scalar_shift h]

end Compatible

end Kpz.ThermalTransport.FiniteRow.SpinMoment
