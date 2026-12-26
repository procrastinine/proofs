import Kpz.ThermalCorrected.ListRows
import Kpz.YangianCorrected.RotorRegister

/-!
# Lists of registers in one algebra

All registers are embedded in one matrix algebra, and the images of different registers commute. The rows
of a list of registers are products in this algebra. A list also has a rotation matrix with entries in the algebra, namely the product
of the rotation matrices of the registers. The rows on a window follow this rotation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.Yangian.Corrected
open Fundamental Pencil Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α]

private def unitStart (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) : Block (Mat α) := if n = 0 then 1 else 0

private theorem unitStart_value (w : ℂ) : value (unitStart α) 0 w = 1 := by
  rw [value,sum_range_one,pow_zero,one_smul]
  rfl

private theorem one_entry_commute (i j k l : Fin 2) : ⁅(1 : Block (Mat α)) i j,(1 : Block (Mat α)) k l⁆ = 0 := by
  rw [Ring.lie_def,sub_eq_zero]
  simp only [Matrix.one_apply]
  split_ifs <;> simp

private theorem sharp_one : sharp (1 : Block (Mat α)) = 1 := by
  rw [sharp_apply]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp

/-- The rotation of an empty list. -/
def one (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (K : ℝ) : Rotor α K 0 where
  degree := 0
  coefficient := unitStart α
  scale _ := 1
  decay n := by
    rcases n with _ | n
    · change ‖flatten (1 : Block (Mat α))‖ ≤ _
      rw [map_one,norm_one]
      simp
    · change ‖flatten (0 : Block (Mat α))‖ ≤ _
      rw [map_zero,norm_zero]
      positivity
  unit := by
    change (flatten (1 : Block (Mat α)))ᴴ*flatten (1 : Block (Mat α)) = 1
    rw [map_one,conjTranspose_one,Matrix.one_mul]
  exchange v w i j k l := by
    rw [unitStart_value,unitStart_value,one_entry_commute,smul_zero,sub_self,smul_zero]
  crossing w := by
    rw [unitStart_value,unitStart_value,sharp_one,Matrix.one_mul,one_smul]
  scale_near w := by simp
  commutator := by
    change ‖⁅thA (r:=2) 0 (flatten (1 : Block (Mat α))),thA (r:=2) 1 (flatten (1 : Block (Mat α)))⁆‖ ≤ _
    simp only [map_one,Ring.lie_def,sub_self,norm_zero,mul_zero,le_refl]

theorem one_ribbon [Nonempty α] (K : ℝ) {κ : Type} [Fintype κ] [DecidableEq κ] (l : Sites κ) : (one α K).ribbon l = 1 := by
  have h (w : ℂ) : (one α K).at' w = 1 := unitStart_value w
  rw [ribbon]
  simp only [h,map_one]
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    cases b
    · change along _ l*1 = 1
      rw [ih,Matrix.one_mul]
    · change 1*along _ l = 1
      rw [ih,Matrix.one_mul]

/-- The rotation of an empty list commutes with everything. -/
theorem one_coefficient [Nonempty α] (K : ℝ) (n : ℕ) (i j : Fin 2) (F : Mat α) : Commute ((one α K).coefficient n i j) F := by
  rcases n with _ | n
  · change Commute ((1 : Block (Mat α)) i j) F
    rw [Matrix.one_apply]
    split_ifs
    · exact Commute.one_left F
    · exact Commute.zero_left F
  · exact Commute.zero_left F

/-- The coefficients of a product of rotations commute with a matrix that commutes with the coefficients of the factors. -/
theorem mul_coefficient [Nonempty α] {K δ δ' : ℝ} (G : Rotor α K δ) (H : Rotor α K δ') (h : G.Apart H) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {F : Mat α}
    (hG : ∀ n i j, Commute (G.coefficient n i j) F) (hH : ∀ n i j, Commute (H.coefficient n i j) F) (n : ℕ) (i j : Fin 2) :
    Commute ((G.mul H h hδ hδ').coefficient n i j) F := by
  change Commute (multiply G.coefficient H.coefficient G.degree H.degree n i j) F
  rw [multiply,Matrix.sum_apply]
  refine Commute.sum_left _ _ _ fun p _ => ?_
  rw [Matrix.mul_apply]
  exact Commute.sum_left _ _ _ fun k _ => (hG _ _ _).mul_left (hH _ _ _)

end Rotor
end Kpz.Yangian.Corrected

namespace Kpz.ThermalCorrected
variable {d n : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω]
open Fundamental Symmetric Strings

/-- Registers with commuting images in one algebra. -/
structure Registers (Ω ι : Type) [Fintype Ω] [DecidableEq Ω] where
  size : ι → ℕ
  put : ∀ i, Emb (SymIdx 2 (size i)) Ω
  apart : ∀ i j, i ≠ j → ∀ X Y, Commute (put i X) (put j Y)

namespace Registers
variable (R : Registers Ω ι)

/-- The matrices that commute with all the registers of a list. -/
def commutant (L : List ι) : Set (Mat Ω) := {F | ∀ i ∈ L, ∀ X, Commute (R.put i X) F}

theorem commutant_cons {i : ι} {L : List ι} {F : Mat Ω} (h : F ∈ R.commutant (i :: L)) : F ∈ R.commutant L :=
  fun j hj => h j (List.mem_cons_of_mem i hj)

theorem put_commutant {i : ι} {L : List ι} (h : i ∉ L) (X : Mat (SymIdx 2 (R.size i))) : R.put i X ∈ R.commutant L :=
  fun j hj Y => R.apart j i (fun hh => h (hh ▸ hj)) Y X

end Registers

/-- The rows of registers in chains of all lengths. -/
structure RegisterRows (R : Registers Ω ι) (d : ℕ) [NeZero d] (e : ℕ) (c : ℝ) where
  steps : ∀ i n, Steps (Joint (SymIdx 2 (R.size i)) d n)
  near : ∀ i n, NearRow (steps i n) e (c/R.size i)
  shift : ∀ i {n k o x y : ℕ}, o+k ≤ n → x ≤ y → y ≤ k → rowMatrix (steps i n) (o+x) (o+y) = pad n o (rowMatrix (steps i k) x y)
  positive : 0 ≤ c

/-- The embedding of a register commutes with the extension to a longer chain. -/
theorem extend_pad {κ : Type} [Fintype κ] [DecidableEq κ] (f : Emb κ Ω) {o k : ℕ} (ho : o+k ≤ n) (X : Joint κ d k) :
    extendStar (Cfg d n) f (pad n o X) = pad n o (extendStar (Cfg d k) f X) := by
  rw [register_expansion,register_expansion]
  simp only [map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pad_mul _ _ ho,pad_aux,pad_site,block_pad]

namespace RegisterRows
variable {R : Registers Ω ι} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c)

/-- The rows of a list of registers. The first register of the list is the last factor to act. -/
def list (n : ℕ) : List ι → Steps (Joint Ω d n)
  | [] => fun _ _ => 1
  | i :: L => fun l k => liftRow (R.put i) (P.steps i n) l k*list n L l k

theorem list_append (n : ℕ) (L L' : List ι) (l k : ℕ) : P.list n (L++L') l k = P.list n L l k*P.list n L' l k := by
  induction L with
  | nil => exact (one_mul _).symm
  | cons i L ih =>
    change _*P.list n (L++L') l k = _*P.list n L l k*_
    rw [ih,mul_assoc]

/-- The sum of the sizes of the joins of a list. -/
def load (_ : RegisterRows R d e c) (L : List ι) : ℝ := (L.map fun i => 2*(c/R.size i)).sum

theorem load_append (L L' : List ι) : P.load (L++L') = P.load L+P.load L' := by
  rw [load,List.map_append,List.sum_append]
  rfl

theorem load_nonneg (L : List ι) : 0 ≤ P.load L := List.sum_nonneg fun x hx => by
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp hx
  have := P.positive
  positivity

theorem listRow (n : ℕ) {L : List ι} (h : L.Nodup) : ListRow (P.list n L) e (P.load L) (R.commutant L) := by
  induction L with
  | nil => exact ListRow.nil e _
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp h
    have h₂ := (ih h₁.2).cons (P.load_nonneg L) (R.put i) (P.near i n) (div_nonneg P.positive (Nat.cast_nonneg _)) (R.put_commutant h₁.1)
      (fun F hF => R.commutant_cons hF) (fun F hF X => hF i List.mem_cons_self X)
    have h₃ : P.load (i :: L) = P.load L+2*(c/R.size i) := by
      rw [load,List.map_cons,List.sum_cons,add_comm]
      rfl
    rw [h₃]
    exact h₂

/-- The rows on an interval are the rows of a shorter chain. -/
theorem list_shift (L : List ι) {n k o x y : ℕ} (ho : o+k ≤ n) (hx : x ≤ y) (hy : y ≤ k) :
    (P.list n L (o+x) (o+y) : Joint Ω d n) = pad n o (P.list k L x y : Joint Ω d k) := by
  induction L with
  | nil => exact (pad_one).symm
  | cons i L ih =>
    change (liftRow (R.put i) (P.steps i n) (o+x) (o+y) : Joint Ω d n)*(P.list n L (o+x) (o+y) : Joint Ω d n) =
      pad n o ((liftRow (R.put i) (P.steps i k) x y : Joint Ω d k)*(P.list k L x y : Joint Ω d k))
    rw [ih,liftRow_eq,liftRow_eq,P.shift i ho hx hy,extend_pad _ ho,pad_mul _ _ ho]

end RegisterRows

namespace Registers
variable [Nonempty Ω] (R : Registers Ω ι) (z : ℝ)

/-- The rotation angle per unit spin of one register. -/
def rate (i : ι) : ℝ := (Rotor.length (R.size i/z) (R.size i))⁻¹

omit [Nonempty Ω] in
theorem rate_pos (i : ι) : 0 < R.rate z i := inv_pos.mpr (Rotor.length_pos _ _)

/-- The sum of the rates of a list. -/
def weight (L : List ι) : ℝ := (L.map (R.rate z)).sum

theorem weight_nonneg (L : List ι) : 0 ≤ R.weight z L := List.sum_nonneg fun x hx => by
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp hx
  exact (R.rate_pos z i).le

/-- The rotation of a list, together with the property that its entries commute with the other registers. -/
def rotorAux : (L : List ι) → L.Nodup → {G : Rotor Ω 64 (R.weight z L) // ∀ F ∈ R.commutant L, ∀ n i j, Commute (G.coefficient n i j) F}
  | [], _ => ⟨Rotor.one Ω 64,fun F _ n i j => Rotor.one_coefficient 64 n i j F⟩
  | i :: L, h =>
    let H := rotorAux L (List.nodup_cons.mp h).2
    let G := (Rotor.single (R.size i/z) (R.size i)).lift (R.put i)
    have ha : G.Apart H.1 := fun m n a b a' b' => (H.2 _ (R.put_commutant (List.nodup_cons.mp h).1 _) n a' b').symm
    ⟨G.mul H.1 ha (R.rate_pos z i).le (R.weight_nonneg z L),fun F hF n a b => Rotor.mul_coefficient G H.1 ha _ _
      (fun _ _ _ => hF i List.mem_cons_self _) (fun m a b => H.2 F (R.commutant_cons hF) m a b) n a b⟩

/-- The rotation matrix of a list of registers. -/
def rotor (L : List ι) (h : L.Nodup) : Rotor Ω 64 (R.weight z L) := (R.rotorAux z L h).1

theorem rotor_commute {L : List ι} (h : L.Nodup) {F : Mat Ω} (hF : F ∈ R.commutant L) (n : ℕ) (i j : Fin 2) :
    Commute ((R.rotor z L h).coefficient n i j) F := (R.rotorAux z L h).2 F hF n i j

end Registers

namespace RegisterRows
open StringAtlas
variable [Nonempty Ω]

theorem follows_one {ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)} (W : StringAtlas S J) {C : ℝ} :
    W.Follows (Rotor.one Ω 64) C 0 (1 : PairM Ω ω) := by
  refine ⟨norm_isometry (by rw [conjTranspose_one,Matrix.one_mul]),fun e => ⟨1,?_,?_⟩⟩
  · rw [sub_self,norm_zero,mul_zero,Real.exp_zero,sub_self]
  · rw [Rotor.one_ribbon,Matrix.one_mul,Matrix.mul_one,one_smul,sub_self,norm_zero,mul_zero]

end RegisterRows

namespace Registers
open StringAtlas
variable (R : Registers Ω ι)

/-- The product of matrices of the registers of a list. -/
def product {ω : Type} [Fintype ω] [DecidableEq ω] (M : ∀ i, PairM (SymIdx 2 (R.size i)) ω) : List ι → PairM Ω ω
  | [] => 1
  | i :: L => extendRect (R.put i) (M i)*product M L

/-- The product of the matrices of a list follows the rotation of the list if this is true for each register. -/
theorem product_follows [Nonempty Ω] (z : ℝ) {ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)} (W : StringAtlas S J) {C : ℝ}
    (hC : 0 ≤ C) {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (M : ∀ i, PairM (SymIdx 2 (R.size i)) ω) {L : List ι} (h : L.Nodup)
    (hL : ∀ i ∈ L, W.Follows (Rotor.single (R.size i/z) (R.size i)) C (ε i) (M i)) :
    W.Follows (R.rotor z L h) C (L.map ε).sum (R.product M L) := by
  induction L with
  | nil => exact RegisterRows.follows_one W
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp h
    have h₂ := ih h₁.2 fun j hj => hL j (List.mem_cons_of_mem i hj)
    have ha : ((Rotor.single (R.size i/z) (R.size i)).lift (R.put i)).Apart (R.rotor z L h₁.2) :=
      fun m n a b a' b' => (R.rotor_commute z h₁.2 (R.put_commutant h₁.1 _) n a' b').symm
    exact ((hL i List.mem_cons_self).lift (R.put i)).mul h₂ ha hC (R.rate_pos z i).le (R.weight_nonneg z L) (hε i)
      (List.sum_nonneg fun x hx => by
        obtain ⟨j,-,rfl⟩ := List.mem_map.mp hx
        exact hε j)

/-- Products after a renaming of the physical configurations. -/
theorem product_rename {ω ω' : Type} [Fintype ω] [DecidableEq ω] [Fintype ω'] [DecidableEq ω'] (g : ω' ≃ ω)
    (M : ∀ i, PairM (SymIdx 2 (R.size i)) ω) (L : List ι) :
    R.product (fun i => (M i).submatrix (Prod.map id g) (Prod.map id g)) L = (R.product M L).submatrix (Prod.map id g) (Prod.map id g) := by
  induction L with
  | nil =>
    change (1 : PairM Ω ω') = (1 : PairM Ω ω).submatrix _ _
    exact (Matrix.submatrix_one _ (Function.injective_id.prodMap g.injective)).symm
  | cons i L ih =>
    have h₁ : extendRect (R.put i) ((M i).submatrix (Prod.map id g) (Prod.map id g)) =
        (extendRect (R.put i) (M i)).submatrix (Prod.map id g) ((Equiv.refl Ω).prodCongr g) := rfl
    have h₂ : (R.product M L).submatrix (Prod.map id g) (Prod.map id g) =
        (R.product M L).submatrix ((Equiv.refl Ω).prodCongr g) (Prod.map id g) := rfl
    change extendRect (R.put i) ((M i).submatrix (Prod.map id g) (Prod.map id g))*R.product _ L =
      (extendRect (R.put i) (M i)*R.product M L).submatrix (Prod.map id g) (Prod.map id g)
    rw [ih,h₁,h₂,Matrix.submatrix_mul_equiv]

end Registers

/-- The rows of a list are products of the rows of the registers. -/
theorem RegisterRows.list_product {R : Registers Ω ι} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c) (m : ℕ) (L : List ι) (x y : ℕ) :
    (P.list m L x y : Joint Ω d m) = R.product (fun i => rowMatrix (P.steps i m) x y) L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (liftRow (R.put i) (P.steps i m) x y : Joint Ω d m)*(P.list m L x y : Joint Ω d m) = _
    rw [ih]
    rfl

end Kpz.ThermalCorrected
