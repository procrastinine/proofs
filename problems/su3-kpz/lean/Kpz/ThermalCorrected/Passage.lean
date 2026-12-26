import Kpz.ThermalCorrected.RowCut
import Kpz.YangianCorrected.RotorVector

/-!
# Long rows and operators on the registers

The part of a row between two sites is a product of rows on windows of a fixed length. An operator on the registers whose commutators with the entries of the rotor
are small therefore almost commutes with a long row, with a bound that is proportional to the length. The same decomposition shows how a long row rotates
four operators on two neighbouring sites that commute with the total spin when they are combined with a doublet.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Pencil Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

section Passage
variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {T : Steps (Joint α d n)} {w : ℕ}

variable (T) in
/-- The part of a row between two sites. -/
def passage (a b : ℕ) : Joint α d n := rowMatrix T 0 b*(rowMatrix T 0 a)ᴴ

theorem passage_unit (a b : ℕ) : passage T a b*(passage T a b)ᴴ = 1 ∧ (passage T a b)ᴴ*passage T a b = 1 := by
  have h₁ := rowMatrix_unit (T:=T) 0 a
  have h₂ := rowMatrix_unit (T:=T) 0 b
  rw [passage,conjTranspose_mul,conjTranspose_conjTranspose]
  constructor
  · calc _ = rowMatrix T 0 b*((rowMatrix T 0 a)ᴴ*rowMatrix T 0 a)*(rowMatrix T 0 b)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₁.2,Matrix.mul_one,h₂.1]
  · calc _ = rowMatrix T 0 a*((rowMatrix T 0 b)ᴴ*rowMatrix T 0 b)*(rowMatrix T 0 a)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₂.2,Matrix.mul_one,h₁.1]

theorem passage_comp (a b c : ℕ) : passage T b c*passage T a b = passage T a c := by
  rw [passage,passage,passage]
  calc _ = rowMatrix T 0 c*((rowMatrix T 0 b)ᴴ*rowMatrix T 0 b)*(rowMatrix T 0 a)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [(rowMatrix_unit (T:=T) 0 b).2,Matrix.mul_one]

theorem passage_self (a : ℕ) : passage T a a = 1 := (rowMatrix_unit (T:=T) 0 a).1

theorem passage_row (a b : ℕ) : passage T a b*rowMatrix T 0 a = rowMatrix T 0 b := by
  rw [passage,Matrix.mul_assoc,(rowMatrix_unit (T:=T) 0 a).2,Matrix.mul_one]

namespace RowSystem
variable (h : RowSystem T w)
include h

theorem passage_eq {o a b : ℕ} (ho : o+w ≤ a) (hb : a ≤ b) : passage T a b = rowMatrix T o b*(rowMatrix T o a)ᴴ :=
  h.quotient (Nat.zero_le o) ho hb

theorem passage_sites {a b : ℕ} (hb : a ≤ b) : OnSites (between n (a-w) b) (passage T a b) := by
  rcases Nat.le_total w a with hw | hw
  · rw [h.passage_eq (o:=a-w) (by omega) hb]
    exact (h.sites (by omega)).mul ((h.sites (by omega)).mono (between_mono le_rfl hb)).star
  · rw [Nat.sub_eq_zero_of_le hw]
    exact (h.sites (Nat.zero_le b)).mul ((h.sites (Nat.zero_le a)).mono (between_mono le_rfl hb)).star

end RowSystem
end Passage

section Seminorm
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A size of operators that does not change under multiplication by unitary matrices. -/
structure Size (N : Mat ι → ℝ) : Prop where
  add : ∀ X Y, N (X+Y) ≤ N X+N Y
  left : ∀ U X, U*Uᴴ = 1 → Uᴴ*U = 1 → N (U*X) = N X
  right : ∀ U X, U*Uᴴ = 1 → Uᴴ*U = 1 → N (X*U) = N X
  neg : ∀ X, N (-X) = N X
  zero : N 0 = 0

theorem Size.norm : Size (fun X : Mat ι => ‖X‖) where
  add := norm_add_le
  left U X h h' := by
    refine le_antisymm ?_ ?_
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (Rotor.norm_of_unit h'))
    · calc ‖X‖ = ‖Uᴴ*(U*X)‖ := by rw [← Matrix.mul_assoc,h',Matrix.one_mul]
        _ ≤ _ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by rw [l2_opNorm_conjTranspose]; exact Rotor.norm_of_unit h'))
  right U X h h' := by
    refine le_antisymm ?_ ?_
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Rotor.norm_of_unit h'))
    · calc ‖X‖ = ‖X*U*Uᴴ‖ := by rw [Matrix.mul_assoc,h,Matrix.mul_one]
        _ ≤ _ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (by rw [l2_opNorm_conjTranspose]; exact Rotor.norm_of_unit h'))
  neg := norm_neg
  zero := norm_zero

variable {N : Mat ι → ℝ} (hN : Size N)
include hN

/-- The commutator with a quotient of two unitary matrices. -/
theorem Size.quotient {U V F : Mat ι} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (hV : V*Vᴴ = 1 ∧ Vᴴ*V = 1) : N ⁅U*Vᴴ,F⁆ ≤ N ⁅U,F⁆+N ⁅V,F⁆ := by
  have h₁ : ⁅U*Vᴴ,F⁆ = ⁅U,F⁆*Vᴴ+-(U*(Vᴴ*(⁅V,F⁆*Vᴴ))) := by
    have h₂ : Vᴴ*(⁅V,F⁆*Vᴴ) = F*Vᴴ-Vᴴ*F := by
      rw [Ring.lie_def,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc F V,hV.1,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,hV.2,Matrix.one_mul]
    rw [h₂,Ring.lie_def,Ring.lie_def]
    noncomm_ring
  have hV' : Vᴴ*Vᴴᴴ = 1 ∧ Vᴴᴴ*Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hV.2,hV.1⟩
  rw [h₁]
  refine (hN.add _ _).trans ?_
  rw [hN.neg,hN.right _ _ hV'.1 hV'.2,hN.left _ _ hU.1 hU.2,hN.left _ _ hV'.1 hV'.2,hN.right _ _ hV'.1 hV'.2]

theorem Size.product {U V F : Mat ι} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (hV : V*Vᴴ = 1 ∧ Vᴴ*V = 1) : N ⁅U*V,F⁆ ≤ N ⁅U,F⁆+N ⁅V,F⁆ := by
  have h₁ : ⁅U*V,F⁆ = ⁅U,F⁆*V+U*⁅V,F⁆ := by
    rw [Ring.lie_def,Ring.lie_def,Ring.lie_def]
    noncomm_ring
  rw [h₁]
  refine (hN.add _ _).trans ?_
  rw [hN.right _ _ hV.1 hV.2,hN.left _ _ hU.1 hU.2]

omit hN in
theorem Size.hs [Nonempty ι] : Size (normalizedHS : Mat ι → ℝ) where
  add := normalizedHS_add_le
  left U X h h' := by
    have hU := Rotor.norm_of_unit h'
    have hU' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    refine le_antisymm ((Scatter.hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _) hU)) ?_
    calc normalizedHS X = normalizedHS (Uᴴ*(U*X)) := by rw [← Matrix.mul_assoc,h',Matrix.one_mul]
      _ ≤ _ := (Scatter.hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _) hU')
  right U X h h' := by
    have hU := Rotor.norm_of_unit h'
    have hU' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    refine le_antisymm ((Scatter.hs_mul_right _ _).trans (mul_le_of_le_one_right (normalizedHS_nonneg _) hU)) ?_
    calc normalizedHS X = normalizedHS (X*U*Uᴴ) := by rw [Matrix.mul_assoc,h,Matrix.mul_one]
      _ ≤ _ := (Scatter.hs_mul_right _ _).trans (mul_le_of_le_one_right (normalizedHS_nonneg _) hU')
  neg X := by
    rw [← neg_one_smul ℂ X,Scatter.hs_smul,norm_neg,norm_one,one_mul]
  zero := by simp [normalizedHS,hn]

end Seminorm

/-- The commutator with a long row is bounded by the commutators with rows on two windows. -/
theorem Size.passage {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {N : Joint α d n → ℝ} (hN : Size N) {T : Steps (Joint α d n)} {w m : ℕ} (h : RowSystem T w)
    (hm : w ≤ m) {F : Joint α d n} {c : ℝ} {a : ℕ} (ha : m ≤ a) :
    ∀ {b : ℕ}, a ≤ b → (∀ o, o+(m+1) ≤ b → N ⁅rowMatrix T o (o+(m+1)),F⁆ ≤ c ∧ N ⁅rowMatrix T o (o+m),F⁆ ≤ c) →
      N ⁅ThermalCorrected.passage T a b,F⁆ ≤ (b-a : ℕ)*(2*c) := by
  intro b hb
  induction b,hb using Nat.le_induction with
  | base =>
    intro _
    rw [passage_self,Ring.lie_def,Matrix.one_mul,Matrix.mul_one,sub_self,hN.zero,Nat.sub_self,Nat.cast_zero,zero_mul]
  | succ b hb ih =>
    intro hc
    have h₁ := ih fun o ho => hc o (by omega)
    rw [← passage_comp a b (b+1)]
    refine (hN.product (passage_unit _ _) (passage_unit _ _)).trans ?_
    rw [h.passage_eq (o:=b-m) (a:=b) (by omega) (Nat.le_succ b)]
    have h₂ := hc (b-m) (by omega)
    rw [show b-m+(m+1) = b+1 by omega,show b-m+m = b by omega] at h₂
    have h₃ := hN.quotient (F:=F) (rowMatrix_unit (T:=T) (b-m) (b+1)) (rowMatrix_unit (T:=T) (b-m) b)
    rw [show b+1-a = (b-a)+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith [h₂.1,h₂.2]

end Kpz.ThermalCorrected
