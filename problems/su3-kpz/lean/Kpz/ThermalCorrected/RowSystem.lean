import Kpz.ThermalCorrected.ChainSides
import Kpz.YangianCorrected.Windows

/-!
# Rows on intervals of a chain

The rows of a list of registers on the intervals of a chain have steps with a
bounded memory. The join of the rows on two neighbouring intervals is therefore exactly a matrix
on a fixed window. This describes how the coordinates at two cuts are related.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas

variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Rows with a bounded memory that act on the sites of their intervals. -/
structure RowSystem (T : Steps (Joint α d n)) (w : ℕ) : Prop where
  memory : Local T w
  support : ∀ l k, l ≤ k → OnSites (between n l k) (Window.row T l k : Joint α d n)

/-- The matrix of a row. -/
def rowMatrix (T : Steps (Joint α d n)) (l k : ℕ) : Joint α d n := Window.row T l k

variable {T : Steps (Joint α d n)} {w : ℕ}

theorem rowMatrix_unit (l k : ℕ) : rowMatrix T l k*(rowMatrix T l k)ᴴ = 1 ∧ (rowMatrix T l k)ᴴ*rowMatrix T l k = 1 :=
  ⟨Unitary.coe_mul_star_self (Window.row T l k),Unitary.coe_star_mul_self (Window.row T l k)⟩

theorem inverse_matrix (U : unitary (Joint α d n)) : ((U⁻¹ : unitary (Joint α d n)) : Joint α d n) = (U : Joint α d n)ᴴ := rfl

namespace RowSystem
variable (h : RowSystem T w)
include h

theorem sites {l k : ℕ} (hl : l ≤ k) : OnSites (between n l k) (rowMatrix T l k) := h.support l k hl

/-- The quotient of the rows on two intervals with the same first site does not depend on this site. -/
theorem quotient {l m a b : ℕ} (hl : l ≤ m) (hm : m+w ≤ a) (ha : a ≤ b) :
    rowMatrix T l b*(rowMatrix T l a)ᴴ = rowMatrix T m b*(rowMatrix T m a)ᴴ := by
  have k₁ (s : ℕ) (hs : s ≤ m) : Window.row T s b*(Window.row T s a)⁻¹ = Window.product (T m) a b := by
    rw [h.memory.split (hs) hm ha,mul_assoc,mul_inv_cancel,mul_one]
  have k₂ := (k₁ l hl).trans (k₁ m le_rfl).symm
  exact congrArg (fun U : unitary (Joint α d n) => (U : Joint α d n)) k₂

/-- A long row is the product of two rows and of the join on a window. -/
theorem split_row {l m a b : ℕ} (hl : l ≤ m) (hm : m+w ≤ a) (ha : a+w ≤ b) :
    rowMatrix T l b = rowMatrix T a b*(join T m a (a+w) : Joint α d n)*rowMatrix T l a := by
  have k₁ : Window.row T l b = Window.row T a b*join T m a (a+w)*Window.row T l a := by
    rw [← h.memory.join_exact hl hm ha,Window.join]
    group
  exact congrArg (fun U : unitary (Joint α d n) => (U : Joint α d n)) k₁

theorem join_sites {m a : ℕ} (hm : m ≤ a) : OnSites (between n m (a+w)) (join T m a (a+w) : Joint α d n) := by
  have h₁ : (join T m a (a+w) : Joint α d n) = (rowMatrix T a (a+w))ᴴ*rowMatrix T m (a+w)*(rowMatrix T m a)ᴴ := rfl
  rw [h₁]
  exact (((h.sites (Nat.le_add_right _ _)).mono (between_mono hm le_rfl)).star.mul (h.sites (by omega))).mul
    ((h.sites hm).mono (between_mono le_rfl (by omega))).star

end RowSystem

section Frame
variable {k l o : ℕ} [NeZero d] [Nonempty α] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ) {δ : ℝ}

/-- The rows on a window with a cut, as matrices on the window that follow a rotor. -/
structure RowFrame (G : Rotor α K δ) (T : Steps (Joint α d n)) (o : ℕ) (ho : o+(k+l) ≤ n) where
  pos : 0 < δ
  small : δ ≤ 1
  U : PairM α (Cfg d k × Cfg d l)
  V : PairM α (Cfg d k)
  R : PairM α (Cfg d l)
  follows : W.Follows G C (C*(δ*δ^h)) U
  first : W₁.Follows G C (C*(δ*δ^h)) V
  second : W₂.Follows G C (C*(δ*δ^h)) R
  whole : place α ho U = rowMatrix T o (o+(k+l))
  left : pad n o (V : Joint α d k) = rowMatrix T o (o+k)
  right : pad n (o+k) (R : Joint α d l) = rowMatrix T (o+k) (o+(k+l))

namespace RowFrame
variable {W₁ W₂ W K h C} {G : Rotor α K δ} {ho : o+(k+l) ≤ n} (F : RowFrame W₁ W₂ W K h C G T o ho)

/-- The frame of a window. -/
@[reducible] def frame : Frame W₁ W₂ W K h C where
  α := α
  δ := δ
  pos := F.pos
  small := F.small
  G := G
  U := F.U
  V := F.V
  R := F.R
  follows := F.follows
  first := F.first
  second := F.second
  unitary := by
    have h₁ := rowMatrix_unit (T:=T) o (o+(k+l))
    rw [← F.whole] at h₁
    have h₂ : (place α ho F.U)ᴴ = place α ho F.Uᴴ := (map_star (place α ho) F.U).symm
    rw [h₂,← map_mul,← map_mul,← map_one (place (d:=d) (k:=k) (l:=l) α ho)] at h₁
    exact ⟨place_injective ho h₁.1,place_injective ho h₁.2⟩
  unitary₁ := by
    have h₀ : o+k ≤ n := by omega
    have h₁ := rowMatrix_unit (T:=T) o (o+k)
    rw [← F.left,← pad_star,← pad_mul _ _ h₀,← pad_mul _ _ h₀,← pad_one (n:=n) (o:=o) (m:=k)] at h₁
    exact ⟨pad_inj h₀ h₁.1,pad_inj h₀ h₁.2⟩
  unitary₂ := by
    have h₀ : o+k+l ≤ n := by omega
    have h₁ := rowMatrix_unit (T:=T) (o+k) (o+(k+l))
    rw [← F.right,← pad_star,← pad_mul _ _ h₀,← pad_mul _ _ h₀,← pad_one (n:=n) (o:=o+k) (m:=l)] at h₁
    exact ⟨pad_inj h₀ h₁.1,pad_inj h₀ h₁.2⟩

/-- The join of the window in the chain. -/
theorem join_eq : chainJoin F.frame ho = (rowMatrix T (o+k) (o+(k+l)))ᴴ*rowMatrix T o (o+(k+l))*(rowMatrix T o (o+k))ᴴ := by
  have hs (X : PairM α (Cfg d k × Cfg d l)) : place α ho Xᴴ = (place α ho X)ᴴ := map_star (place α ho) X
  have h₁ : place α ho (amplify α (siteStar (Cfg d k) (Cfg d l)) F.R) = rowMatrix T (o+k) (o+(k+l)) := (place_second ho F.R).trans F.right
  have h₂ : place α ho (amplify α (auxStar (Cfg d k) (Cfg d l)) F.V) = rowMatrix T o (o+k) := (place_first ho F.V).trans F.left
  change place α ho ((amplify α (siteStar (Cfg d k) (Cfg d l)) F.R)ᴴ*F.U*(amplify α (auxStar (Cfg d k) (Cfg d l)) F.V)ᴴ) = _
  rw [map_mul,map_mul,hs,hs,h₁,h₂,F.whole]

/-- The turn of the window in the chain. -/
theorem turn_eq : chainTurn F.frame ho = rowMatrix T o (o+(k+l))*(rowMatrix T o (o+k))ᴴ := by
  have h₁ : chainEnd F.frame ho = rowMatrix T (o+k) (o+(k+l)) := (place_second ho F.R).trans F.right
  have h₂ := (rowMatrix_unit (T:=T) (o+k) (o+(k+l))).1
  rw [chainTurn,F.join_eq,h₁]
  calc _ = rowMatrix T (o+k) (o+(k+l))*(rowMatrix T (o+k) (o+(k+l)))ᴴ*rowMatrix T o (o+(k+l))*(rowMatrix T o (o+k))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₂,Matrix.one_mul]

end RowFrame
end Frame
end Kpz.ThermalCorrected
