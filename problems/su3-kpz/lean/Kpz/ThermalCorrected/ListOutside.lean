import Kpz.ThermalCorrected.ListStates
import Kpz.ThermalCorrected.Passage

/-!
# Rows and operators on other registers

An operator that commutes with the registers of a list, and that is on other sites, commutes with the rows of this list.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
variable {d n : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω]
open Fundamental Symmetric Strings

/-- A matrix that commutes with a unitary matrix commutes with its inverse. -/
theorem commute_adjoint {σ : Type} [Fintype σ] [DecidableEq σ] {U X : Mat σ} (hU : Uᴴ*U = 1) (h : Commute X U) : Commute X Uᴴ := by
  calc X*Uᴴ = Uᴴ*U*X*Uᴴ := by rw [hU,Matrix.one_mul]
    _ = Uᴴ*(X*U)*Uᴴ := by rw [h.eq]; simp only [Matrix.mul_assoc]
    _ = Uᴴ*X*(U*Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_eq_one_comm.mp hU,Matrix.mul_one]

namespace Registers
variable (R : Registers Ω ι)

/-- The operators that commute with the registers of a list. -/
def Free (L : List ι) (X : Joint Ω d n) : Prop := ∀ i ∈ L, ∀ F, Commute X (auxHom Ω (Cfg d n) (R.put i F))

namespace Free
variable {R} {L L' : List ι} {X Y : Joint Ω d n}

theorem mul (h : R.Free L X) (h' : R.Free L Y) : R.Free L (X*Y) := fun i hi F => (h i hi F).mul_left (h' i hi F)

theorem add (h : R.Free L X) (h' : R.Free L Y) : R.Free L (X+Y) := fun i hi F => (h i hi F).add_left (h' i hi F)

theorem sub (h : R.Free L X) (h' : R.Free L Y) : R.Free L (X-Y) := fun i hi F => (h i hi F).sub_left (h' i hi F)

theorem sum {κ : Type*} (s : Finset κ) {f : κ → Joint Ω d n} (h : ∀ x ∈ s, R.Free L (f x)) : R.Free L (∑ x ∈ s, f x) :=
  fun i hi F => Commute.sum_left _ _ _ fun x hx => h x hx i hi F

theorem smul (h : R.Free L X) (c : ℂ) : R.Free L (c•X) := fun i hi F => (h i hi F).smul_left c

theorem star (h : R.Free L X) : R.Free L Xᴴ := fun i hi F => by
  have e := congrArg conjTranspose (h i hi Fᴴ).eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom,← star_adj,conjTranspose_conjTranspose] at e
  exact e.symm

theorem turn (h : R.Free L X) (h' : R.Free L Y) : R.Free L (turnBy X Y) := (h.mul h').mul h.star

theorem mono (h : R.Free L X) (hL : ∀ i ∈ L', i ∈ L) : R.Free L' X := fun i hi F => h i (hL i hi) F

theorem append (h : R.Free L X) (h' : R.Free L' X) : R.Free (L++L') X := fun i hi F => (List.mem_append.mp hi).elim (h i · F) (h' i · F)

theorem site (Z : Obs d n) : R.Free L (siteHom Ω (Cfg d n) Z) := fun _ _ F => (aux_site_comm (R.put _ F) Z).symm

theorem aux {F : Mat Ω} (h : F ∈ R.commutant L) : R.Free L (auxHom Ω (Cfg d n) F) := fun i hi X => ((h i hi X).symm.map (auxHom Ω (Cfg d n)))

end Free
end Registers

namespace RegisterRows
variable {R : Registers Ω ι} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c)
open Registers

/-- The rows of a list do not use the other registers. -/
theorem list_free {L L' : List ι} (hL : L.Nodup) (h : ∀ i ∈ L', i ∉ L) (l k : ℕ) : R.Free L' (P.list n L l k : Joint Ω d n) :=
  fun _ hi F => (P.listRow n hL).outside l k _ (R.put_commutant (h _ hi) F)

/-- An operator on other registers and on other sites commutes with the products of the rows of a list. -/
theorem list_apart (L : List ι) {X : Joint Ω d n} (hX : R.Free L X) {A : Finset (Fin n)} (hA : OnSites A X) {l k : ℕ} (hl : l ≤ k) (hd : Disjoint (between n l k) A) :
    Commute X (P.list n L l k : Joint Ω d n) := by
  induction L with
  | nil => exact Commute.one_right X
  | cons i L ih =>
    refine Commute.mul_right ?_ (ih (hX.mono fun j hj => List.mem_cons_of_mem i hj))
    exact separate_commute (R.put i) hd ((P.near i n).toRowSystem.sites hl) hA fun F => hX i List.mem_cons_self F

variable {P} in
theorem short_step (h : ℕ) (L : List ι) {l k : ℕ} (hl : l ≤ k) : rowMatrix (P.short h n L) l (k+1) =
    (P.list (n+1) L (max l (k-(h+2)*e)) (k+1) : Joint Ω d (n+1))*(P.list (n+1) L (max l (k-(h+2)*e)) k : Joint Ω d (n+1))ᴴ*rowMatrix (P.short h n L) l k :=
  congrArg Subtype.val (Window.row_step (P.short h n L) hl)

theorem short_free (h : ℕ) {L L' : List ι} (hL : L.Nodup) (hL' : ∀ i ∈ L', i ∉ L) {l k : ℕ} (hl : l ≤ k) : R.Free L' (rowMatrix (P.short h n L) l k) := by
  induction k,hl using Nat.le_induction with
  | base =>
    rw [rowMatrix,Window.row,Window.product_empty _ le_rfl]
    exact fun _ _ _ => Commute.one_left _
  | succ k hl ih =>
    rw [short_step h L hl]
    exact ((P.list_free hL hL' _ _).mul (P.list_free hL hL' _ _).star).mul ih

/-- An operator on other registers and on other sites commutes with the rows of a list. -/
theorem short_apart (h : ℕ) (L : List ι) {X : Joint Ω d (n+1)} (hX : R.Free L X) {A : Finset (Fin (n+1))} (hA : OnSites A X) {l k : ℕ} (hl : l ≤ k)
    (hd : Disjoint (between (n+1) l k) A) : Commute X (rowMatrix (P.short h n L) l k) := by
  induction k,hl using Nat.le_induction with
  | base =>
    rw [rowMatrix,Window.row,Window.product_empty _ le_rfl]
    exact Commute.one_right X
  | succ k hl ih =>
    rw [short_step h L hl]
    have h₁ : l ≤ max l (k-(h+2)*e) ∧ max l (k-(h+2)*e) ≤ k := ⟨le_max_left _ _,max_le hl (Nat.sub_le _ _)⟩
    have k₁ : Commute X (P.list (n+1) L (max l (k-(h+2)*e)) (k+1) : Joint Ω d (n+1)) :=
      P.list_apart L hX hA (by omega) (hd.mono_left (between_mono h₁.1 le_rfl))
    have k₂ : Commute X (P.list (n+1) L (max l (k-(h+2)*e)) k : Joint Ω d (n+1)) :=
      P.list_apart L hX hA h₁.2 (hd.mono_left (between_mono h₁.1 (Nat.le_succ k)))
    exact (k₁.mul_right (commute_adjoint (Unitary.coe_star_mul_self _) k₂)).mul_right (ih (hd.mono_left (between_mono le_rfl (Nat.le_succ k))))

theorem between_apart {a b a' b' : ℕ} (h : b ≤ a' ∨ b' ≤ a) : Disjoint (between (n+1) a b) (between (n+1) a' b') := by
  rw [disjoint_left]
  intro j hj hj'
  rw [mem_between] at hj hj'
  omega

/-- The same for the part of a row between two sites. -/
theorem passage_apart (h : ℕ) {L : List ι} (hL : L.Nodup) {X : Joint Ω d (n+1)} (hX : R.Free L X) {x y : ℕ} (hA : X ∈ box Ω d (n+1) x y) {a b : ℕ} (hb : a ≤ b)
    (hd : b ≤ x ∨ y ≤ a-(h+2)*e) : Commute X (passage (P.short h n L) a b) := by
  have hT := (P.listRow (n+1) hL).system ((h+2)*e)
  have hu (l k : ℕ) := (rowMatrix_unit (T:=P.short h n L) l k).2
  rcases Nat.le_total ((h+2)*e) a with hw | hw
  · rw [show passage (P.short h n L) a b = _ from hT.passage_eq (o:=a-(h+2)*e) (by omega) hb]
    exact (P.short_apart h L hX hA (by omega) (between_apart (by omega))).mul_right
      (commute_adjoint (hu _ _) (P.short_apart h L hX hA (by omega) (between_apart (by omega))))
  · exact (P.short_apart h L hX hA (by omega) (between_apart (by omega))).mul_right
      (commute_adjoint (hu _ _) (P.short_apart h L hX hA (by omega) (between_apart (by omega))))

theorem passage_free (h : ℕ) {L L' : List ι} (hL : L.Nodup) (hL' : ∀ i ∈ L', i ∉ L) (a b : ℕ) : R.Free L' (passage (P.short h n L) a b) :=
  (P.short_free h hL hL' (Nat.zero_le b)).mul (P.short_free h hL hL' (Nat.zero_le a)).star

end RegisterRows
end Kpz.ThermalCorrected
