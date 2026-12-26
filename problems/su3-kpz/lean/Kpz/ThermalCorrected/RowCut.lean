import Kpz.ThermalCorrected.CutExchange

/-!
# The algebras of different cuts

A list of registers passes through a chain. For each cut there are the operators on
the registers and the sites before the cut, and the operators that become operators on the registers and the
sites after the cut when the registers have passed. In the coordinates of a cut, these two
families are the images of the projections on the past and on the future. The future of a later cut is contained in the image of the far
projection.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas

variable {d n : ℕ}

section Carry
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem turn_undo {U : Matrix ι ι ℂ} (h : Uᴴ*U = 1) (X : Matrix ι ι ℂ) : Uᴴ*turnBy U X*U = X := by
  have := turnBy_remove h X
  rwa [turnBy,conjTranspose_conjTranspose] at this

theorem turn_redo {U : Matrix ι ι ℂ} (h : U*Uᴴ = 1) (X : Matrix ι ι ℂ) : turnBy U (Uᴴ*X*U) = X := by
  have := turnBy_restore h X
  rwa [turnBy.eq_def Uᴴ,conjTranspose_conjTranspose] at this

end Carry

section Algebras
variable {α : Type} [Fintype α] [DecidableEq α] {T : Steps (Joint α d n)} {w : ℕ}

theorem turn_box {a b : ℕ} {U X : Joint α d n} (hU : U ∈ box α d n a b) (hX : X ∈ box α d n a b) : turnBy U X ∈ box α d n a b :=
  (OnSites.mul hU hX).mul (OnSites.star hU)

/-- For a unitary matrix of the box, the condition can be tested after the conjugation. -/
theorem turn_box_iff {a b : ℕ} {U X : Joint α d n} (hU : U ∈ box α d n a b) (h : Uᴴ*U = 1) :
    turnBy U X ∈ box α d n a b ↔ X ∈ box α d n a b := by
  refine ⟨fun hX => ?_,turn_box hU⟩
  rw [← turnBy_remove h X]
  exact turn_box (OnSites.star hU) hX

variable (T) in
/-- The operators that act after a cut when the registers have passed the chain. -/
def Later (x : ℕ) (X : Joint α d n) : Prop := turnBy (rowMatrix T 0 n) X ∈ box α d n x n

/-- An operator of the registers and the first sites in the coordinates of a cut. -/
theorem RowSystem.earlier_iff (h : RowSystem T w) {x : ℕ} {X : Joint α d n} :
    turnBy (rowMatrix T 0 x) X ∈ box α d n 0 x ↔ X ∈ box α d n 0 x :=
  turn_box_iff (h.sites (Nat.zero_le x)) (rowMatrix_unit (T:=T) 0 x).2

theorem Later.mono {x y : ℕ} (h : x ≤ y) {X : Joint α d n} (hX : Later T y X) : Later T x X := box_mono h le_rfl hX

/-- An operator after a cut, in the coordinates of the cut. -/
theorem RowSystem.later_iff (h : RowSystem T w) {m x : ℕ} (hm : m+w ≤ x) (hx : x+w ≤ n) {X : Joint α d n} :
    Later T x X ↔ turnBy (join T m x (x+w) : Joint α d n) (turnBy (rowMatrix T 0 x) X) ∈ box α d n x n := by
  rw [Later,h.split_row (Nat.zero_le m) hm hx,← turnBy_comp,← turnBy_comp,turn_box_iff (h.sites (by omega)) (rowMatrix_unit (T:=T) x n).2]

end Algebras

section Inner
variable [NeZero d] {l : ℕ} {S : Triple (Mat (Cfg d l))}

/-- The measured operators act on the first sites of a window. -/
def Inner {ω : Type} [Fintype ω] [DecidableEq ω] {T : Triple (Mat ω)} (p : Sensor T S) (r : ℕ) : Prop := ∀ i, ∀ j : Fin l, r ≤ j.val → (siteMU j).Comm (p.D i)

theorem comm_star {X : Obs d n} {j : Fin n} (h : (siteMU j).Comm X) : (siteMU j).Comm Xᴴ := by
  intro a b
  have h₁ := congrArg conjTranspose (h b a)
  have h₂ (a b : Fin d) : ((siteMU j).E a b)ᴴ = (siteMU j).E b a := by
    change (loc j (eu a b))ᴴ = loc j (eu b a)
    rw [conjTranspose_loc]
    congr 1
    ext i j
    simp only [eu_apply,conjTranspose_apply]
    split_ifs <;> simp_all
  rw [conjTranspose_mul,conjTranspose_mul,h₂] at h₁
  exact h₁.symm

theorem pad_comm {o r : ℕ} (ho : o+l ≤ n) {X : Obs d l} (h : ∀ j : Fin l, r ≤ j.val → (siteMU j).Comm X) {j : Fin n} (hj : o+r ≤ j.val) :
    (siteMU j).Comm (padL d 0 n o l X) := by
  by_cases hj' : j.val < o+l
  · intro a b
    let i : Fin l := ⟨j.val-o,by omega⟩
    have h₁ : (siteMU j).E a b = padL d 0 n o l (loc i (eu a b)) := (padL_loc ho 0 i j (by simp only [i]; omega) _).symm
    rw [h₁,← padL_mul ho,← padL_mul ho]
    exact congrArg _ (h i (by simp only [i]; omega) a b)
  · exact pad_before X j (by omega)

end Inner

theorem energyBefore_herm [NeZero d] (η : Bond d) (n p : ℕ) : (energyBefore η n p)ᴴ = energyBefore η n p := bondEnergy_herm η _

section Cut
variable {k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀} {K : ℝ} {h : ℕ} {C δ : ℝ}
  (η : Bond d) {p : Sensor S₁ S₂} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {T : Steps (Joint α d (n+1))} {w o : ℕ}
  {G : Rotor α K δ} {ho : o+(k+l) ≤ n+1} (F : RowFrame W₁ W₂ W K h C G T o ho)

variable (T w k l o) in
/-- The join of the rows at the end of a window. -/
def endJoin : Joint α d (n+1) := (join T (o+(k+l)-w) (o+(k+l)) (o+(k+l)+w) : Joint α d (n+1))

theorem endTurn (hT : RowSystem T w) (hw : w ≤ l) (hp : Inner p (l-w)) :
    EndTurn F.frame p o (k+l+w) (endJoin k l T w o) := by
  have hs : OnSites (between (n+1) (o+(k+l)-w) (o+(k+l)+w)) (endJoin k l T w o) := hT.join_sites (Nat.sub_le _ _)
  have hc (X : Obs d l) (hX : ∀ j : Fin l, l-w ≤ j.val → (siteMU j).Comm X) :
      Commute (endJoin k l T w o) (siteHom α (Cfg d (n+1)) (padL d 0 (n+1) (o+k) l X)) :=
    hs.commute_physical fun j hj => pad_comm (by omega) hX (by rw [mem_between] at hj; omega)
  exact {
    sites := hs.mono (between_mono (by omega) (by omega))
    unit := ⟨Unitary.coe_mul_star_self _,Unitary.coe_star_mul_self _⟩
    pointer := fun i => ⟨hc _ (hp i),hc _ fun j hj => comm_star (hp i j hj)⟩ }

variable (hT : RowSystem T w) (hw : w ≤ l) (hw' : w ≤ k) (hp : Inner p (l-w)) (β : ℝ)

/-- The projections of the cut in a window of a row system. -/
def rowSides : Sides F.frame p (reference η α n o (o+(k+l+w))) β :=
  cutSides W₁ W₂ W K h C η p F.frame ho (Nat.le_add_right _ _) (endTurn F hT hw hp) β

/-- The past of a cut. -/
theorem past_iff {X : Joint α d (n+1)} : (rowSides η F hT hw hp β).past (turnBy (rowMatrix T 0 (o+k)) X) = turnBy (rowMatrix T 0 (o+k)) X ↔
    X ∈ box α d (n+1) 0 (o+k) := by
  rw [← hT.earlier_iff,rowSides,cutSides_past]
  exact ⟨fun h => h ▸ siteMean_sites _ _ _ _,fun h => siteMean_self (bondEnergy_herm η _) h⟩

include hw' in
/-- The future of a cut. -/
theorem future_iff {X : Joint α d (n+1)} : (rowSides η F hT hw hp β).future (turnBy (rowMatrix T 0 (o+k)) X) = turnBy (rowMatrix T 0 (o+k)) X ↔
    Later T (o+k) X := by
  have h₁ : chainJoin F.frame ho = (join T o (o+k) (o+k+w) : Joint α d (n+1)) := by
    rw [F.join_eq,← hT.memory.join_exact le_rfl (by omega : o+w ≤ o+k) (by omega : o+k+w ≤ o+(k+l))]
    rfl
  have h₂ := chainJoin_unit F.frame ho
  rw [hT.later_iff (by omega : o+w ≤ o+k) (by omega),rowSides,cutSides_future,← h₁]
  set J := chainJoin F.frame ho
  set Y := turnBy (rowMatrix T 0 (o+k)) X
  rw [Mean.turn_apply]
  change Jᴴ*siteMean _ _ β (turnBy J Y)*J = Y ↔ turnBy J Y ∈ _
  constructor
  · intro h
    have h₃ : turnBy J Y = siteMean (between (n+1) (o+k) (n+1)) (energyBefore η n o) β (turnBy J Y) := by
      conv_lhs => rw [← h]
      exact turn_redo h₂.1 _
    rw [h₃]
    exact siteMean_sites _ _ _ _
  · intro h
    rw [siteMean_self (energyBefore_herm η n o) h]
    exact turn_undo h₂.2 Y

include hw' in
/-- The future of a later cut is contained in the image of the far projection. -/
theorem far_fixed (hn : o+(k+l)+w ≤ n+1) {X : Joint α d (n+1)} (hX : Later T (o+(k+l)) X) :
    (rowSides η F hT hw hp β).far (turnBy (rowMatrix T 0 (o+k)) X) = turnBy (rowMatrix T 0 (o+k)) X := by
  rw [hT.later_iff (m:=o+(k+l)-w) (by omega) hn] at hX
  have h₁ : rowMatrix T 0 (o+(k+l)) = chainTurn F.frame ho*rowMatrix T 0 (o+k) := by
    have h₂ := (rowMatrix_unit (T:=T) 0 (o+k)).2
    rw [F.turn_eq,← hT.quotient (Nat.zero_le o) (by omega : o+w ≤ o+k) (by omega),Matrix.mul_assoc,h₂,Matrix.mul_one]
  have hu := far_unit F.frame ho (endTurn F hT hw hp).unit
  rw [rowSides,cutSides_far]
  rw [h₁,← turnBy_comp,turnBy_comp] at hX
  set Y := turnBy (rowMatrix T 0 (o+k)) X
  change turnBy (endJoin k l T w o*chainTurn F.frame ho) Y ∈ _ at hX
  rw [Mean.turn_apply]
  change (endJoin k l T w o*chainTurn F.frame ho)ᴴ*siteMean _ _ β (turnBy (endJoin k l T w o*chainTurn F.frame ho) Y)*_ = Y
  rw [siteMean_self (energyBefore_herm η n o) hX]
  exact turn_undo hu.2 Y

end Cut
end Kpz.ThermalCorrected
