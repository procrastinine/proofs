import Kpz.ThermalCorrected.Passage

/-!
# Rows that follow a rotor at every site

A row field is a system of rows such that the rows on all windows of two fixed lengths follow the same rotor. Long rows of a row field almost commute with
the entries of the rotor and with the operators on the registers that almost commute with these entries. They rotate
a block of four operators on two neighbouring sites.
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

variable {d m : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ)

/-- Rows that follow a rotor on all windows of two lengths. -/
structure RowField {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} (G : Rotor α K δ) (T : Steps (Joint α d n)) (w : ℕ) : Prop where
  rows : RowSystem T w
  pos : 0 < δ
  small : δ ≤ 1
  frame : ∀ o (ho : o+(m+1) ≤ n), Nonempty (RowFrame W₁ W₂ W K h C G T o ho)

/-- The size of the commutators of an operator with the entries of a rotor. -/
def wobble {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} (G : Rotor α K δ) (F : Mat α) : ℝ := Rotor.drift F (G.at' 0)+δ^h*normalizedHS F

theorem wobble_nonneg {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} (hδ : 0 ≤ δ) (G : Rotor α K δ) (F : Mat α) : 0 ≤ wobble K h G F :=
  add_nonneg (Rotor.drift_nonneg _ _) (mul_nonneg (pow_nonneg hδ _) (normalizedHS_nonneg _))

theorem image_lie {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : Mat ι →⋆ₐ[ℂ] Mat κ) {U F : Mat ι} {U' F' : Mat κ} (hU : f U = U') (hF : f F = F') :
    ⁅U',F'⁆ = f ⁅U,F⁆ := by
  rw [Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul,hU,hF]

/-- Operators on the first part of a window as operators of the chain. -/
def placeLeft {n o : ℕ} (α : Type) [Fintype α] [DecidableEq α] (h : o+m ≤ n) : PairM α (Cfg d m) →⋆ₐ[ℂ] Joint α d n := amplify α (Experiment.padStar h 0)

/-- Long rows almost commute with the entries of the rotor and with operators on the registers. -/
theorem field_commute (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ}
    {T : Steps (Joint α d n)} {w : ℕ}, RowField W₁ W₂ W K h C G T w → w ≤ m → ∀ {a b : ℕ}, m ≤ a → a ≤ b → b ≤ n →
      (∀ i j, ‖⁅passage T a b,auxHom α (Cfg d n) (G.at' 0 i j)⁆‖ ≤ (b-a : ℕ)*(A*δ)) ∧
      (∀ F, normalizedHS ⁅passage T a b,auxHom α (Cfg d n) F⁆ ≤ (b-a : ℕ)*(A*wobble K h G F)) ∧
      ∀ o, o+(m+1) ≤ n → ∀ i j, ‖⁅rowMatrix T o (o+(m+1)),auxHom α (Cfg d n) (G.at' 0 i j)⁆‖ ≤ A*δ := by
  obtain ⟨A₁,hA₁,h₁⟩ := W₁.follows_commute hK hC
  obtain ⟨A₂,hA₂,h₂⟩ := W.follows_commute hK hC
  obtain ⟨A₃,hA₃,h₃⟩ := StringAtlas.register_commute (W:=W₁) (h:=h) hC hK
  obtain ⟨A₄,hA₄,h₄⟩ := StringAtlas.register_commute (W:=W) (h:=h) hC hK
  let A := (A₁+A₂)*(1+C)+A₃+A₄
  have hA : A₁*(1+C) ≤ A ∧ A₂*(1+C) ≤ A ∧ A₃ ≤ A ∧ A₄ ≤ A := by
    have k₁ : 0 ≤ A₁*(1+C) := by positivity
    have k₂ : 0 ≤ A₂*(1+C) := by positivity
    simp only [A]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  refine ⟨2*A,by positivity,fun {n α} _ _ _ {δ G T w} R hw {a b} ha hb hn => ?_⟩
  have hδ := R.pos
  have hε : 0 ≤ C*(δ*δ^h) := by positivity
  have hε' : δ+C*(δ*δ^h) ≤ (1+C)*δ := by
    have : δ*δ^h ≤ δ := mul_le_of_le_one_right hδ.le (pow_le_one₀ hδ.le R.small)
    nlinarith
  have hl (o : ℕ) (ho : o+(m+1) ≤ n) (i j : Fin 2) : ‖⁅rowMatrix T o (o+(m+1)),auxHom α (Cfg d n) (G.at' 0 i j)⁆‖ ≤ A*δ := by
    obtain ⟨F⟩ := R.frame o ho
    rw [image_lie (place α ho) F.whole (place_aux _ _),← norm_neg,← map_neg,lie_skew]
    refine (NonUnitalStarAlgHom.norm_apply_le (place α ho) _).trans ((h₂ G hδ.le R.small hε F.follows i j).trans ?_)
    exact (mul_le_mul_of_nonneg_left hε' hA₂).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hA.2.1 hδ.le)
  refine ⟨fun i j => ?_,fun F => ?_,fun o ho i j => (hl o ho i j).trans ?_⟩
  · rw [show ((b-a : ℕ):ℝ)*(2*A*δ) = (b-a : ℕ)*(2*(A*δ)) by ring]
    refine Size.norm.passage R.rows hw ha hb fun o ho => ?_
    obtain ⟨F⟩ := R.frame o (ho.trans hn)
    constructor
    · exact hl o (ho.trans hn) i j
    · have ho' : o+m ≤ n := by omega
      rw [image_lie (placeLeft α ho') F.left (pad_aux _),← norm_neg,← map_neg,lie_skew]
      refine (NonUnitalStarAlgHom.norm_apply_le (placeLeft α ho') _).trans ((h₁ G hδ.le R.small hε F.first i j).trans ?_)
      exact (mul_le_mul_of_nonneg_left hε' hA₁).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hA.1 hδ.le)
  · have hz := wobble_nonneg K h hδ.le G F
    rw [show ((b-a : ℕ):ℝ)*(2*A*wobble K h G F) = (b-a : ℕ)*(2*(A*wobble K h G F)) by ring]
    refine Size.hs.passage R.rows hw ha hb fun o ho => ?_
    obtain ⟨L⟩ := R.frame o (ho.trans hn)
    let x : Probe K h := ⟨α,δ,R.pos,R.small,G,F⟩
    constructor
    · rw [image_lie (place α (ho.trans hn)) L.whole (place_aux _ _),normalizedHS_hom]
      exact (h₄ x L.U L.follows).trans (mul_le_mul_of_nonneg_right hA.2.2.2 hz)
    · have ho' : o+m ≤ n := by omega
      rw [image_lie (placeLeft α ho') L.left (pad_aux _),normalizedHS_hom]
      exact (h₃ x L.V L.first).trans (mul_le_mul_of_nonneg_right hA.2.2.1 hz)
  · have : 0 ≤ A*δ := (norm_nonneg _).trans (hl o ho i j)
    linarith

section Turn
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem turn_fixed {U X : Mat ι} (hU : U*Uᴴ = 1) (h : Commute U X) : turnBy U X = X := by
  rw [turnBy,h.eq,Matrix.mul_assoc,hU,Matrix.mul_one]

/-- The change of an operator under a unitary matrix is a commutator. -/
theorem turn_change_lie [Nonempty ι] {N : Mat ι → ℝ} (hN : Size N) {U : Mat ι} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (X : Mat ι) :
    N (turnBy U X-X) = N ⁅U,X⁆ ∧ N (turnBy Uᴴ X-X) = N ⁅U,X⁆ := by
  have h₁ : turnBy U X-X = ⁅U,X⁆*Uᴴ := by rw [turnBy,Ring.lie_def,Matrix.sub_mul,Matrix.mul_assoc X,hU.1,Matrix.mul_one]
  have h₂ : turnBy Uᴴ X-X = -(Uᴴ*⁅U,X⁆) := by
    rw [turnBy,Ring.lie_def,Matrix.mul_sub,conjTranspose_conjTranspose,← Matrix.mul_assoc Uᴴ U,hU.2,Matrix.one_mul,Matrix.mul_assoc]
    abel
  have hU' : Uᴴ*Uᴴᴴ = 1 ∧ Uᴴᴴ*Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hU.2,hU.1⟩
  exact ⟨by rw [h₁,hN.right _ _ hU'.1 hU'.2],by rw [h₂,hN.neg,hN.left _ _ hU'.1 hU'.2]⟩

/-- The commutator with a matrix of a rotation. -/
theorem lie_wheel {U A B : Mat ι} {a : ℝ} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (h₁ : ‖⁅U,A⁆‖ ≤ a) (h₂ : ‖⁅U,B⁆‖ ≤ a) :
    ‖⁅U,Aᴴ*B⁆‖ ≤ 2*a ∧ ‖⁅U,A*Bᴴ⁆‖ ≤ 2*a := by
  have hs (X : Mat ι) : ‖⁅U,Xᴴ⁆‖ = ‖⁅U,X⁆‖ := by
    have k₁ : ⁅U,Xᴴ⁆ = U*(⁅U,X⁆)ᴴ*U := by
      rw [Ring.lie_def,Ring.lie_def,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc U Uᴴ,hU.1,Matrix.one_mul,
        Matrix.mul_assoc U (Xᴴ*Uᴴ),Matrix.mul_assoc Xᴴ,hU.2,Matrix.mul_one]
    rw [k₁]
    exact ((Size.norm.right U _ hU.1 hU.2).trans (Size.norm.left U _ hU.1 hU.2)).trans (l2_opNorm_conjTranspose _)
  have hp (X Y : Mat ι) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (h₁ : ‖⁅U,X⁆‖ ≤ a) (h₂ : ‖⁅U,Y⁆‖ ≤ a) : ‖⁅U,X*Y⁆‖ ≤ 2*a := by
    have k₁ : ⁅U,X*Y⁆ = ⁅U,X⁆*Y+X*⁅U,Y⁆ := by
      rw [Ring.lie_def,Ring.lie_def,Ring.lie_def]
      noncomm_ring
    rw [k₁,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hY).trans h₁)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans h₂)
  constructor
  · exact hp Aᴴ B ((l2_opNorm_conjTranspose A).trans_le hA) hB ((hs A).trans_le h₁) h₂
  · exact hp A Bᴴ hA ((l2_opNorm_conjTranspose B).trans_le hB) h₁ ((hs B).trans_le h₂)

/-- The sum over the entries of a rotation when the coefficients change by a small amount. -/
theorem wheel_change {I : Type*} (s : Finset I) (R R' X : I → Mat ι) {a B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖R' i-R i‖ ≤ a) (hX : ∀ i ∈ s, ‖X i‖ ≤ B) :
    ‖∑ i ∈ s, R' i*X i-∑ i ∈ s, R i*X i‖ ≤ s.card*(a*B) ∧ ‖∑ i ∈ s, X i*R' i-∑ i ∈ s, X i*R i‖ ≤ s.card*(a*B) := by
  constructor
  · rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun i hi => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
    rw [← Matrix.sub_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (h i hi) (hX i hi) (norm_nonneg _) ((norm_nonneg _).trans (h i hi)))
  · rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun i hi => ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
    rw [← Matrix.mul_sub,mul_comm a B]
    exact (norm_mul_le _ _).trans (mul_le_mul (hX i hi) (h i hi) (norm_nonneg _) hB)

theorem turnBy_sum {I : Type*} (s : Finset I) (U : Mat ι) (X : I → Mat ι) : turnBy U (∑ i ∈ s, X i) = ∑ i ∈ s, turnBy U (X i) := by
  simp only [turnBy,Matrix.mul_sum,Matrix.sum_mul]

/-- A rotation of operators on a window by the middle one of three unitary matrices. The first and the last of them commute with the operators. -/
theorem turn_through {I : Type*} [Fintype I] {z V q Y : Mat ι} {R R' X : I → Mat ι} {a B e : ℝ} (hz : z*zᴴ = 1 ∧ zᴴ*z = 1) (hq : q*qᴴ = 1 ∧ qᴴ*q = 1)
    (hB : 0 ≤ B) (hX : ∀ i, ‖X i‖ ≤ B) (hzX : ∀ i, Commute z (X i)) (hqX : ∀ i, Commute q (X i)) (hzY : Commute z Y) (hqY : Commute q Y) :
    (‖turnBy V Y-∑ i, R i*X i‖ ≤ e → (∀ i, ‖turnBy z (R i)-R i‖ ≤ a) → ‖turnBy (z*(V*q)) Y-∑ i, R i*X i‖ ≤ e+Fintype.card I*(a*B)) ∧
    (‖turnBy Vᴴ Y-∑ i, X i*R' i‖ ≤ e → (∀ i, ‖turnBy qᴴ (R' i)-R' i‖ ≤ a) → ‖turnBy (z*(V*q))ᴴ Y-∑ i, X i*R' i‖ ≤ e+Fintype.card I*(a*B)) := by
  have hq' : qᴴ*qᴴᴴ = 1 ∧ qᴴᴴ*qᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hq.2,hq.1⟩
  have hz' : zᴴ*zᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hz.2
  have hc {U Z : Mat ι} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (h : Commute U Z) : turnBy Uᴴ Z = Z := by
    have k₁ := turnBy_remove hU.2 Z
    rwa [turn_fixed hU.1 h] at k₁
  constructor
  · intro h₁ h₂
    have h₃ : turnBy (z*(V*q)) Y = turnBy z (turnBy V Y) := by rw [← turnBy_comp,← turnBy_comp,turn_fixed hq.1 hqY]
    have h₄ : turnBy z (∑ i, R i*X i) = ∑ i, turnBy z (R i)*X i := by
      rw [turnBy_sum]
      exact sum_congr rfl fun i _ => by rw [turnBy_mul hz.2,turn_fixed hz.1 (hzX i)]
    have h₅ := (wheel_change univ R (fun i => turnBy z (R i)) X hB (fun i _ => h₂ i) fun i _ => hX i).1
    rw [← h₄,card_univ] at h₅
    rw [h₃]
    have h₆ : ‖turnBy z (turnBy V Y)-turnBy z (∑ i, R i*X i)‖ ≤ e := by
      rw [← turnBy_sub,turnBy_norm_eq hz.2]
      exact h₁
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₆ h₅)
  · intro h₁ h₂
    have h₃ : turnBy (z*(V*q))ᴴ Y = turnBy qᴴ (turnBy Vᴴ Y) := by
      rw [conjTranspose_mul,conjTranspose_mul,← turnBy_comp,← turnBy_comp,hc hz hzY]
    have h₄ : turnBy qᴴ (∑ i, X i*R' i) = ∑ i, X i*turnBy qᴴ (R' i) := by
      rw [turnBy_sum]
      exact sum_congr rfl fun i _ => by rw [turnBy_mul hq'.2,hc hq (hqX i)]
    have h₅ := (wheel_change univ R' (fun i => turnBy qᴴ (R' i)) X hB (fun i _ => h₂ i) fun i _ => hX i).2
    rw [← h₄,card_univ] at h₅
    rw [h₃]
    have h₆ : ‖turnBy qᴴ (turnBy Vᴴ Y)-turnBy qᴴ (∑ i, X i*R' i)‖ ≤ e := by
      rw [← turnBy_sub,turnBy_norm_eq hq'.2]
      exact h₁
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₆ h₅)

theorem image_turn {κ I : Type*} [Fintype κ] [DecidableEq κ] [Fintype I] (f : Mat ι →⋆ₐ[ℂ] Matrix κ κ ℂ) {U Y : Mat ι} {V Y' : Matrix κ κ ℂ} {R X : I → Mat ι}
    {R' X' : I → Matrix κ κ ℂ} (hU : f U = V) (hY : f Y = Y') (hR : ∀ i, f (R i) = R' i) (hX : ∀ i, f (X i) = X' i) :
    f (turnBy U Y-∑ i, R i*X i) = V*Y'*Vᴴ-∑ i, R' i*X' i ∧ f (turnBy Uᴴ Y-∑ i, X i*R i) = Vᴴ*Y'*Vᴴᴴ-∑ i, X' i*R' i := by
  have hs (Z : Mat ι) : f Zᴴ = (f Z)ᴴ := map_star f Z
  constructor
  · rw [map_sub,turnBy,map_mul,map_mul,hs,hU,hY,map_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [map_mul,hR,hX])
  · rw [map_sub,turnBy,map_mul,map_mul,hs,hs,hs,hU,hY,map_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [map_mul,hR,hX])

end Turn

/-- A long row rotates four operators on two neighbouring sites with the entries of the rotor. -/
theorem block_turn (hC : 0 ≤ C) (hK : 0 ≤ K) {X : Block (Mat (Cfg d m × Cfg d 1))} (hX : Scalar (Spin.pairSpin S₁ S₂) X) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d n)} {w : ℕ}, RowField W₁ W₂ W K h C G T w → w ≤ m →
      ∀ {a b o c : ℕ} (ho : o+(m+1) ≤ n), m ≤ a → a ≤ o+w → o+(m+1) ≤ b → b ≤ n → o+w ≤ c → c+2+w ≤ o+(m+1) → ∀ {Z : Block (Obs d n)},
        (∀ i k, siteHom α (Cfg d n) (Z i k) = place α ho (siteHom α _ (X i k))) → (∀ i k (j : Fin n), ¬(c ≤ j.val ∧ j.val < c+2) → (siteMU j).Comm (Z i k)) →
          ∀ i l, ‖turnBy (passage T a b) (siteHom α _ (Z i l))-∑ i', ∑ k, auxHom α (Cfg d n) (G.wheel i l i' k)*siteHom α _ (Z i' k)‖ ≤ (b-a : ℕ)*(A*δ) ∧
            ‖turnBy (passage T a b)ᴴ (siteHom α _ (Z i l))-∑ i', ∑ k, siteHom α _ (Z i' k)*auxHom α (Cfg d n) (G.wheel' i l i' k)‖ ≤ (b-a : ℕ)*(A*δ) := by
  obtain ⟨A₁,hA₁,H₁⟩ := StringAtlas.vector_turn (W:=W) (h:=h) hC hK hX
  obtain ⟨A₂,hA₂,H₂⟩ := field_commute W₁ W₂ W K h C hC hK
  let B := ∑ i, ∑ k, ‖X i k‖
  have hB (i k) : ‖X i k‖ ≤ B := (single_le_sum (f:=fun k => ‖X i k‖) (fun _ _ => norm_nonneg _) (mem_univ k)).trans
    (single_le_sum (f:=fun i => ∑ k, ‖X i k‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i))
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  refine ⟨A₁+16*A₂*B,by positivity,fun {n α} _ _ _ {δ G T w} R hw {a b o c} ho ha hao hb hbn hc hc' {Z} hZ hs i l => ?_⟩
  obtain ⟨F⟩ := R.frame o ho
  have hδ := R.pos
  let x : Probe K h := ⟨α,δ,R.pos,R.small,G,0⟩
  have hu : F.U*F.Uᴴ = 1 ∧ F.Uᴴ*F.U = 1 := F.frame.unitary
  have hV := H₁ x F.U F.follows hu i l
  let V := rowMatrix T o (o+(m+1))
  let f := place (d:=d) (k:=m) (l:=1) α ho
  have hfV : f F.U = V := F.whole
  have hfa (Y : Mat α) : f (auxHom α _ Y) = auxHom α (Cfg d n) Y := place_aux ho Y
  have hfn (Y) : ‖f Y‖ ≤ ‖Y‖ := NonUnitalStarAlgHom.norm_apply_le f Y
  have hVu : V*Vᴴ = 1 ∧ Vᴴ*V = 1 := rowMatrix_unit _ _
  let p := passage T a (o+(m+1))
  let z := passage T (o+(m+1)) b
  have hpu : p*pᴴ = 1 ∧ pᴴ*p = 1 := passage_unit _ _
  have hzu : z*zᴴ = 1 ∧ zᴴ*z = 1 := passage_unit _ _
  have hpz : passage T a b = z*p := (passage_comp _ _ _).symm
  have hZn (i k) : ‖siteHom α (Cfg d n) (Z i k)‖ ≤ B := by
    rw [hZ]
    exact (hfn _).trans ((NonUnitalStarAlgHom.norm_apply_le (Laurent.siteStar α (Cfg d m × Cfg d 1)) _).trans (hB i k))
  have hcz (i k) : Commute z (siteHom α (Cfg d n) (Z i k)) := by
    refine (R.rows.passage_sites hb).commute_physical fun j hj => hs i k j ?_
    rw [mem_between] at hj
    omega
  have hcp (i k) : Commute (Vᴴ*p) (siteHom α (Cfg d n) (Z i k)) := by
    have k₁ : Vᴴ*p = (rowMatrix T o (o+w))ᴴ*passage T a (o+w) := by
      have k₂ : p = passage T (o+w) (o+(m+1))*passage T a (o+w) := (passage_comp _ _ _).symm
      rw [k₂,R.rows.passage_eq (o:=o) (a:=o+w) le_rfl (by omega),← Matrix.mul_assoc,← Matrix.mul_assoc]
      change Vᴴ*V*_*_ = _
      rw [hVu.2,Matrix.one_mul]
    rw [k₁]
    have k₂ : OnSites (between n 0 (o+w)) ((rowMatrix T o (o+w))ᴴ*passage T a (o+w)) :=
      ((R.rows.sites (Nat.le_add_right _ _)).mono (between_mono (Nat.zero_le _) le_rfl)).star.mul ((R.rows.passage_sites hao).mono (between_mono (Nat.zero_le _) le_rfl))
    refine k₂.commute_physical fun j hj => hs i k j ?_
    rw [mem_between] at hj
    omega
  have hN : (1:ℝ) ≤ (b-a : ℕ) := by exact_mod_cast (show 1 ≤ b-a by omega)
  have hVu' : Vᴴ*Vᴴᴴ = 1 ∧ Vᴴᴴ*Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hVu.2,hVu.1⟩
  have hqu : (Vᴴ*p)*(Vᴴ*p)ᴴ = 1 ∧ (Vᴴ*p)ᴴ*(Vᴴ*p) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    constructor
    · calc _ = Vᴴ*(p*pᴴ)*V := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hpu.1,Matrix.mul_one,hVu.2]
    · calc _ = pᴴ*(V*Vᴴ)*p := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hVu.1,Matrix.mul_one,hpu.2]
  have hpq : p = V*(Vᴴ*p) := by rw [← Matrix.mul_assoc,hVu.1,Matrix.one_mul]
  have hg (i j) : ‖auxHom α (Cfg d n) (G.at' 0 i j)‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar α (Cfg d n)) _).trans (G.entry_norm i j)
  have hzg := (H₂ R hw (show m ≤ o+(m+1) by omega) hb hbn).1
  have hpg := (H₂ R hw ha (show a ≤ o+(m+1) by omega) ho).1
  have hVg := (H₂ R hw ha (show a ≤ o+(m+1) by omega) ho).2.2 o ho
  have hstar (Y : Mat α) : auxHom α (Cfg d n) Yᴴ = (auxHom α (Cfg d n) Y)ᴴ := (conjTranspose_auxHom Y).symm
  have hsum (Y : Fin 2 → Fin 2 → Joint α d n) : ∑ i', ∑ k, Y i' k = ∑ t : Fin 2 × Fin 2, Y t.1 t.2 := (Fintype.sum_prod_type' Y).symm
  have hi := image_turn f (Y:=siteHom α _ (X i l)) (R:=fun t : Fin 2 × Fin 2 => auxHom α _ (G.wheel i l t.1 t.2)) (X:=fun t => siteHom α _ (X t.1 t.2)) hfV
    (hZ i l).symm (fun t => hfa _) fun t => (hZ _ _).symm
  have hi' := image_turn f (Y:=siteHom α _ (X i l)) (R:=fun t : Fin 2 × Fin 2 => auxHom α _ (G.wheel' i l t.1 t.2)) (X:=fun t => siteHom α _ (X t.1 t.2)) hfV
    (hZ i l).symm (fun t => hfa _) fun t => (hZ _ _).symm
  have hsum' (Y : Fin 2 → Fin 2 → PairM α (Cfg d m × Cfg d 1)) : ∑ i', ∑ k, Y i' k = ∑ t : Fin 2 × Fin 2, Y t.1 t.2 := (Fintype.sum_prod_type' Y).symm
  rw [hsum',hsum'] at hV
  have hV₁ : ‖turnBy V (siteHom α _ (Z i l))-∑ t : Fin 2 × Fin 2, auxHom α (Cfg d n) (G.wheel i l t.1 t.2)*siteHom α _ (Z t.1 t.2)‖ ≤ A₁*δ := by
    rw [turnBy,← hi.1]
    exact (hfn _).trans hV.1
  have hV₂ : ‖turnBy Vᴴ (siteHom α _ (Z i l))-∑ t : Fin 2 × Fin 2, siteHom α _ (Z t.1 t.2)*auxHom α (Cfg d n) (G.wheel' i l t.1 t.2)‖ ≤ A₁*δ := by
    rw [turnBy,← hi'.2]
    exact (hfn _).trans hV.2
  have H := turn_through (z:=z) (V:=V) (q:=Vᴴ*p) (Y:=siteHom α _ (Z i l)) (R:=fun t : Fin 2 × Fin 2 => auxHom α (Cfg d n) (G.wheel i l t.1 t.2))
    (R':=fun t => auxHom α (Cfg d n) (G.wheel' i l t.1 t.2)) (X:=fun t => siteHom α _ (Z t.1 t.2)) (a:=2*((b-a : ℕ)*(A₂*δ)+A₂*δ)) (e:=A₁*δ) hzu hqu hB₀
    (fun t => hZn _ _) (fun t => hcz _ _) (fun t => hcp _ _) (hcz _ _) (hcp _ _)
  have hAδ : 0 ≤ A₂*δ := by positivity
  have hfin : A₁*δ+Fintype.card (Fin 2 × Fin 2)*(2*((b-a : ℕ)*(A₂*δ)+A₂*δ)*B) ≤ (b-a : ℕ)*((A₁+16*A₂*B)*δ) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    push_cast
    have k₁ : 0 ≤ A₁*δ := by positivity
    have k₂ : 0 ≤ A₂*δ*B := by positivity
    nlinarith
  have hz' (x : ℕ) (hx : x ≤ b-a) : (x:ℝ)*(A₂*δ) ≤ (b-a : ℕ)*(A₂*δ)+A₂*δ := by
    have k₁ : (x:ℝ)*(A₂*δ) ≤ (b-a : ℕ)*(A₂*δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hAδ
    linarith
  rw [hpz,hpq,hsum,hsum]
  constructor
  · refine (H.1 hV₁ fun t => ?_).trans hfin
    rw [(turn_change_lie Size.norm hzu _).1,Rotor.wheel,map_mul,hstar]
    exact (lie_wheel hzu (hg _ _) (hg _ _) ((hzg _ _).trans (hz' _ (by omega))) ((hzg _ _).trans (hz' _ (by omega)))).1
  · refine (H.2 hV₂ fun t => ?_).trans hfin
    rw [(turn_change_lie Size.norm hqu _).2,Rotor.wheel',map_mul,hstar]
    have k₁ (i j) : ‖⁅Vᴴ*p,auxHom α (Cfg d n) (G.at' 0 i j)⁆‖ ≤ (b-a : ℕ)*(A₂*δ)+A₂*δ := by
      refine (Size.norm.product hVu' hpu).trans ?_
      have k₂ : ‖⁅Vᴴ,auxHom α (Cfg d n) (G.at' 0 i j)⁆‖ ≤ A₂*δ := by
        have k₃ := Size.norm.quotient (F:=auxHom α (Cfg d n) (G.at' 0 i j)) (U:=1) (V:=V) ⟨by simp,by simp⟩ hVu
        rw [Matrix.one_mul,Ring.lie_def 1,Matrix.one_mul,Matrix.mul_one,sub_self,norm_zero,zero_add] at k₃
        exact k₃.trans (hVg i j)
      have k₄ := (hpg i j).trans (mul_le_mul_of_nonneg_right (show ((o+(m+1)-a : ℕ):ℝ) ≤ (b-a : ℕ) by exact_mod_cast (show o+(m+1)-a ≤ b-a by omega)) hAδ)
      linarith
    exact (lie_wheel hqu (hg _ _) (hg _ _) (k₁ _ _) (k₁ _ _)).2

end Kpz.ThermalCorrected
