import Kpz.ThermalCorrected.CutClaim
import Kpz.ThermalRegister.CutRatios

/-!
# Exchange of the past and the future in a thermal state

The energy of a cut differs from the reference energy near the window. An
operator is split into its projection and a remainder that is orthogonal to the past or to
the future in the thermal state. The projections for the two sides are related
by parts that are orthogonal to one of the sides, so that estimates for one of
them give estimates for the other one.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas
attribute [local instance 100] LieRing.ofAssociativeRing

section Shift
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ} {β c : ℝ}

/-- The factor that changes the state of the energy K to the state of the energy H by right multiplication. -/
def shift (K H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ := weight K β*weight H (-β)

theorem shift_inverse : shift K H β*shift H K β = 1 := by
  rw [shift,shift,show weight K β*weight H (-β)*(weight H β*weight K (-β)) = weight K β*(weight H (-β)*weight H β)*weight K (-β) by
    simp only [Matrix.mul_assoc],← weight_add,neg_add_cancel,weight_zero,Matrix.mul_one,← weight_add,add_neg_cancel,weight_zero]

/-- Expectations in the two states. -/
theorem gibbs_shift [Nonempty ι] (hH : Hᴴ = H) (A : Matrix ι ι ℂ) :
    gibbs K β (A*shift H K β) = partition H β/partition K β*gibbs H β A := by
  have h₁ : trace (weight K β*(A*shift H K β)) = trace (weight H β*A) := by
    rw [shift,Matrix.trace_mul_comm,show A*(weight H β*weight K (-β))*weight K β = A*weight H β*(weight K (-β)*weight K β) by
      simp only [Matrix.mul_assoc],← weight_add,neg_add_cancel,weight_zero,Matrix.mul_one,Matrix.trace_mul_comm]
  have h₂ : ThermalState.partition H β ≠ 0 := partition_ne_zero H β hH
  rw [gibbs,h₁,gibbs]
  field_simp

/-- Bounds for the relative weights of two energies. -/
structure Close (H K : Matrix ι ι ℂ) (β c : ℝ) : Prop where
  herm : Hᴴ = H
  herm' : Kᴴ = K
  one : 1 ≤ c
  up : ∀ X, thermalNorm K β X ≤ c*thermalNorm H β X
  down : ∀ X, thermalNorm H β X ≤ c*thermalNorm K β X
  left : ∀ X, thermalNorm H β (X*shift K H β) ≤ c*thermalNorm H β X
  right : ∀ X, thermalNorm H β (X*shift H K β) ≤ c*thermalNorm H β X
  size : ‖shift K H β‖ ≤ c
  partition : ‖partition K β/partition H β‖ ≤ c

end Shift

variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Nonempty ω₁] [Fintype ω₂] [DecidableEq ω₂] [Nonempty ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀)
  (K₀ : ℝ) (h : ℕ) (C : ℝ) (p : Sensor S₁ S₂)

/-- The difference of the two projections as a sum of two orthogonal parts and a small error. -/
theorem shift_split (hC : 0 ≤ C) (hK : 0 ≤ K₀) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧ ∀ (x : Frame W₁ W₂ W K₀ h C), c'*Real.sqrt x.δ ≤ 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H K : Matrix ι ι ℂ} {β : ℝ} (S : Sides x p H β), Close H K β c →
      ∀ {y G : Matrix ι ι ℂ} {P τ ν z e a μ : ℝ}, ‖y‖ ≤ P → ‖G‖ ≤ c → ‖shift K H β-G‖ ≤ τ → P*τ ≤ ν →
        thermalNorm K β y ≤ μ → thermalNorm H β (S.past (y*shift K H β)) ≤ e → thermalNorm H β (S.future (y*shift K H β)) ≤ e →
        S.turning (y*G) ≤ a → 0 < z → 2*(P*c)*x.δ^h ≤ z*ν → ∃ y₁ y₂ t : Matrix ι ι ℂ,
          S.past (y*shift K H β)-S.future (y*shift K H β) = y₁+y₂+t ∧ S.far y₁ = 0 ∧ S.past y₂ = 0 ∧ ‖y₁‖ ≤ 4*(P*c)/z ∧
          ‖y₂‖ ≤ 4*(P*c)+8*(P*c)/z ∧ thermalNorm H β y₁ ≤ c'*(e+a+x.δ*μ+ν) ∧ thermalNorm H β y₂ ≤ c'*(e+a+x.δ*μ+ν) ∧
          thermalNorm H β t ≤ c'*(Real.sqrt z*(e+a+x.δ*μ+ν)+ν) ∧
          ∀ V : Submodule ℂ (Matrix ι ι ℂ), (∀ X ∈ V, S.past X ∈ V) → (∀ X ∈ V, S.future X ∈ V) → (∀ X ∈ V, S.far X ∈ V) → y*G ∈ V →
            y₁ ∈ V ∧ y₂ ∈ V := by
  obtain ⟨c₀,hc₀,h₀⟩ := cut_split W₁ W₂ W K₀ h C p hC hK
  let c₁ := c₀*(3+c^2)
  let c' := 3+2*c₁
  have hc₁ : 0 < c₁ := by positivity
  have hc' : 0 < c' := by positivity
  have hcc : c₀ ≤ c' := by
    have : c₀ ≤ c₁ := le_mul_of_one_le_right hc₀.le (by nlinarith [sq_nonneg c])
    simp only [c']
    linarith
  refine ⟨c',hc',fun x hx {ι} _ _ _ {H K β} S hS {y G P τ ν z e a μ} hy hG hτ hν hμ hp hf ha hz hs => ?_⟩
  have hδ := x.pos
  have hc : 0 < c := by linarith [hS.one]
  have hP : 0 ≤ P := (norm_nonneg y).trans hy
  have hτ₀ : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hν₀ : 0 ≤ ν := (mul_nonneg hP hτ₀).trans hν
  have hμ₀ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hμ
  have he : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans hp
  have ha₀ : 0 ≤ a := (S.turning_nonneg _).trans ha
  have hδμ : 0 ≤ x.δ*μ := mul_nonneg hδ.le hμ₀
  let Y := y*G
  let D := y*shift K H β-Y
  have hD : thermalNorm H β D ≤ ν := by
    have h₁ : D = y*(shift K H β-G) := (Matrix.mul_sub _ _ _).symm
    refine (thermalNorm_le H β D S.herm).trans ?_
    rw [h₁]
    exact (norm_mul_le _ _).trans ((mul_le_mul hy hτ (norm_nonneg _) hP).trans hν)
  have hYD : Y = y*shift K H β-D := (sub_sub_cancel _ _).symm
  have hYn : ‖Y‖ ≤ P*c := (norm_mul_le _ _).trans (mul_le_mul hy hG (norm_nonneg _) hP)
  have hYμ : thermalNorm H β Y ≤ c^2*μ+ν := by
    rw [hYD]
    refine (thermalNorm_sub S.herm _ _).trans (add_le_add ((hS.left y).trans ?_) hD)
    calc c*thermalNorm H β y ≤ c*(c*μ) := by
          have := (hS.down y).trans (mul_le_mul_of_nonneg_left hμ hc.le)
          gcongr
      _ = c^2*μ := by ring
  have hYp : thermalNorm H β (S.past Y) ≤ e+ν := by
    rw [hYD,map_sub]
    exact (thermalNorm_sub S.herm _ _).trans (add_le_add hp ((S.isPast.size D).trans hD))
  have hYf : thermalNorm H β (S.future Y) ≤ e+ν := by
    rw [hYD,map_sub]
    exact (thermalNorm_sub S.herm _ _).trans (add_le_add hf ((S.isFuture.size D).trans hD))
  have hx₀ : c₀*Real.sqrt x.δ ≤ 1 := (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _)).trans hx
  have hs' : 2*‖Y‖*x.δ^h ≤ z*(e+ν+a+x.δ*(c^2*μ+ν)) := by
    have h₁ : 2*‖Y‖*x.δ^h ≤ 2*(P*c)*x.δ^h := by gcongr
    refine h₁.trans (hs.trans (mul_le_mul_of_nonneg_left ?_ hz.le))
    have : 0 ≤ x.δ*(c^2*μ+ν) := by positivity
    linarith
  obtain ⟨y₁,h₁,h₂,h₃,h₄,h₅⟩ := h₀ x hx₀ S hYμ hYp hYf ha hz hs'
  let v := S.past Y-S.future Y
  let r := v-y₁
  let u := e+a+x.δ*μ+ν
  have hu : 0 ≤ u := by positivity
  have hb : c₀*(e+ν+a+x.δ*(c^2*μ+ν)) ≤ c₁*u := by
    have k₁ : x.δ*ν ≤ ν := mul_le_of_le_one_left hν₀ x.small
    have k₂ : e+ν+a+x.δ*(c^2*μ+ν) ≤ (3+c^2)*u := by
      have k₃ : 0 ≤ c^2*(e+a+ν) := by positivity
      simp only [u]
      nlinarith
    calc _ ≤ c₀*((3+c^2)*u) := mul_le_mul_of_nonneg_left k₂ hc₀.le
      _ = c₁*u := by simp only [c₁]; ring
  have hy₁ := h₃.trans hb
  have ht₁ : thermalNorm H β (S.past r) ≤ Real.sqrt z*(c₁*u) := h₄.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  have hr : thermalNorm H β r ≤ 2*(e+ν)+c₁*u := by
    refine (thermalNorm_sub S.herm _ _).trans (add_le_add ((thermalNorm_sub S.herm _ _).trans ?_) hy₁)
    linarith
  refine ⟨y₁,r-S.past r,S.past r+(S.past D-S.future D),?_,h₁,by rw [map_sub,S.isPast.idempotent,sub_self],?_,?_,?_,?_,?_,?_⟩
  · have k₁ : y*shift K H β = Y+D := by rw [hYD]; abel
    rw [k₁,map_add,map_add]
    simp only [r,v]
    abel
  · refine h₂.trans ?_
    gcongr
  · have k₁ : ‖v‖ ≤ 2*(P*c) := (norm_sub_le _ _).trans (by linarith [S.isPast.contraction Y,S.isFuture.contraction Y])
    have k₂ : ‖y₁‖ ≤ 4*(P*c)/z := h₂.trans (by gcongr)
    have k₃ : ‖r‖ ≤ 2*(P*c)+4*(P*c)/z := (norm_sub_le _ _).trans (add_le_add k₁ k₂)
    refine (norm_sub_le _ _).trans ((add_le_add_right (S.isPast.contraction r) _).trans ?_)
    calc ‖r‖+‖r‖ ≤ (2*(P*c)+4*(P*c)/z)+(2*(P*c)+4*(P*c)/z) := add_le_add k₃ k₃
      _ = _ := by ring
  · refine hy₁.trans (mul_le_mul_of_nonneg_right ?_ hu)
    simp only [c']
    linarith
  · have k₁ : thermalNorm H β (r-S.past r) ≤ thermalNorm H β r := S.isPast.remainder S.herm r
    refine k₁.trans (hr.trans ?_)
    change _ ≤ c'*u
    have k₂ : e+ν ≤ u := by simp only [u]; linarith
    have k₃ : 0 ≤ c₁*u := by positivity
    simp only [c']
    linarith
  · refine (thermalNorm_add H β _ _ S.herm).trans ((add_le_add ht₁ ((thermalNorm_sub S.herm _ _).trans
      (add_le_add ((S.isPast.size D).trans hD) ((S.isFuture.size D).trans hD)))).trans ?_)
    change _ ≤ c'*(Real.sqrt z*u+ν)
    have k₂ : 0 ≤ Real.sqrt z*u := mul_nonneg (Real.sqrt_nonneg _) hu
    have k₃ : 0 ≤ c₁*(Real.sqrt z*u) := by positivity
    have k₄ : 0 ≤ c₁*ν := by positivity
    simp only [c']
    linarith
  · intro V k₁ k₂ k₃ k₄
    have k₅ := h₅ V k₁ k₃ (V.sub_mem (k₁ _ k₄) (k₂ _ k₄))
    have k₆ : r ∈ V := V.sub_mem (V.sub_mem (k₁ _ k₄) (k₂ _ k₄)) k₅
    exact ⟨k₅,V.sub_mem k₆ (k₁ _ k₆)⟩

/-- The projection on the past or on the future. -/
def Sides.side {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀} {x : Frame W₁ W₂ W K₀ h C}
    {p : Sensor S₁ S₂} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {β : ℝ} (S : Sides x p H β) (b : Bool) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := if b then S.past else S.future

theorem Sides.isSide {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀} {x : Frame W₁ W₂ W K₀ h C}
    {p : Sensor S₁ S₂} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {β : ℝ} (S : Sides x p H β) (b : Bool) :
    Mean H β (S.side K₀ h C b) := by
  cases b
  · exact S.isFuture
  · exact S.isPast

section Remainder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ} {β c : ℝ}

/-- An operator is the sum of a small part and of a part that is almost orthogonal to the image of a projection. -/
structure Remainder (K : Matrix ι ι ℂ) (β : ℝ) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (κ w : ℝ) (y Q : Matrix ι ι ℂ) : Prop where
  orthogonal : ∀ F, E F = F → ‖gibbs K β (Fᴴ*(y-Q))‖ ≤ κ*‖F‖
  size : thermalNorm K β Q ≤ w

variable [Nonempty ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {κ w P : ℝ} {y Q : Matrix ι ι ℂ}

/-- The projection of an operator after the change of the state is bounded by its small part. -/
theorem Remainder.projection (hE : Mean H β E) (hS : Close H K β c) (h : Remainder K β E κ w y Q) (hκ : 0 ≤ κ)
    (hy : ‖y‖ ≤ P) (hQ : ‖Q‖ ≤ P) : thermalNorm H β (E (y*shift K H β)) ≤ Real.sqrt (c^2*(2*P)*κ)+c^2*w := by
  have hc : 0 < c := by linarith [hS.one]
  have hP : 0 ≤ P := (norm_nonneg y).trans hy
  let D := E ((y-Q)*shift K H β)
  have h₁ : y*shift K H β = (y-Q)*shift K H β+Q*shift K H β := by rw [← Matrix.add_mul,sub_add_cancel]
  have hD : ‖D‖ ≤ 2*P*c := by
    refine (hE.contraction _).trans ((norm_mul_le _ _).trans (mul_le_mul ?_ hS.size (norm_nonneg _) (by positivity)))
    exact (norm_sub_le _ _).trans (by linarith)
  have h₂ : thermalNorm H β D^2 ≤ c^2*(2*P)*κ := by
    have h₃ : gibbs H β (Dᴴ*D) = ThermalState.partition K β/ThermalState.partition H β*gibbs K β (Dᴴ*(y-Q)) := by
      rw [← gibbs_shift hS.herm',Matrix.mul_assoc]
      change gibbs H β (Dᴴ*E _) = _
      rw [← hE.symmetric,show E D = D from hE.idempotent _]
    rw [thermalNorm_sq H β D hS.herm,h₃]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    calc _ ≤ c*(κ*(2*P*c)) := mul_le_mul hS.partition ((h.orthogonal D (hE.idempotent _)).trans (mul_le_mul_of_nonneg_left hD hκ))
          (norm_nonneg _) hc.le
      _ = _ := by ring
  rw [h₁,map_add]
  refine (thermalNorm_add H β _ _ hS.herm).trans (add_le_add (Real.le_sqrt_of_sq_le h₂) ?_)
  refine (hE.size _).trans ((hS.left Q).trans ?_)
  calc c*thermalNorm H β Q ≤ c*(c*w) := by
        have := (hS.down Q).trans (mul_le_mul_of_nonneg_left h.size hc.le)
        gcongr
    _ = _ := by ring

/-- The part of an operator that is left after its projection is orthogonal to the image of the projection in the thermal state. -/
theorem projection_orthogonal (hE : Mean H β E) (hS : Close H K β c) {F : Matrix ι ι ℂ} (hF : E F = F) (y : Matrix ι ι ℂ) :
    gibbs K β (Fᴴ*(E (y*shift K H β)*shift H K β)) = gibbs K β (Fᴴ*y) := by
  rw [← Matrix.mul_assoc,gibbs_shift hS.herm,← hE.symmetric,hF,← gibbs_shift hS.herm,Matrix.mul_assoc,Matrix.mul_assoc,shift_inverse,
    Matrix.mul_one]

end Remainder

/-- An operator with a small future part has a small past part, and conversely. The new part is the sum of the old one, of terms
that are orthogonal to the past or to a future, and of a small error. -/
theorem exchange (hC : 0 ≤ C) (hK : 0 ≤ K₀) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 0 < c' ∧ ∀ (x : Frame W₁ W₂ W K₀ h C), c'*Real.sqrt x.δ ≤ 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H K : Matrix ι ι ℂ} {β : ℝ} (S : Sides x p H β), Close H K β c →
      ∀ (b : Bool) {y Q G : Matrix ι ι ℂ} {P τ ν z e a μ κ w : ℝ}, ‖y‖ ≤ P → ‖Q‖ ≤ P → ‖G‖ ≤ c → ‖shift K H β-G‖ ≤ τ → P*τ ≤ ν →
        Remainder K β (S.side K₀ h C b) κ w y Q → 0 ≤ κ → c^2*(2*P)*κ ≤ ν^2 →
        thermalNorm K β y ≤ μ → thermalNorm H β (S.side K₀ h C (!b) (y*shift K H β)) ≤ e →
        S.turning (y*G) ≤ a → 0 < z → 2*(P*c)*x.δ^h ≤ z*ν → ∃ y₁ y₂ t N : Matrix ι ι ℂ,
          S.side K₀ h C (!b) (y*shift K H β)*shift H K β = y₁*shift H K β+y₂*shift H K β+t+N+Q ∧
          S.far y₁ = 0 ∧ S.past y₂ = 0 ∧ ‖y₁‖ ≤ 4*(P*c)/z ∧ ‖y₂‖ ≤ 4*(P*c)+8*(P*c)/z ∧
          thermalNorm K β (y₁*shift H K β) ≤ c'*(w+e+a+x.δ*μ+ν) ∧ thermalNorm K β (y₂*shift H K β) ≤ c'*(w+e+a+x.δ*μ+ν) ∧
          thermalNorm K β t ≤ c'*(Real.sqrt z*(w+e+a+x.δ*μ+ν)+ν) ∧ thermalNorm K β N ≤ c'*(w+ν) ∧
          (∀ F, S.side K₀ h C b F = F → ‖gibbs K β (Fᴴ*N)‖ ≤ κ*‖F‖) ∧ N = S.side K₀ h C b (y*shift K H β)*shift H K β-Q ∧
          ∀ V : Submodule ℂ (Matrix ι ι ℂ), (∀ X ∈ V, S.past X ∈ V) → (∀ X ∈ V, S.future X ∈ V) → (∀ X ∈ V, S.far X ∈ V) → y*G ∈ V →
            y₁ ∈ V ∧ y₂ ∈ V := by
  obtain ⟨c₀,hc₀,h₀⟩ := shift_split W₁ W₂ W K₀ h C p hC hK c
  let c₁ := c₀*(2+c^2)
  let c' := c₀+c^2*c₁+c^2+c^2*c^2+1
  have hc₁ : 0 < c₁ := by positivity
  have hc' : 0 < c' := by positivity
  refine ⟨c',hc',fun x hx {ι} _ _ _ {H K β} S hS b {y Q G P τ ν z e a μ κ w} hy hQ hG hτ hν hR hκ hκν hμ he ha hz hs => ?_⟩
  have hδ := x.pos
  have hP : 0 ≤ P := (norm_nonneg y).trans hy
  have hν₀ : 0 ≤ ν := (mul_nonneg hP ((norm_nonneg _).trans hτ)).trans hν
  have hμ₀ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hμ
  have he₀ : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans he
  have ha₀ : 0 ≤ a := (S.turning_nonneg _).trans ha
  have hw₀ : 0 ≤ w := (thermalNorm_nonneg _ _ _).trans hR.size
  have hδμ : 0 ≤ x.δ*μ := mul_nonneg hδ.le hμ₀
  have hx₀ : c₀*Real.sqrt x.δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans hx
    have : 0 ≤ c^2*c₁+c^2+c^2*c^2+1 := by positivity
    simp only [c']
    linarith
  -- the projection on the known side
  have hb : thermalNorm H β (S.side K₀ h C b (y*shift K H β)) ≤ ν+c^2*w := by
    refine (hR.projection (S.isSide K₀ h C b) hS hκ hy hQ).trans (add_le_add ?_ le_rfl)
    exact Real.sqrt_le_iff.mpr ⟨hν₀,hκν⟩
  have h₁ : thermalNorm H β (S.past (y*shift K H β)) ≤ e+(ν+c^2*w) ∧ thermalNorm H β (S.future (y*shift K H β)) ≤ e+(ν+c^2*w) := by
    have k₁ : 0 ≤ ν+c^2*w := by positivity
    cases b
    · exact ⟨he.trans (by linarith),hb.trans (by linarith)⟩
    · exact ⟨hb.trans (by linarith),he.trans (by linarith)⟩
  obtain ⟨y₁,y₂,t,h₂,h₃,h₄,h₅,h₅',h₆,h₇,h₈,h₉⟩ := h₀ x hx₀ S hS hy hG hτ hν hμ h₁.1 h₁.2 ha hz hs
  let u := w+e+a+x.δ*μ+ν
  have hu : 0 ≤ u := by positivity
  have hcu : c₀*(e+(ν+c^2*w)+a+x.δ*μ+ν) ≤ c₁*u := by
    have k₁ : e+(ν+c^2*w)+a+x.δ*μ+ν ≤ (2+c^2)*u := by
      have k₂ : 0 ≤ c^2*(e+a+x.δ*μ+ν) := by positivity
      simp only [u]
      linarith
    calc _ ≤ c₀*((2+c^2)*u) := mul_le_mul_of_nonneg_left k₁ hc₀.le
      _ = _ := by simp only [c₁]; ring
  -- the change of the state
  have hs' (X : Matrix ι ι ℂ) : thermalNorm K β (X*shift H K β) ≤ c^2*thermalNorm H β X := by
    refine (hS.up _).trans ?_
    calc c*thermalNorm H β (X*shift H K β) ≤ c*(c*thermalNorm H β X) := mul_le_mul_of_nonneg_left (hS.right X) hc
      _ = _ := by ring
  have hy (X : Matrix ι ι ℂ) (hX : thermalNorm H β X ≤ c₀*(e+(ν+c^2*w)+a+x.δ*μ+ν)) :
      thermalNorm K β (X*shift H K β) ≤ c'*u := by
    refine (hs' X).trans ((mul_le_mul_of_nonneg_left (hX.trans hcu) (sq_nonneg c)).trans ?_)
    have k₁ : 0 ≤ (c₀+c^2+c^2*c^2+1)*u := by positivity
    simp only [c']
    linarith
  let σ : ℂ := if b then -1 else 1
  have hσ : ‖σ‖ = 1 := by cases b <;> simp [σ]
  have hn (X : Matrix ι ι ℂ) : thermalNorm K β (σ•X) = thermalNorm K β X := by
    rw [thermalNorm_smul K β X hS.herm',hσ,one_mul]
  refine ⟨σ•y₁,σ•y₂,σ•(t*shift H K β),S.side K₀ h C b (y*shift K H β)*shift H K β-Q,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_⟩
  · have k₁ : S.side K₀ h C (!b) (y*shift K H β) = S.side K₀ h C b (y*shift K H β)+σ•(y₁+y₂+t) := by
      rw [← h₂]
      cases b
      · change S.past _ = S.future _+(1:ℂ)•_
        rw [one_smul]
        abel
      · change S.future _ = S.past _+(-1:ℂ)•_
        rw [neg_one_smul]
        abel
    rw [k₁,Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,smul_add,smul_add,Matrix.smul_mul,Matrix.smul_mul]
    abel
  · rw [map_smul,h₃,smul_zero]
  · rw [map_smul,h₄,smul_zero]
  · rw [norm_smul,hσ,one_mul]
    exact h₅
  · rw [norm_smul,hσ,one_mul]
    exact h₅'
  · rw [Matrix.smul_mul,hn]
    exact hy y₁ h₆
  · rw [Matrix.smul_mul,hn]
    exact hy y₂ h₇
  · rw [hn]
    refine (hs' t).trans ((mul_le_mul_of_nonneg_left h₈ (sq_nonneg c)).trans ?_)
    have k₁ : c₀*(Real.sqrt z*(e+(ν+c^2*w)+a+x.δ*μ+ν)+ν) ≤ c₁*(Real.sqrt z*u+ν) := by
      have k₂ := mul_le_mul_of_nonneg_left hcu (Real.sqrt_nonneg z)
      have k₃ : c₀*ν ≤ c₁*ν := by
        refine mul_le_mul_of_nonneg_right ?_ hν₀
        exact le_mul_of_one_le_right hc₀.le (by nlinarith [sq_nonneg c])
      linarith
    refine (mul_le_mul_of_nonneg_left k₁ (sq_nonneg c)).trans ?_
    have k₂ : 0 ≤ Real.sqrt z*u+ν := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hu) hν₀
    have k₃ : 0 ≤ (c₀+c^2+c^2*c^2+1)*(Real.sqrt z*u+ν) := by positivity
    simp only [c']
    linarith
  · refine (thermalNorm_sub hS.herm' _ _).trans ((add_le_add ((hs' _).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg c))) hR.size).trans ?_)
    have k₁ : 0 ≤ (c₀+c^2*c₁)*(w+ν) := by positivity
    have k₂ : 0 ≤ c^2*w+ν+c^2*c^2*ν := by positivity
    simp only [c']
    linarith
  · intro F hF
    rw [Matrix.mul_sub,gibbs_sub,projection_orthogonal (S.isSide K₀ h C b) hS hF,← gibbs_sub,← Matrix.mul_sub]
    exact hR.orthogonal F hF
  · intro V k₁ k₂ k₃ k₄
    obtain ⟨k₅,k₆⟩ := h₉ V k₁ k₂ k₃ k₄
    exact ⟨V.smul_mem _ k₅,V.smul_mem _ k₆⟩

end Kpz.ThermalCorrected
