import Kpz.ThermalCurrent.VertexMark

/-!
# The exterior block estimate for a two-eigenvalue Lax family

The bound is uniform in temperature and in the choice of the
stationary mark. One can use exponent five in the polynomial
prefactor and in the size condition.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {c : ℂ} {H : Fin N → Matrix α α ℂ}
    {ε : ℝ} {P : Obs d n} {X : Joint γ d n}

open Kpz.ThermalState.Block Kpz.ThermalRegister Filter

def outsideConstant (A D M : ℝ) := 1 + 4*D + 2*A*D*M

theorem outsideConstant_pos {A D M : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 0 ≤ M) :
    0 < outsideConstant A D M := by unfold outsideConstant; positivity

theorem outside_arithmetic {A D M s : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (k l : ℕ) (hs : 0 < s)
    (hb : outsideConstant A D M * ((1+l+k:ℕ):ℝ)^5 ≤ s) :
    2 * (k:ℝ) * (D * (1+2*(l:ℝ)) / s) ≤ 1 ∧
    (k:ℝ)^2 * (A * (l:ℝ)^2 / s) * (D * (1+2*(l:ℝ)) / s) * M ≤
      outsideConstant A D M * ((1+l+k:ℕ):ℝ)^5 / s^2 := by
  let X : ℝ := ((1+l+k:ℕ):ℝ)
  have hx : 1 ≤ X := by unfold X; push_cast; linarith [(Nat.cast_nonneg l : 0 ≤ (l:ℝ)),
    (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hk : (k:ℝ) ≤ X := by unfold X; push_cast; linarith [(Nat.cast_nonneg l : 0 ≤ (l:ℝ))]
  have hl : (l:ℝ) ≤ X := by unfold X; push_cast; linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hl' : 1+2*(l:ℝ) ≤ 2*X := by
    unfold X; push_cast; linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hs,one_mul]
    refine le_trans ?_ hb
    calc _ ≤ 2 * X * (D * (2*X)) := by gcongr
         _ = 4*D * X^2 := by ring
         _ ≤ outsideConstant A D M * X^5 := by
           refine mul_le_mul ?_ (pow_le_pow_right₀ hx (by decide : 2 ≤ 5))
             (by positivity) (outsideConstant_pos ha hd hm).le
           unfold outsideConstant
           linarith only [show 0 ≤ A*D*M by positivity]
  · calc _ ≤ X^2 * (A * X^2 / s) * (D * (2*X) / s) * M := by gcongr
         _ = 2*A*D*M * X^5 / s^2 := by ring
         _ ≤ outsideConstant A D M * X^5 / s^2 := by
           refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
             (sq_nonneg _)
           unfold outsideConstant
           linarith only [hd]


variable [NeZero d] {η : Bond d} {y : Fin N → ℝ}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} {F : LaxData S ι}
    (h₁ : F.R1) (hs : 1 ≤ s) {B : FamilySize F} {T : Fin N → Obs d 2}

theorem outside_good [Nonempty (ι s)] (he : η.h = toCfg S.h) (h₂ : F.R2)
    (hk : F.κX ≠ 0) (h₆ : F.R6 y) (hy : y ≠ 0) (Sec : LaxData.Sectors (F.aux s).T)
    (hb : B.Good s) (ht : CurrentDual η S.V T) (β : ℝ) (v : Fin N → ℝ) :
    OutsideBound η β (S.V.act v) (laxGate F h₁ s hs 0) s
      (outsideConstant (averageCost B) (stableCost η B T) ‖η.jcur2 (S.V.act v)‖) 5 := by
  intro k _ m hsize
  obtain ⟨hs',hbound⟩ := outside_arithmetic (averageCost_nonneg B)
    (stableCost_nonneg η B T) (norm_nonneg _) k (Mark.width m) hb.size hsize
  exact (mark_iterate h₁ hs he h₂ hk h₆ hy Sec hb ht β m v k hs').trans hbound

end Turn

open Turn Filter

/-- The exterior estimate in gt:lem:block(ii), for any spin direction. -/
theorem outside_bound [NeZero d] {η : Bond d} {y : Fin N → ℝ}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {F : LaxData S ι} (he : η.h = toCfg S.h) (h₁ : F.R1) (h₂ : F.R2)
    (hk : F.κX ≠ 0) (h₅ : F.R5) (h₆ : F.R6 y) (hy : y ≠ 0) (h₈ : F.R8)
    (v : Fin N → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in atTop, ∀ hs : 1 ≤ s, ∀ β : ℝ,
      OutsideBound η β (S.V.act v) (laxGate F h₁ s hs 0) s C 5 := by
  obtain ⟨B⟩ := family_size F h₈
  obtain ⟨T,ht⟩ := Kpz.ThermalRegister.current_dual he
  have hd := stableCost_nonneg η B T
  refine ⟨_,outsideConstant_pos (averageCost_nonneg B) hd
    (norm_nonneg (η.jcur2 (S.V.act v))),?_⟩
  filter_upwards [B.eventually_good] with s hb hs β
  obtain ⟨_,_,h⟩ := h₅
  obtain ⟨Sec,_⟩ := h s hs
  exact outside_good h₁ hs he h₂ hk h₆ hy Sec hb ht β v

end Kpz.ThermalCurrent
