import Kpz.ThermalCurrent.VertexSpan

/-!
# Iteration of a nearly invariant multiplet

If the distance from the multiplet grows by at most δ in a single
step, the accumulated distance after k steps is bounded by 2 k δ
for 2 k δ ≤ 1. If the physical expectation vanishes on both the
multiplet and its image, only this error contributes to the change
of the expectation. Its size is then quadratic in the number of steps.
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

variable {D : Fin N → Obs d n} {δ ξ : ℝ} {Q : Obs d n}

def Stable (R : Gate α d) (D : Fin N → Obs d n) (δ : ℝ) : Prop :=
  ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (X : Joint γ d n), Multiplet D X →
    ∃ Y : Joint (α × γ) d n, Multiplet D Y ∧ ‖through R X - Y‖ ≤ δ * ‖X‖

def Averaged (R : Gate α d) (P : Obs d n) (ξ : ℝ) : Prop :=
  ∀ {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] (X : Joint γ d n),
    ‖contract P (through R X) - siteHom α γ (contract P X)‖ ≤ ξ * ‖X‖

def stackValue (R : Gate α d) (k : ℕ) (Q : Obs d n) : Joint (Regs α k) d n :=
  (R.pow k).Ugᴴ * siteHom _ _ Q * (R.pow k).Ug

theorem stack_zero (R : Gate α d) (Q : Obs d n) :
    stackValue R 0 Q = siteHom (Regs α 0) _ Q := by
  suffices h : (Gate.unitGate d).Ugᴴ * siteHom Unit _ Q * (Gate.unitGate d).Ug =
      siteHom Unit _ Q from h
  rw [Gate.unitGate_Ug,conjTranspose_one, Matrix.one_mul,Matrix.mul_one]

theorem stack_next (R : Gate α d) (k : ℕ) (Q : Obs d n) :
    stackValue R (k+1) Q = through R (stackValue R k Q) := by
  suffices h : (R.stack (R.pow k)).Ugᴴ * siteHom (α × Regs α k) _ Q * (R.stack (R.pow k)).Ug =
      through R (stackValue R k Q) from h
  rw [Gate.stack_Ug,conjTranspose_mul,through,stackValue,
    map_mul,map_mul,eB2_conjTranspose,eB2_site]
  simp only [Matrix.mul_assoc]

theorem averaged_error (h₀ : ∀ a, ntr (P * D a) = 0)
    (h₁ : ∀ a, contract P (R.Ugᴴ * siteHom α _ (D a) * R.Ug) = 0)
    (ha : Averaged R P ξ) [Nonempty γ] {Y : Joint γ d n} (hy : Multiplet D Y)
    (X : Joint γ d n) : ‖contract P (through R X)‖ ≤ ‖contract P X‖ + ξ * ‖X-Y‖ := by
  have he := ha (X-Y)
  rw [through_sub,map_sub,hy.through_mean h₁,sub_zero,map_sub,hy.mean h₀,sub_zero] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he (norm_siteHom _ _)).trans_eq
    (add_comm _ _))

variable [NeZero d] [Nonempty α]

theorem stack_bound (R : Gate α d) (k : ℕ) (Q : Obs d n) :
    ‖stackValue R k Q‖ ≤ ‖Q‖ :=
  (sandwich_norm (R.pow k).Ug_unitary.1 _).trans (norm_siteHom _ _)


theorem iterate (h₀ : ∀ a, ntr (P * D a) = 0)
    (h₁ : ∀ a, contract P (R.Ugᴴ * siteHom α _ (D a) * R.Ug) = 0)
    (ha : Averaged R P ξ) (hs : Stable R D δ) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ)
    (hq : Multiplet D (siteHom (Regs α 0) _ Q)) (k : ℕ)
    (hk : 2 * k * δ ≤ 1) :
    ‖contract P (stackValue R k Q)‖ ≤ (k:ℝ)^2 * ξ * δ * ‖Q‖ := by
  suffices h : (∃ Y, Multiplet D Y ∧ ‖stackValue R k Q - Y‖ ≤ 2 * k * δ * ‖Q‖) ∧
      ‖contract P (stackValue R k Q)‖ ≤ (k:ℝ)^2 * ξ * δ * ‖Q‖ from h.2
  induction k with
  | zero =>
    rw [stack_zero]
    exact ⟨⟨_,hq,by simp⟩, by simp [hq.mean h₀]⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    have hk' : 2 * (k:ℝ) * δ ≤ 1 := by nlinarith only [hk,hδ]
    obtain ⟨⟨Y,hy,hb⟩,het⟩ := ih hk'
    have hy' : ‖Y‖ ≤ 2 * ‖Q‖ := by
      have hd := hb.trans (mul_le_of_le_one_left (norm_nonneg Q) hk')
      rw [norm_sub_rev] at hd
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add hd (stack_bound R k Q)).trans_eq
        (two_mul _).symm)
    obtain ⟨Z,hz,he⟩ := hs Y hy
    rw [stack_next, Nat.cast_succ]
    constructor
    · refine ⟨Z,hz,(norm_sub_le_norm_sub_add_norm_sub _ (through R Y) _).trans ?_⟩
      rw [← through_sub]
      exact (add_le_add ((through_bound _ _).trans hb)
        (he.trans (mul_le_mul_of_nonneg_left hy' hδ))).trans_eq (by ring)
    · refine (averaged_error h₀ h₁ ha hy _).trans
        ((add_le_add het (mul_le_mul_of_nonneg_left hb hξ)).trans ?_)
      nlinarith only [show 0 ≤ ξ * δ * ‖Q‖ by positivity]

end Turn
end Kpz.ThermalCurrent
