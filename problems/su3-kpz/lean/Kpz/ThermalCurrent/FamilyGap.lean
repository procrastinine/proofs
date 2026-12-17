import Kpz.ThermalCurrent.FamilySize
import Kpz.ThermalCurrent.Observed

/-!
# The singleton contribution to the scalar renewal gap

The loss of squared spin in a one-site thermal block is explicit. Its
positive probability provides a common gap estimate at zero and at
large rapidity, even when the longer blocks are treated as lossless.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport ScalarBlock

variable [NeZero d] {η : Bond d} {β σ : ℝ}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

variable {v : Fin N → ℝ} [Nonempty (ι s)]


omit [NeZero d] in
theorem lax_kappa_pos (hp : F.κX ≠ 0) : 0 < F.κ := by
  have h := S.cV_pos
  have c := S.𝔤.Cadj_pos
  unfold LaxData.κ
  positivity

omit [NeZero d] [Nonempty (ι s)] in
theorem lax_rotates : Rotates (laxGate F h₁ s hs u) (F.aux s) S.V := by
  intro b
  exact Rof_comm_of (F.aux s) _ _ _ _ _ (Xof_comm_E (F.aux s) b)

omit [Nonempty (ι s)] in
theorem lax_input (he : η.h = toCfg S.h) (h₅ : F.R5)
    (ha : 0 < (F.aux s).cT) (hv : S.V.act v ≠ 0) :
    Nonempty (SpinInput η S.V v (F.aux s) (laxGate F h₁ s hs u)) := by
  obtain ⟨_,_,hm⟩ := h₅
  obtain ⟨sec,_⟩ := hm s hs
  exact ⟨⟨S.h,he,S.h_inv,lax_rotates F h₁ hs u,sec,ha,
    fun h => hv (by rw [h,S.V.act_zero])⟩⟩

theorem lax_fresh (η : Bond d) (β : ℝ) (h₅ : F.R5) :
    Fresh η β (laxGate F h₁ s hs u) := by
  obtain ⟨_,hl,ha,_⟩ := lax_absorption h₁ h₅ hs u
  exact fresh_of_absorbs η β ha (half_pos (Real.log_pos (by norm_num : (1:ℝ)<2))) hl

omit [Nonempty (ι s)] in
theorem singleton_gap (hκ : 0 < F.κ) (hk : F.κ ≤ F.W s) (β : ℝ)
    (B : SpinInput η S.V v (F.aux s) (laxGate F h₁ s hs u)) :
    F.κ / (u^2+F.W s) ≤
      1 - ‖through η β (laxGate F h₁ s hs u) ((F.aux s).act v) 0‖^2 := by
  have hd := lax_W_pos F h₁ hs u
  have he := (div_le_one hd).mpr (hk.trans (le_add_of_nonneg_left (sq_nonneg u)))
  have hp : 0 < F.κ / (u^2+F.W s) := by positivity
  rw [through, transmission_single η β (chargeGate_lax F h₁ hs u v) B.nonzero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs,laxLam]
  nlinarith

namespace FamilySize

variable {F} {H : FamilySize F} {D w : ℝ}

def gapCost (H : FamilySize F) (L : Law) := 2*(1+H.hi)/(L.w 0 * F.κ)

omit [NeZero d] in
theorem gapCost_pos (hκ : 0 < F.κ) (L : Law) : 0 < H.gapCost L := by
  have hc := H.hi_pos
  have hd := L.wpos 0
  unfold gapCost
  positivity

omit [Nonempty (ι s)] in
theorem Good.gap (h : H.Good s) (hκ : 0 < F.κ)
    (hsw : (s:ℝ)^2 ≤ w) (huw : u^2 ≤ w) (β : ℝ) (L : Law)
    (hd : H.gapCost L ≤ D)
    {h₁ : F.R1} {hs : 1 ≤ s}
    (B : SpinInput η S.V v (F.aux s) (laxGate F h₁ s hs u)) :
    Gap L (through η β (laxGate F h₁ s hs u) ((F.aux s).act v)) w D := by
  have hp := lax_W_pos F h₁ hs u
  have hw := (sq_pos_of_pos h.size).trans_le hsw
  have hD := (gapCost_pos hκ L).trans_le hd
  have hl := L.wpos 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (singleton_gap F h₁ hs u hκ h.valid β B) hl.le) (mul_nonneg hD.le hw.le))
  rw [gapCost, div_le_iff₀ (by positivity)] at hd
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hp]
  have he : u^2+F.W s ≤ (1+H.hi)*w := by
    rw [add_mul,one_mul]
    exact add_le_add huw (h.wu.trans (mul_le_mul_of_nonneg_left hsw H.hi_pos.le))
  nlinarith only [he, mul_le_mul_of_nonneg_right hd hw.le]

end FamilySize
end Kpz.ThermalCurrent
