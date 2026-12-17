import Kpz.ThermalRegister.CutLayers
import Kpz.ThermalRegister.CutFactorial

/-!
# Locality at one end with an interaction at the opposite end

Even in the presence of a fixed interaction at the opposite boundary,
the relative exponential is approximated in norm by exactly the same
local patch. The approximation is uniform in chain length.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Kpz.ThermalState.Amplification

variable [NeZero d] (η : Bond d) (t : ℝ)
    {i j : Fin (n+1)} {X Y Z : Joint α d (n+1)} {B D : ℝ}

def layerCost (η : Bond d) (t D : ℝ) := max (4 * |t| * ‖η.h‖) (2 * (|t| * D))

def rapidCost (η : Bond d) (t B D q : ℝ) :=
  Real.exp (2 * (|t| * B) + q * layerCost η t D * Real.exp (layerCost η t D))

def remoteCost (η : Bond d) (t B D : ℝ) := rapidCost η t B D 2

lemma remoteCost_pos (B D : ℝ) : 0 < remoteCost η t B D := Real.exp_pos _

lemma patch_far (hz : OnSite j Z) (hx : Commute X Z)
    (he : (offset i j).natAbs = n) (hl : l+1 = n) :
    Commute (patch η i X l) Z := by
  rw [patch]
  exact (hz _ (nearH_away η i (by omega))).symm.add_left hx

variable [Nonempty α]

set_option maxHeartbeats 450000 in
theorem remote_layer_of_norm {q : ℝ} (hq : 2 ≤ q) (hx : OnSite i X) (hy : OnSite i Y) (hz : OnSite j Z) (hd : ‖Z‖ ≤ D)
    (hB : 0 ≤ B) (hb : ‖X‖ ≤ B) (hb' : ‖Y‖ ≤ B) (he : (offset i j).natAbs = n)
    (h₁ : Commute X Z) (h₂ : Commute Y Z) (hl : l ≤ n) :
    let E := relative (free η α n + X + Z) (free η α n + Y + Z) (-t)
    ‖E‖ ≤ 2 * remoteCost η t B D ∧
    ‖E - ratio η i X Y t l‖ ≤ rapidCost η t B D q * (1/q)^l := by
  let H r := direct (pair η i X Y t r)
  let L := lastLayer H n (endLayer t Z)
  have hh : Layers L (corner (1 : Joint α d (n+1))) (layerCost η t D) := by
    refine append_layer (pair_layers η i X Y t hx hy) (endLayer_corner Z t) ?_
      (le_max_left _ _) ?_
    · exact fun r hr => endLayer_inner η i X Y Z t
        (patch_far η hz h₁ he hr) (patch_far η hz h₂ he hr)
    exact (mul_le_mul_of_nonneg_left (endLayer_norm Z t hd) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_max_right _ _)
  have hh' : ‖L 0‖ ≤ |t| * B := by
    unfold L lastLayer
    rw [ite_eq_left (Nat.zero_le _)]
    exact pair_zero η i X Y t hB hb hb'
  have hi : imaginary (L (n+1)) 1 (corner (1 : Joint α d (n+1))) =
      corner (relative (free η α n + X + Z) (free η α n + Y + Z) (-t)) := by
    unfold L lastLayer
    rw [ite_eq_right (by omega)]
    exact endLayer_full η i X Y Z t
  have hj' : imaginary (L l) 1 (corner (1 : Joint α d (n+1))) =
      corner (ratio η i X Y t l) := by
    unfold L lastLayer
    rw [ite_eq_left hl]
    exact pair_corner η i X Y t l
  constructor
  · have h := hh.bounded (n+1)
    rw [hi,corner_norm,corner_norm,norm_one,one_mul] at h
    exact h.trans (by unfold remoteCost rapidCost; gcongr)
  · have h := hh.scaled_tail hq (hl.trans (Nat.le_succ _))
    rw [hi,hj',corner_sub,corner_norm,corner_norm,norm_one,one_mul] at h
    exact h.trans (by unfold rapidCost; gcongr)

theorem remote_layer {q : ℝ} (hq : 2 ≤ q) (hx : OnSite i X) (hy : OnSite i Y) (hz : Perturbation j Z D)
    (hB : 0 ≤ B) (hb : ‖X‖ ≤ B) (hb' : ‖Y‖ ≤ B) (he : (offset i j).natAbs = n)
    (h₁ : Commute X Z) (h₂ : Commute Y Z) (hl : l ≤ n) :
    let E := relative (free η α n + X + Z) (free η α n + Y + Z) (-t)
    ‖E‖ ≤ 2 * remoteCost η t B D ∧
    ‖E - ratio η i X Y t l‖ ≤ rapidCost η t B D q * (1/q)^l :=
  remote_layer_of_norm η t hq hx hy hz.site hz.bound hB hb hb' he h₁ h₂ hl

theorem remote_ratio_at {q : ℝ} (hq : 2 ≤ q) (hx : Perturbation i X B) (hz : Perturbation j Z D)
    (he : (offset i j).natAbs = n) (h₁ : Commute X Z) (hl : l ≤ n) :
    let F := free η α n
    let H := F + Z
    let K := F + X + Z
    ‖relative K H t‖ ≤ 2 * remoteCost η (-t) B D ∧
    ‖relative H K t‖ ≤ 2 * remoteCost η (-t) B D ∧
    ‖relative H K t - ratio η i 0 X (-t) l‖ ≤ rapidCost η (-t) B D q * (1/q)^l := by
  have h₀ : ‖(0 : Joint α d (n+1))‖ ≤ B := norm_zero.trans_le hx.nonneg
  have ha := remote_layer η (-t) hq hx.site (zero_onSite _) hz hx.nonneg hx.bound h₀ he
    h₁ (Commute.zero_left _) hl
  have hb := remote_layer η (-t) hq (zero_onSite _) hx.site hz hx.nonneg h₀ hx.bound he
    (Commute.zero_left _) h₁ hl
  simp only [add_zero,neg_neg] at ha hb
  exact ⟨ha.1,hb⟩

theorem remote_ratio (hx : Perturbation i X B) (hz : Perturbation j Z D)
    (he : (offset i j).natAbs = n) (h₁ : Commute X Z) (hl : l ≤ n) :
    let F := free η α n
    let H := F + Z
    let K := F + X + Z
    ‖relative K H t‖ ≤ 2 * remoteCost η (-t) B D ∧
    ‖relative H K t‖ ≤ 2 * remoteCost η (-t) B D ∧
    ‖relative H K t - ratio η i 0 X (-t) l‖ ≤ remoteCost η (-t) B D * (1/2)^l :=
  remote_ratio_at η t le_rfl hx hz he h₁ hl

end Auxiliary
end Kpz.ThermalTransport
