import Kpz.ModeExclusion.SweepGradient

/-!
# Exact scalar gradient law at the product trace

A single bond through the rectangular sweep changes by twice the
discrete gradient of the microscopic scalar increment. This argument
uses only the finite train equation and consistency of projections.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
open Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
variable {L j : ℕ} (b : ℤ)
open scoped Kronecker


def energy (d : ℕ) [NeZero d] (x : ℤ) : Hs d := emb x 2 (swapBond d).h

lemma energy_frame (j : ℕ) :
    energy d (b+j) = emb b (j+2) ((swapBond d).bondF b (j+2) (b+j)) := by
  rw [Gate.bondF_eq_padL _ b le_rfl,emb_padL le_rfl]
  rfl

private lemma collapse {v₀ A B C : Hs d} {z w : ℂ}
    (h : Complex.I • v₀ = z • (z • (A - (Complex.I*2) • C) - z • (A - (Complex.I*2) • B)))
    (e : z*z = w) : v₀ = (2:ℂ) • (w • B - w • C) := by
  rw [← smul_sub,smul_smul,e] at h
  apply smul_right_injective _ Complex.I_ne_zero
  dsimp only
  rw [h]
  module

theorem finite_gradient (hP : S.h = swapM) (u : ℝ) (j : ℕ) :
    let G := R.realGate S hS ha.le ha₁ u
    EL (Iv b (j+2)) (G.Trow (energy d (b+j)) - energy d (b+j)) =
      EL (Iv b (j+2)) ((2:ℂ) • (increment hS R ha₁ ha u (b+j) -
        increment hS R ha₁ ha u (b+j+1))) := by
  intro G
  have hs := bond_change hS R ha₁ ha b hP u j
  dsimp only at hs
  rw [readout_gate hS R ha₁ ha,readout_gate hS R ha₁ ha] at hs
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc b] at hs
  let X := (swapBond d).bondF b (j+2) (b+j)
  have hX := emb_mem b X
  rw [energy_frame b j,map_sub,G.EL_Trow (HL_mono (Iv_subset_Iic b (j+2)) hX),
    EL_of_mem hX,toMat_emb,←emb_sub,map_smul,map_sub,
    increment,increment,map_smul,map_smul]
  refine collapse hs ?_
  rw [readScale,←sq,inv_pow,←Complex.ofReal_pow,Real.sq_sqrt]
  exact (RectangleModule.positive_denom ha₁ u s).le

lemma Last.past (h : Last x v) : v ∈ HL (Set.Iic x) := by
  intro z hz
  by_contra hv
  exact hz (h z hv).2

lemma ext_past {v w : Hs d} (hv : v ∈ HL (Set.Iic (x+1))) (hw : w ∈ HL (Set.Iic (x+1)))
    (h : ∀ j : ℕ, EL (Iv (x-j) (j+2)) v = EL (Iv (x-j) (j+2)) w) : v = w := by
  refine ext_coef fun z => ?_
  by_cases hz : SuppIn (Set.Iic (x+1)) z
  · let j := x.natAbs + Kpz.Setting.bd z
    have hi : SuppIn (Iv (x-j) (j+2)) z := by
      intro k hk
      have hu := hz hk
      have hl := natAbs_le_bd (mem_coe.mp hk)
      simp only [Set.mem_Iic] at hu
      simp only [Iv,Set.mem_ofPred_eq,j];omega
    rw [←cproj_apply_pos v hi,←cproj_apply_pos w hi]
    exact congrArg (fun y : Hs d => y z) (h j)
  rw [hv z hz,hw z hz]

/-- The energy difference between the outgoing and incoming rows. -/
theorem scalar_gradient (hP : S.h = swapM) (u : ℝ) (x : ℤ) :
    let G := R.realGate S hS ha.le ha₁ u
    G.Trow (energy d x) - energy d x =
      (2:ℂ) • (increment hS R ha₁ ha u x - increment hS R ha₁ ha u (x+1)) := by
  intro G
  have hx : energy d x ∈ HL (Set.Iic (x+1)) :=
    HL_mono ((Iv_subset_Iic x 2).trans (Set.Iic_subset_Iic.mpr (by omega))) (emb_mem _ _)
  refine ext_past (Submodule.sub_mem _ (G.Trow_mem_Iic hx) hx)
    (Submodule.smul_mem _ _ (Submodule.sub_mem _
      (HL_mono (Set.Iic_subset_Iic.mpr (show x ≤ x+1 by omega))
        (last_increment hS R ha₁ ha u x).past)
      (last_increment hS R ha₁ ha u (x+1)).past)) ?_
  intro j
  simpa only [sub_add_cancel] using finite_gradient hS R ha₁ ha (x-j) hP u j

end Kpz.ModeExclusion.Microscopic
