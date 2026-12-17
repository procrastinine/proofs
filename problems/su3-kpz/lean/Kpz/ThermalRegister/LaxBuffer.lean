import Kpz.ThermalRegister.Uniform
import Kpz.ThermalRegister.CurrentCovariance
import Kpz.ThermalCurrent.SectorOrder

/-!
# Thermal buffers from a two-eigenvalue Lax family

Alongside tracial absorption it suffices to bound the polynomial
growth of the register dimension and of the elementary ratios of
Casimir differences. No reality assumption on the block densities
or interchange relation between auxiliary spaces is needed.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


open Real Kpz.Experiment Kpz.Singlet Kpz.ThermalTransport

/-- Casimir condition on the register alone. -/
def RatioCriterion (A : Rep S.𝔤 α) (b : ℝ) : Prop :=
  ∃ (Sec : LaxData.Sectors A.T) (D : Ratios A Sec),
    Function.Injective D.eigen ∧ ∀ i, i ≠ 0 → 1 ≤ |D.D i| ∧ |D.D i| ≤ b

theorem sector_nonempty (Sec : LaxData.Sectors A.T) : Nonempty α := by
  rcases isEmpty_or_nonempty α with h | h
  · exact False.elim (Sec.nonzero 0 (LinearMap.ext fun X => Matrix.ext fun i => isEmptyElim i))
  exact h

variable [NeZero d] {η : Bond d} {γ : ℕ → Type} [∀ s, Fintype (γ s)]
  [∀ s, DecidableEq (γ s)] {F : LaxData S γ} {s : ℕ}

def laxScales (h₁ : F.R1) (hs : 1 ≤ s) {Sec : LaxData.Sectors (F.aux s).T}
    (D : Ratios (F.aux s) Sec) (hi : Function.Injective D.eigen) {b : ℝ} (hb : 1 ≤ b)
    (hD : ∀ i, i ≠ 0 → 1 ≤ |D.D i| ∧ |D.D i| ≤ b) :
    Scales (A := F.aux s) Sec (laxGate F h₁ s hs 0) b where
  D := D.D
  lower i h := (hD i h).1
  upper i h := (hD i h).2
  size := hb
  closed := D.closed Sec hi
  balance := D.reversible _ (κ := F.κX) (c := F.c s) (u := 0)
    (h₁ s hs).1 (h₁ s hs).2 rfl
  skew := lax_R_star F h₁ hs

/-- A uniform buffer in both directions, for every positive width. -/
theorem lax_buffer (he : η.h = toCfg S.h) (β : ℝ) (h₁ : F.R1) (h₅ : F.R5)
    {p : ℕ} (hd : ∀ s, 1 ≤ s → Fintype.card (γ s) ≤ (s+1)^p)
    (hD : ∀ s, 1 ≤ s → RatioCriterion (F.aux s) (((s:ℝ)+1)^p)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s, ∀ hs : 1 ≤ s,
      BufferDecay K (6*p+1) s (weightedStep η β (laxGate F h₁ s hs 0)) ∧
      BufferDecay K (6*p+1) s (reverseWeight η β (laxGate F h₁ s hs 0)) := by
  obtain ⟨a,ha⟩ := supersolutions F h₅
  obtain ⟨c,H,hc,hH,h⟩ := thermal_rate η β
  let K := max 1 (max (cost η β H) (timeFactor a/c))
  have hk : cost η β H ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hk' : timeFactor a/c ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,le_max_left ..,fun s hs => ?_⟩
  obtain ⟨P,D,hi,hD⟩ := hD s hs
  have := sector_nonempty P
  have hB : 1 ≤ ((s:ℝ)+1)^p := one_le_pow₀ (by simp)
  let C := laxScales h₁ hs D hi hB hD
  obtain ⟨m,hz,hp,ht,hb⟩ := ha s hs P
  have hh := time_bounds a (s := (s:ℝ)) (by exact_mod_cast hs)
  have hr := rotates_lax h₁ hs 0
  exact C.buffer he hr hc hH.le h hs le_rfl (hd s hs) (timeFactor_pos a)
    (C.blocks he hr β hz hp ht (fun i => (hb i).trans hh.2) hh.1) hk hk'

end Kpz.ThermalRegister
