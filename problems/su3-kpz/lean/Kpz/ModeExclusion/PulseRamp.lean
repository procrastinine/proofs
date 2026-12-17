import Kpz.ModeExclusion.PulseVariance
import Kpz.ModeExclusion.PulseLayers
import Kpz.ModeExclusion.ScalarBlock

/-!
# A smoothed scalar pulse

An averaged interval has a ramp of length m at either edge. A second
average over k offsets allows the spin comparison to use k consecutive
cuts on the right. The stack-gradient identity is exact on this pulse.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

open Kpz.Profile.Optical
variable {E : Mat (ι × κ)}
  (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
  (ht : tauA D = 0)
  (hS : IsDefiningSU S) (ha : a < d) (ha₁ : 1 ≤ a) (hb : b < d) (hb₁ : 1 ≤ b)
  (hs : 1 ≤ s) (hu : 1 ≤ t) (hw : 2*halfWidth b t ≤ halfWidth a s)


open Kpz.ModeExclusion.Microscopic

def ends (m L : ℕ) (x : Hs d) :=
  (2:ℂ)⁻¹ • observe d (spread m x - Sh L (spread m x))

lemma ends_norm (m L : ℕ) (x : Hs d) : ‖ends m L x‖ ≤ ‖spread m x‖ := by
  rw [ends,norm_smul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
  have h := (observe_norm _).trans (norm_sub_le (spread m x) (Sh L (spread m x)))
  rw [LinearIsometryEquiv.norm_map] at h
  linarith only [h]

lemma ends_sub (m L : ℕ) (x y : Hs d) :
    ends m L (x-y) = ends m L x - ends m L y := by
  simp only [ends,spread_sub,map_sub,smul_sub]
  abel

lemma ends_smul (m L : ℕ) (z : ℂ) (x : Hs d) :
    ends m L (z • x) = z • ends m L x := by
  simp only [ends,spread,map_smul,cutMean_smul,←smul_sub]
  rw [smul_comm]

lemma ends_eq (m L : ℕ) (x : Hs d) :
    ends m L x = (2:ℂ)⁻¹ • cutMean m (fun i =>
      observe d (Sh i x) - observe d (Sh ((i:ℤ)+L) x)) := by
  simp only [ends,spread,map_cutMean,map_sub,cutMean_sub,Sh_add,add_comm (L:ℤ)]

lemma ends_average (m L k : ℕ) (f : ℕ → Hs d) :
    ends m L (cutMean k f) = cutMean k (fun i => ends m L (f i)) := by
  have he : spread m (cutMean k f) = cutMean k (fun i => spread m (f i)) := by
    simp only [spread,map_cutMean]
    exact cutMean_comm m k _
  simp only [ends,he,map_cutMean,← cutMean_sub,←cutMean_smul]

def ramp (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (ha₁ : 1 ≤ a) (ha : a < d) (k m L : ℕ) : Hs d :=
  (2:ℂ)⁻¹ • spread m (spread k (Sh 1 (mark hS R ha₁ ha 0 L)))

variable (he : Eᴴ * E = 1)
include h hS ha ha₁ hb hb₁ he

lemma Tangent.interval (L : ℕ) :
    let H := W.realGate S hS hb.le hb₁ v
    let P := pairedRow hS R W ha.le ha₁ hb.le hb₁ v
    let x := Sh 1 (mark hS R ha₁ ha 0 L)
    H.Trow x - x = (2:ℂ)⁻¹ • (P.bn D 0 - P.bn D L) := by
  intro H P
  induction L with
  | zero => simp [mark]
  | succ L ih =>
    dsimp only at ih ⊢
    have h₁ := Tangent.gradient he h hS ha ha₁ hb.le hb₁ L
    have h₂ := congrArg (fun x => Sh 1 x) h₁
    change Sh 1 (P.bn D ((L:ℤ)-1) - P.bn D L) =
      Sh 1 ((2:ℂ) • (H.Trow (increment hS R ha₁ ha 0 L) - increment hS R ha₁ ha 0 L)) at h₂
    rw [map_sub,bn_translate P D (_-1),bn_translate P D L, Sh_add,Sh_add,
      show (1:ℤ) + (L-1) = L by omega,←bn_translate,←bn_translate,
      map_smul,map_sub,←H.Trow_Sh] at h₂
    unfold mark at ih
    rw [mark,sum_range_succ,map_add,map_add,add_sub_add_comm,ih,
      ←(inv_smul_eq_iff₀ (two_ne_zero : (2:ℂ) ≠ 0)).mpr h₂,←smul_add,
      sub_add_sub_cancel,Nat.cast_succ,add_comm (1:ℤ)]

include hu in
lemma Tangent.ramp_change (k m L : ℕ) :
    let P := pairedRow hS R W ha.le ha₁ hb.le hb₁ v
    let Y := observe d (ramp hS R ha₁ ha k m L)
    (regular_rectangle S W hS hb.le hb₁ hu v).act Y - Y =
      cutMean k (fun i => ends m L (Sh i ((2:ℂ)⁻¹ • P.bn D 0))) := by
  intro P Y
  let H := W.realGate S hS hb.le hb₁ v
  dsimp only [Y,ramp]
  rw [Regular.act_observe,←map_sub,map_smul,spread_equivariant H.shComm_Trow,
    spread_equivariant H.shComm_Trow,←smul_sub,←spread_sub,←spread_sub,
    Tangent.interval h hS ha ha₁ hb hb₁ he L,bn_translate _ D L,←ends_average]
  change _ = ends m L (spread k ((2:ℂ)⁻¹ • P.bn D 0))
  have hsm (c : ℂ) (x : Hs d) (w : ℕ) : spread w (c • x) = c • spread w x := by
    simp only [spread,map_smul,cutMean_smul]
  simp only [ends,hsm,spread_sub,spread_shift,map_sub,map_smul,smul_sub,pairedRow]
  rfl

end Kpz.ModeExclusion.Quantum
