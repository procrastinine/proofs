import Kpz.YangianCorrected.PairInvariant

/-!
# Jets and operator bounds for interchanging two unitary approximations
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


open Doublet Metric

section
variable {β : Type} [Fintype β] [DecidableEq β] {D : ℝ} {n : ℕ}

def linear (f : Mat α →ₐ[ℂ] Mat β) := f.toLinearMap.toContinuousLinearMap

lemma embed_jet (f : Mat α →ₐ[ℂ] Mat β) {U : ℂ → Mat α}
    {P : PowerSeries (Mat α)} (h : Jet n U P) :
    Jet n (fun z => f (U z)) (PowerSeries.map f.toRingHom P) := by
  exact (h.map (linear f)).congr fun m _ => by rw [coeff_mk,coeff_map]; rfl

lemma embed_smooth (f : Mat α →ₐ[ℂ] Mat β) {U : ℂ → Mat α}
    (h : DifferentiableOn ℂ U (ball 0 (1/2))) :
    DifferentiableOn ℂ (fun z => f (U z)) (ball 0 (1/4)) :=
  (linear f).differentiable.comp_differentiableOn
    (h.mono (Metric.ball_subset_ball (by norm_num)))

end

variable {U : ℂ → PairM (SymIdx 2 s) α} {V : ℂ → PairM (SymIdx 2 t) α}
    {D : ℝ} {p k : ℕ}
    (hu : Approximation M k s D U) (hv : Approximation M k t D V)
include hu hv

lemma products_smooth :
    DifferentiableOn ℂ (inOrder U V) (ball 0 (1/4)) ∧
    DifferentiableOn ℂ (reversed U V) (ball 0 (1/4)) := by
  have h := embed_smooth (Mixed.left (SymIdx 2 s) (SymIdx 2 t) α) hu.differentiable
  have h' := embed_smooth (Mixed.right (SymIdx 2 s) (SymIdx 2 t) α) hv.differentiable
  exact ⟨h.mul h',h'.mul h⟩

lemma products_jet (hs : t ≤ s) (hk : p ≤ k) :
    Jet (order p t) (inOrder U V) (direct M s t * indirect M s t) ∧
    Jet (order p t) (reversed U V) (indirect M s t * direct M s t) := by
  have hp : order p t ≤ order k s := Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.log_mono_right hs) _) (Nat.add_le_add_right hk _)
  have ht : order p t ≤ order k t := Nat.mul_le_mul_left _ (Nat.add_le_add_right hk _)
  have hx := embed_jet (Mixed.left (SymIdx 2 s) (SymIdx 2 t) α) (hu.formal.restrict hp)
  have hy := embed_jet (Mixed.right (SymIdx 2 s) (SymIdx 2 t) α) (hv.formal.restrict ht)
  exact ⟨hx.mul hy,hy.mul hx⟩

def growth (D : ℝ) := Real.exp (error 0 1 D + Real.exp (4*D))

omit hv in
lemma bounded [Nonempty α] {z : ℂ} (hz : ‖z‖ < 1/2) : ‖U z‖ ≤ growth D := by
  refine (hu.exponential hz).trans (Real.exp_le_exp.mpr ?_)
  have e : error k 1 D = error 0 1 D := by simp [error]
  rw [e]
  have hp : 0 ≤ error 0 1 D + Real.exp (4*D) := by unfold error; positivity
  linarith [mul_le_mul_of_nonneg_left hz.le hp]

lemma products_bounded [Nonempty α] (z : ℂ) (hz : ‖z‖ < 1/4) :
    ‖inOrder U V z‖ ≤ growth D ^ 2 ∧ ‖reversed U V z‖ ≤ growth D ^ 2 := by
  have h := (norm_embedding (Mixed.left (SymIdx 2 s) (SymIdx 2 t) α) left_adj (U z)).trans
    (bounded hu (by linarith))
  have h' := (norm_embedding (Mixed.right (SymIdx 2 s) (SymIdx 2 t) α) right_adj (V z)).trans
    (bounded hv (by linarith))
  rw [sq]
  have hn : 0 ≤ growth D := (Real.exp_pos _).le
  exact ⟨(norm_mul_le ..).trans (mul_le_mul h h' (norm_nonneg _) hn),
    (norm_mul_le ..).trans (mul_le_mul h' h (norm_nonneg _) hn)⟩

end Kpz.Yangian.Corrected.Symmetric.Pair

