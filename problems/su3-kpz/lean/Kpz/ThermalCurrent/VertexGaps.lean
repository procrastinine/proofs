import Kpz.ThermalCurrent.VertexPowerScalar

/-!
# Sampling a dominant ray

The transport bounds need a power near each sufficiently large
width. If only the multiples of a fixed highest weight are
available, rounding down changes the errors in the mixed Casimir
by a bounded amount and leaves the dual coordinate bound intact.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J}

structure BoundedGaps (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  le : ∀ s, f s ≤ s
  gap : ∃ b : ℕ, ∀ s, s ≤ f s + b

namespace BoundedGaps

theorem identity : BoundedGaps id := ⟨monotone_id, fun _ => le_rfl, 0, fun _ => le_rfl⟩

theorem multiples {r : ℕ} (hr : 0 < r) : BoundedGaps (fun s => r * (s / r)) where
  mono _ _ h := Nat.mul_le_mul_left _ (Nat.div_le_div_right h)
  le s := Nat.mul_div_le s r
  gap := by
    refine ⟨r,fun s => ?_⟩
    have := Nat.mod_add_div s r
    have := Nat.mod_lt s hr
    omega

variable {f : ℕ → ℕ} (g : BoundedGaps f)
include g

theorem tendsto : Tendsto f atTop atTop := by
  obtain ⟨b,hb⟩ := g.gap
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a+b)] with s hs
  have := hb s
  omega

theorem positive : ∀ᶠ s in atTop, 1 ≤ f s :=
  g.tendsto.eventually (eventually_ge_atTop 1)

theorem growth {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {A : ∀ s, Rep G (ι s)} (h : DominantRay ω ρ)
    (hc : ∀ᶠ s : ℕ in atTop, (N:ℝ) * (A s).cT = rootCasimir ρ ((f s:ℝ) • ω)) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ s : ℕ in atTop, lo*s^2 ≤ (A s).cT ∧ (A s).cT ≤ hi*s^2 := by
  obtain ⟨s₀,hs₀,he₀⟩ := (g.positive.and hc).exists
  have hp := (h.growth hs₀ he₀).1
  obtain ⟨b,hb⟩ := g.gap
  refine ⟨DominantRay.lo N ω / 4, max 0 (DominantRay.hi N ω ρ), by positivity, ?_⟩
  filter_upwards [g.positive,hc,eventually_ge_atTop (2*b)] with s hs he hl
  obtain ⟨_,h₁,h₂⟩ := h.growth hs he
  have h₃ : (s:ℝ) / 2 ≤ f s := by
    have := hb s
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show s ≤ f s * 2 by omega)
  constructor
  · refine le_trans ?_ h₁
    rw [show DominantRay.lo N ω / 4 * (s:ℝ)^2 =
      DominantRay.lo N ω * ((s:ℝ)/2)^2 by ring]
    gcongr
  refine h₂.trans (mul_le_mul (le_max_right ..) ?_ (sq_nonneg _) (le_max_left ..))
  have : (f s:ℝ) ≤ s := by exact_mod_cast g.le s
  gcongr

theorem time {C : ℝ} (hC : 0 < C) (hs : 1 ≤ f s) :
    C * (f s:ℝ)^2 * Real.log (2*f s) ≤ C * (s:ℝ)^2 * Real.log (2*s) := by
  have : (f s:ℝ) ≤ s := by exact_mod_cast g.le s
  have h : 1 ≤ (f s:ℝ) := by exact_mod_cast hs
  have ht : 0 ≤ Real.log (2*f s) := Real.log_nonneg (by linarith)
  gcongr

end BoundedGaps

theorem PowerSite.deviations_near {b : ℕ} (D : PowerSite P root t ω ρ ν)
    (hl : t ≤ s) (hu : s ≤ t+b) (j : J) :
    |P.x j - (P.x root - (s:ℝ)*(D.grade j).val)| ≤
      PowerSite.radius ρ ν + (b:ℝ)*m := by
  have h : (t:ℝ) ≤ s := by exact_mod_cast hl
  have h' : (s:ℝ) - t ≤ b := sub_le_iff_le_add.mpr (by
    rw [add_comm]; exact_mod_cast hu)
  have k : ((D.grade j).val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (D.grade j).isLt
  rw [D.eigen j,show P.x root - (t:ℝ)*(D.grade j).val + PowerSite.shift ρ ν (D.grade j)
    - (P.x root - (s:ℝ)*(D.grade j).val) =
    PowerSite.shift ρ ν (D.grade j) + ((s:ℝ)-t)*(D.grade j).val by ring]
  refine (abs_add_le ..).trans (add_le_add (PowerSite.shift_le ..) ?_)
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg _))]
  gcongr

end Kpz.ThermalCurrent
