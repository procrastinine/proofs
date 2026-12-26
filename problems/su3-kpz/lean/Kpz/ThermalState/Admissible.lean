import Kpz.ThermalState.Embedding

/-!
# States with a conserved field

The state of an open chain can contain a field on every site in addition to the interaction. The interaction alone generates the time evolution. Expectations do not depend on the time as long as
the interaction conserves the sum of the fields.
-/

noncomputable section
open Matrix
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

/-- An energy `H₀` that generates the dynamics and the exponent `H` of a state that does not change in time. -/
structure Stationary {ι : Type*} [Fintype ι] (H₀ H : Matrix ι ι ℂ) : Prop where
  energy : H₀ᴴ = H₀
  state : Hᴴ = H
  commute : Commute H H₀

/-- A thermal state is stationary for its own energy. -/
theorem Stationary.refl {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (h : Hᴴ = H) : Stationary H H := ⟨h,h,Commute.refl H⟩

variable {d : ℕ} [NeZero d] {η : Bond d} {ψ : One d}

/-- A Hermitian matrix on one site whose sum over the sites is conserved by the interaction. -/
structure Admissible (η : Bond d) (ψ : One d) : Prop where
  herm : ψᴴ = ψ
  conserved : η.Conserves ψ

theorem Admissible.zero (η : Bond d) : Admissible η 0 := ⟨conjTranspose_zero,conserves_zero η⟩

theorem Admissible.exponent (h : Admissible η ψ) (β : ℝ) (n : ℕ) : (fieldEnergy η β ψ n)ᴴ = fieldEnergy η β ψ n := fieldEnergy_herm η β h.herm n

theorem Admissible.stationary (h : Admissible η ψ) (β : ℝ) (n : ℕ) : Stationary (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) :=
  ⟨η.HZ_conjTranspose 0 (n+1),h.exponent β n,fieldEnergy_commute η β h.conserved n⟩

/-- The state commutes with the total charge if the charge is conserved and commutes with the field on each site. -/
theorem Admissible.total (_ : Admissible η ψ) {q : One d} (hc : η.Conserves q) (hq : Commute q ψ) (β : ℝ) (n : ℕ) :
    Commute (fieldEnergy η β ψ n) (∑ i : Fin (n+1), loc i q) := by
  refine ((η.HZ_comm_total hc 0 (n+1)).smul_left β).sub_left (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_)
  by_cases h : i = j
  · subst h
    change loc i ψ * loc i q = loc i q * loc i ψ
    rw [loc_mul_loc, loc_mul_loc, hq.eq]
  · exact loc_comm h _ _

end Kpz.ThermalState
