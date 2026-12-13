module

public import Quench.Network.Eigen

/-!
# The vacuum in Fourier coordinates and the energy cost of a nonzero charge
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}


variable (Ω : Ground P (ZMod Q)) {σ : ZMod Q → ℝ}

def vac (a : X) := (Ω.x a : ℂ)

theorem vac_eigen : Eigen P Ω.energy (vac Ω) := complexify Ω.eigen

theorem vac_zero : (table J Q *ᵥ vac Ω) 0 ≠ 0 := by
  rw [at_zero]
  intro h
  have hr := congrArg Complex.re h
  rw [Complex.re_sum] at hr
  exact (sum_pos (s := univ) (f := Ω.x) (fun i _ => Ω.pos i) univ_nonempty).ne' hr

theorem vac_simple (hp : ∀ j, 0 < P.field j) (h : Eigen P Ω.energy v) :
    ∃ c : ℂ, v = c • vac Ω :=
  simple_complex (fun _ => Ω.simple hp) h

theorem real_lower {x : X → ℝ} (hx : x ≠ 0) (he : P.H R *ᵥ x = e • x) :
    Ω.energy ≤ e := by
  have h := Ω.minimum x
  rw [he,dotProduct_smul,smul_eq_mul] at h
  exact (mul_le_mul_iff_left₀ (Heat.norm_pos hx)).mp h

theorem Eigen.lower (h : Eigen P e v) (hv : v ≠ 0) : Ω.energy ≤ e := by
  obtain ⟨x,hx,he⟩ := real_part hv h
  exact real_lower Ω hx he

theorem Eigen.above (h : Eigen P e v) (hv : v ≠ 0)
    (hp : ∀ j, 0 < P.field j) (hs : s ≠ 0) (hc : Charge s v) :
    Ω.energy < e := by
  refine lt_of_le_of_ne (h.lower Ω hv) ?_
  intro he
  subst e
  obtain ⟨c,rfl⟩ := vac_simple Ω hp h
  have hn : c ≠ 0 := fun hz => hv (by rw [hz,zero_smul])
  have hz := hc.zero (k := 0) (by simpa [total] using hs)
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hz
  exact mul_ne_zero hn (vac_zero Ω) hz

variable [Nonempty J]

theorem Lowest.vacuum (O : Lowest P (0:R)) : O.energy = Ω.energy := by
  refine le_antisymm (O.minimum ?_ ((vac_eigen Ω).block_action _))
    (O.physical_eigen.lower Ω O.physical_ne)
  intro hz
  exact vac_zero Ω (congrFun hz ⟨0,by simp [total]⟩)

theorem Lowest.proportional (hp : ∀ j, 0 < P.field j) (O : Lowest P (0:R)) :
    ∃ c : ℂ, c ≠ 0 ∧ O.physical = c • vac Ω := by
  have he := O.physical_eigen
  rw [O.vacuum Ω] at he
  obtain ⟨c,hc⟩ := vac_simple Ω hp he
  exact ⟨c,fun h => O.physical_ne (by rw [hc,h,zero_smul]),hc⟩

theorem Lowest.above (F : Lowest P s) (hp : ∀ j, 0 < P.field j)
    (hs : s ≠ 0) (L : Ω.First σ) : L.level ≤ F.energy := by
  obtain ⟨x,hx,he⟩ := real_part F.physical_ne F.physical_eigen
  exact L.minimal hx he (F.physical_eigen.above Ω F.physical_ne hp hs F.physical_charge)

end Quench.FK.Network.Fourier
end
