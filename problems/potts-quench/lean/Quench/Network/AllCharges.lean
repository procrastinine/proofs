module

public import Quench.Network.Global

/-!
# All charges at the first level even without connectivity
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

def uniformReadout (e : ℝ) : space P Q e →ₗ[ℂ] (Active Q → ℂ) where
  toFun v s := collective Ω (char s.val) v.val
  map_add' x y := by
    funext s
    simp [collective_as_form,dotProduct_add]
  map_smul' c x := by
    funext s
    simp [collective_as_form,dotProduct_smul]

variable [Nonempty J] (L : Ω.First σ) (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q (ZMod Q))

include hp hq

theorem character_at_first (s : R) (hs : s ≠ 0) :
    ∃ v : X → ℂ, Eigen P L.level v ∧ fixed P v ∧ Charge (-s) v ∧
      collective Ω (char s) v ≠ 0 := by
  have hz : ∑ i, char s i = 0 := by
    simp only [char,mul_comm s,AddChar.sum_mulShift s (ZMod.isPrimitive_stdAddChar Q)]
    simp [hs]
  have hn : char s ≠ 0 := fun h => by simpa [char] using congrFun h 0
  obtain ⟨v,he,hv,h⟩ := collective_visible Ω L hp hq _ hz hn
  refine ⟨project s v,he.project s,hv.project s,project_charge s v,?_⟩
  rw [collective_project Ω hp]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h

theorem all_charges : Function.Surjective (uniformReadout Ω L.level) := by
  let U := uniformReadout Ω L.level
  have hx (s : Active Q) (a : ℂ) : Pi.single s a ∈ LinearMap.range U := by
    obtain ⟨v,he,_,h,hn⟩ := character_at_first Ω L hp hq s.val s.property
    let x : space P Q L.level := ⟨v,mem_space.mpr he⟩
    refine ⟨(a/U x s) • x,?_⟩
    rw [map_smul]
    funext t
    rw [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    split_ifs with ht
    · subst t
      exact div_mul_cancel₀ _ hn
    have hz : U x t = 0 := collective_orthogonal Ω hp h (fun h' => ht (Subtype.ext h'))
    rw [hz,mul_zero]
  intro w
  apply LinearMap.mem_range.mp
  rw [← Finset.univ_sum_single w]
  exact Submodule.sum_mem _ (fun i _ => hx i _)

theorem multiplicity_lower : Q-1 ≤ Module.finrank ℂ (space P Q L.level) := by
  have h := LinearMap.finrank_le_finrank_of_surjective (all_charges Ω L hp hq)
  rw [Module.finrank_pi] at h
  unfold Active at h
  rw [Fintype.card_subtype_compl (· = (0 : R)),ZMod.card] at h
  simpa using h

end Quench.FK.Network.Fourier
end
