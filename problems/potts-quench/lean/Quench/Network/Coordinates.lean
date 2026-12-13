module

public import Quench.Network.Detection

/-!
# Spin matrix elements at any chosen vertex are coordinates on the first eigenspace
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

variable (L : Ω.First σ) (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ q (ZMod Q)) (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0)

abbrev space (P : Network J E) (Q : ℕ) [NeZero Q] (e : ℝ) :=
  Module.End.eigenspace ((P.H (ZMod Q)).map Complex.ofReal).toLin' (e:ℂ)

abbrev Active (Q : ℕ) [NeZero Q] := {s : ZMod Q // s ≠ 0}

theorem mem_space : v ∈ space P Q e ↔ Eigen P e v := by
  rw [Module.End.mem_eigenspace_iff,toLin'_apply]
  rfl

def readout (e : ℝ) (j : J) : space P Q e →ₗ[ℂ] (Active Q → ℂ) where
  toFun x s := form (vac Ω) x.val s.val j
  map_add' x y := by
    funext s
    simp [form,mul_add,sum_add_distrib]
  map_smul' c x := by
    funext s
    simp [form,mul_left_comm _ c,← mul_sum]

include hc hp hq

theorem readout_injective (j : J) (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0) :
    Function.Injective (readout Ω L.level j) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hz
  exact Subtype.ext (detect Ω L hc hp hq hσ hσ₀ j (mem_space.mp v.property)
    (fun s hs => congrFun hz ⟨s,hs⟩))

theorem readout_surjective (j : J) : Function.Surjective (readout Ω L.level j) := by
  let : Nonempty J := ⟨j⟩
  let U := readout Ω L.level j
  have hx (s : Active Q) (a : ℂ) : Pi.single s a ∈ LinearMap.range U := by
    obtain ⟨F⟩ := lowest_exists hc (-s.val)
    have he := F.physical_eigen
    rw [F.level Ω hc hp hq (neg_ne_zero.mpr s.property) L] at he
    let x : space P Q L.level := ⟨F.physical,mem_space.mpr he⟩
    have hn : U x s ≠ 0 := by
      have h := F.visible Ω hc hp j
      rw [neg_neg] at h
      exact h
    refine ⟨(a/U x s) • x,?_⟩
    rw [map_smul]
    funext t
    rw [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    split_ifs with h
    · subst t
      exact div_mul_cancel₀ _ hn
    have hz : U x t = 0 := off_diagonal Ω hc hp j F (fun h' => h (Subtype.ext h'))
    rw [hz,mul_zero]
  intro w
  apply LinearMap.mem_range.mp
  rw [← Finset.univ_sum_single w]
  exact Submodule.sum_mem _ (fun i _ => hx i _)

include hσ hσ₀

/-- Any site resolves every first eigenvector, with no translation
invariance of the couplings or lower bound on the size. -/
theorem readout_bijective (j : J) : Function.Bijective (readout Ω L.level j) :=
  ⟨readout_injective Ω L hc hp hq j hσ hσ₀,readout_surjective Ω L hc hp hq j⟩

theorem multiplicity [Nonempty J] : Module.finrank ℂ (space P Q L.level) = Q-1 := by
  let T := LinearEquiv.ofBijective _ (readout_bijective Ω L hc hp hq hσ hσ₀
    (Classical.arbitrary J))
  rw [T.finrank_eq,Module.finrank_pi]
  unfold Active
  rw [Fintype.card_subtype_compl (· = (0 : R)),ZMod.card]
  simp

end Quench.FK.Network.Fourier
end
