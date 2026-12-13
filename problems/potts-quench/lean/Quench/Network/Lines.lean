module

public import Quench.Network.Coordinates

/-!
# One line of each nonzero charge at the first energy and its spatial symmetry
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

theorem charge_support (hp : ∀ j, 0 < P.field j) (hc : P.Connected) (j : J)
    (hv : Charge s v) {t : R} (ht : t ≠ -s) : form (vac Ω) v t j = 0 := by
  apply form_zero Ω hc hp j
  funext k
  exact hv.zero (k := k.val) (by rw [k.property];exact mt add_eq_zero_iff_eq_neg.mp ht)

include hc hp hq hσ hσ₀

/-- A first eigenvector transforming by the character s is determined
by one complex number. -/
theorem charge_line [Nonempty J] (F : Lowest P s) (hs : s ≠ 0)
    (he : Eigen P L.level v) (hv : Charge s v) : ∃ c : ℂ, v = c • F.physical := by
  let j := Classical.arbitrary J
  let x : space P Q L.level := ⟨v,mem_space.mpr he⟩
  have he' := F.physical_eigen
  rw [F.level Ω hc hp hq hs L] at he'
  let y : space P Q L.level := ⟨F.physical,mem_space.mpr he'⟩
  let U := readout Ω L.level j
  let r : Active Q := ⟨-s,neg_ne_zero.mpr hs⟩
  let c := U x r / U y r
  have hn : U y r ≠ 0 := F.visible Ω hc hp j
  suffices x = c • y from ⟨c,congrArg Subtype.val this⟩
  apply readout_injective Ω L hc hp hq j hσ hσ₀
  rw [map_smul]
  funext t
  change U x t = c * U y t
  by_cases ht : t = r
  · subst t
    exact (div_mul_cancel₀ _ hn).symm
  have ht' : t.val ≠ -s := fun h => ht (Subtype.ext h)
  have hx : U x t = 0 := charge_support Ω hp hc j hv ht'
  have hy : U y t = 0 := charge_support Ω hp hc j F.physical_charge ht'
  rw [hx,hy,mul_zero]

include L in
theorem charged_symmetry [Nonempty J] (F : Lowest P s) (hs : s ≠ 0)
    (τ : Equiv.Perm (X)) (hi : ∀ a b, P.H R (τ a) (τ b) = P.H R a b)
    (hr : ∀ a b, τ (fun i => a i+b) = fun i => τ a i+b) (h0 : τ 0 = 0) :
    F.physical ∘ τ = F.physical := by
  have hh : Charge s (F.physical ∘ τ) := by
    intro a b
    rw [Function.comp_apply,hr,F.physical_charge]
    rfl
  have he := F.physical_eigen.pull τ hi
  rw [F.level Ω hc hp hq hs L] at he
  obtain ⟨c,hc⟩ := charge_line Ω L hc hp hq hσ hσ₀ F hs he hh
  have hz := congrFun hc 0
  rw [Function.comp_apply,h0,Pi.smul_apply,smul_eq_mul] at hz
  have hn : F.physical 0 ≠ 0 := fun h => F.physical_zero.ne' (congrArg Complex.re h)
  have he : c = 1 := mul_right_cancel₀ hn (hz.symm.trans (one_mul _).symm)
  rw [hc,he,one_smul]

end Quench.FK.Network.Fourier
end
