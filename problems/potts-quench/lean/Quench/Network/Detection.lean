module

public import Quench.Network.Average

/-!
# One site detects all first eigenvectors via the spin matrix elements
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

theorem coeff_injective (h : ∀ s, coeff v s = 0) : v = 0 := by
  refine table_injective ?_
  change table J Q *ᵥ v = table J Q *ᵥ (0 : X → ℂ)
  rw [mulVec_zero]
  exact funext fun k => congrFun (h (total k)) ⟨k,rfl⟩

theorem form_zero (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (j : J) (hz : coeff v s = 0) : form (vac Ω) v s j = 0 := by
  let : Nonempty J := ⟨j⟩
  obtain ⟨O⟩ := lowest_exists hc (0:R)
  obtain ⟨c,hc,he⟩ := O.proportional Ω hp
  apply (mul_eq_zero.mp ?_).resolve_left hc
  rw [← form_smul,← he,form_eq,hz]
  simp

theorem form_zero_iff (F : Lowest P s) (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (he : Eigen P F.energy v) (j : J) : form (vac Ω) v s j = 0 ↔ coeff v s = 0 := by
  refine ⟨fun hz => ?_,form_zero Ω hc hp j⟩
  let : Nonempty J := ⟨j⟩
  let : Nonempty (Sector J (0:R)) := inhabited _
  obtain ⟨O⟩ := lowest_exists hc (0:R)
  obtain ⟨d,_,hd⟩ := O.proportional Ω hp
  obtain ⟨c,hc⟩ := F.unique (he.block_action s)
  have h : form O.physical v s j = 0 := by rw [hd,form_smul,hz,mul_zero]
  rw [form_eq,hc] at h
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← mul_sum] at h
  have hh : 0 < (∑ k, O.vec k * F.vec (insertSpin j s k)).re := by
    rw [Complex.re_sum]
    refine sum_pos (fun k _ => ?_) univ_nonempty
    simpa [Lowest.vec] using mul_pos (O.pos k) (F.pos (insertSpin j s k))
  have hc' := (mul_eq_zero.mp h).resolve_right (fun h' => hh.ne' (congrArg Complex.re h'))
  rw [hc,hc',zero_smul]

include hc hp hq hσ hσ₀ in
theorem detect (j : J) (he : Eigen P L.level v)
    (hz : ∀ r : R, r ≠ 0 → form (vac Ω) v r j = 0) : v = 0 := by
  let : Nonempty J := ⟨j⟩
  apply coeff_injective
  intro s
  by_cases hs : s = 0
  · subst s
    exact neutral_zero Ω L hc hp hq hσ hσ₀ he
  obtain ⟨F⟩ := lowest_exists hc s
  rw [← F.level Ω hc hp hq hs L] at he
  exact (form_zero_iff Ω F hc hp he j).mp (hz s hs)

include hc hp in
theorem off_diagonal (j : J) (F : Lowest P (-s)) {t : R} (ht : t ≠ s) :
    form (vac Ω) F.physical t j = 0 := by
  apply form_zero Ω hc hp j
  funext k
  exact F.physical_charge.zero (k := k.val) (by rw [k.property,← sub_eq_add_neg]; exact sub_ne_zero.mpr ht)

end Quench.FK.Network.Fourier
end
