module

public import Squeezing.RadiusSpatial

@[expose] public section

/-!
# Uniform detector control for a periodic spin system
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


open Velocity DiffuseSpin MixedNoise Mixed

/-- A system constructed from a fixed pattern of local displacements.
R is the range in cells, and s is the number of spins per cell. -/
inductive System (D R s : ℕ) (Δ K : ℝ) : {N : ℕ} → Mat N → Prop where
  | lattice {N L : ℕ} [NeZero L] [NeZero s] [NeZero R]
      {ι κ : Type} [Fintype ι] [Fintype κ] {P : Walk D R s ι} {Q : Walk D R s κ}
      (e : Fin N ≃ Sites D L s) (hl : R ≤ L) (h : Model P Q Δ K) :
      System D R s Δ K (profile (P.kernel e) (Q.kernel e))

namespace System
variable (h : System D R s Δ K W)
include h

theorem size : slots D R s ≤ N := by
  cases h with
  | lattice e hl h =>
    rw [slots_card e,slots,slots]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)

theorem parameters : 1 ≤ K ∧ Δ < 1 := by
  cases h with
  | lattice e hl h => exact ⟨(h.mixer e hl).one,(h.mixer e hl).easy⟩

theorem observation (hn : 2 ≤ N) (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (cutoff K k)) :
    Estimate (output (H W Δ) 1 t) 1 (DiffuseSpin.shear 1 (1-Δ) t)
      (error D R s k K) := by
  let : NeZero k := ⟨hk.ne'⟩
  cases h with
  | lattice e hl h =>
    have ha := h.averages e hl
    have hb := h.mixer e hl
    have he := bound_nn D R s k hb
    apply estimate_of_slip hn
    · refine (contrast ha hb (by omega) t).trans ((contrast_bulk D R s hb hk ht.2 ht.1).trans ?_)
      refine (bulk_le D R s k hb).trans (le_mul_of_one_le_left he ?_)
      have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hp]
    rw [prepared_pure]
    have hu (x : ℝ) (hx : x ∈ Set.uIcc 0 t) :=
      h.global_bound e hl (t:=x) (k:=k)
        (((Set.uIcc_of_le ht.1 ▸ hx : x ∈ Set.Icc 0 t).2).trans ht.2)
        (Set.uIcc_of_le ht.1 ▸ hx : x ∈ Set.Icc 0 t).1
    have hm := integrate_bound hu
    have hc : |t| ≤ k := (abs_of_nonneg ht.1).le.trans (time_le hb.one ht.2)
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt (N:ℝ)),error]
    exact (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hc
      (mul_nonneg (Real.sqrt_nonneg _) he))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end System

end Cells
end Squeezing.Radius
