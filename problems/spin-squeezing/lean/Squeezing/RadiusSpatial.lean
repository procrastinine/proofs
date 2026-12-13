module

public import Squeezing.RadiusScale

@[expose] public section

/-!
# A torque estimate independent of the size of the ambient torus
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


open Transfer Velocity
variable {ι κ : Type} [Fintype ι] [Fintype κ] {P : Walk D R s ι} {Q : Walk D R s κ}
  {t : ℝ}

variable [NeZero s]

/-- The same averaging and mixing displacements are used on each
periodic box, down to side R. -/
structure Model {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Walk D R s ι) (Q : Walk D R s κ) (Δ K : ℝ) : Prop where
  averages : ∀ {N L : ℕ} [NeZero L] (e : Fin N ≃ Sites D L s), R ≤ L →
    Averages (P.kernel e) (weight D R s)
  mixer : ∀ {N L : ℕ} [NeZero L] (e : Fin N ≃ Sites D L s), R ≤ L →
    Mixer (Q.kernel e) Δ K

variable [NeZero L] [NeZero k] [NeZero R]

namespace Model
variable (h : Model P Q Δ K)
include h

theorem large_bound (e : Fin N ≃ Sites D L s)
    (hl : tileSide (k*R) ≤ L) (ht : t ≤ cutoff K k) (ht' : 0 ≤ t) :
    ‖∑ j, signal (P.kernel e) (Q.kernel e) Δ t j‖ ≤ Real.sqrt N * bound D R s k K := by
  let u := k*R
  let M := tileSide u
  let n := slots D M s
  let f := labels D M s
  have hk := NeZero.pos k
  have hr := NeZero.pos R
  have hs := NeZero.pos s
  have hm : R ≤ M := (Nat.le_mul_of_pos_left R hk).trans (tile_large _)
  have he := hm.trans hl
  have hA := h.averages e he
  have hB := h.mixer e he
  have ha := h.averages f hm
  have hb := h.mixer f hm
  have hK := hb.positive
  have hq := slots_pos D (Nat.mul_pos hk hr) hs
  have hc := boxes_cover e f hl (core f)
  rw [core_size] at hc
  have hQ := one_le_pow₀ (n:=D) (by norm_num : (1:ℝ) ≤ 48)
  have hi := bulk_nn D R s k hb
  have hu := leakage_nn D R s k hK
  have hv := cost_nn D
  rw [bound]
  refine hc.bound hq (near_boxes e u) (tail_nn e R k hK t) ?_
    (fun i => (sum_tail e i hk hr hK t).trans (tail_le D R s hK ht))
    (total_orthogonal hA hB t) ?_ (by positivity) hQ (by positivity)
  · intro i c hic j hj
    exact tail_dominates P Q e hA hB (box_far e f hl hic hj) hk hr ht'
  intro c
  refine (local_box P Q e f hl hA hB ha hb c ht').trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hx : Real.sqrt n ≤ Real.sqrt (slots D u s) * 16^D := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      have hn : n = 16^D * slots D u s := tile_slots D k R s
      rw [hn,Nat.cast_mul,Nat.cast_pow,mul_comm]
      push_cast
      exact mul_le_mul_of_nonneg_left
        (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 2 ≠ 0)) (by positivity)
    rw [←mul_assoc]
    exact (budget_bulk hb (le_refl (slots D (tileSide (k*R)) s)) hr hs hk ht ht').trans
      (mul_le_mul_of_nonneg_right hx hi)
  exact (leakage_le D R s hK ht).trans (le_mul_of_one_le_left hu
    (Real.one_le_sqrt.mpr (by exact_mod_cast hq)))

theorem global_bound (e : Fin N ≃ Sites D L s) (hl : R ≤ L)
    (ht : t ≤ cutoff K k) (ht' : 0 ≤ t) :
    ‖translate (H (profile (P.kernel e) (Q.kernel e)) Δ)
      (residual (profile (P.kernel e) (Q.kernel e)) Δ) t (plusX N)‖ ≤
        Real.sqrt N * bound D R s k K := by
  have ha := h.averages e hl
  have hb := h.mixer e hl
  rcases le_total (tileSide (k*R)) L with hu|hu
  · rw [←total_signal ha hb]
    exact h.large_bound e hu ht ht'
  have hn : N ≤ slots D (tileSide (k*R)) s := by
    rw [slots_card e,slots,slots]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)
  rw [translate,mul_apply_eq_comp,mul_apply_eq_comp,
    GraphDynamics.star_time_norm (H_symm _ _)]
  exact (torque_error ha hb t).trans ((budget_bulk hb hn (NeZero.pos R) (NeZero.pos s)
    (NeZero.pos k) ht ht').trans (mul_le_mul_of_nonneg_left (bulk_le D R s k hb)
      (Real.sqrt_nonneg _)))

end Model

end Cells
end Squeezing.Radius
