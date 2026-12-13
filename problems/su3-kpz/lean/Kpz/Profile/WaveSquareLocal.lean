module

public import Kpz.Profile.WaveSchurUnique
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local uniqueness of the operator flow from derivatives on vectors

A comparison on a small interval suffices even when the initial
condition is in the interior. The interval may meet the left
endpoint of the half-line.
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Z : Op H} {K R : ℝ → Op H} {t : ℝ}

omit [CompleteSpace H] in
private lemma local_zero {T T' : ℝ → Op H} {s : Set ℝ}
    (hs : Convex ℝ s) (ht : t ∈ s) (he : T t = 0)
    (hr : ∀ x ∈ s, ‖x-t‖ < 1/16)
    (hd : ∀ x ∈ s, ∀ v : H, HasDerivWithinAt (fun r => T r v) (T' x v) s x)
    (hb : ∀ x ∈ s, ‖T x‖ ≤ 3)
    (hl : ∀ x ∈ s, ‖T' x‖ ≤ 8 * ‖T x‖) :
    ∀ x ∈ s, T x = 0 := by
  have bound : ∀ m : ℕ, ∀ x ∈ s, ‖T x‖ ≤ (1/2:ℝ)^m*3 := by
    intro m
    induction m with
    | zero => simpa using hb
    | succ m ih =>
      intro x hx
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      have hp (r) (hy : r ∈ s) : ‖T' r v‖ ≤ 8 * ((1/2:ℝ)^m*3) * ‖v‖ :=
        ((T' r).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          ((hl r hy).trans (mul_le_mul_of_nonneg_left (ih r hy) (by norm_num))) (norm_nonneg _))
      have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => hd y hy v) hp ht hx
      rw [he,_root_.zero_apply,sub_zero] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (hr x hx).le (by positivity)).trans_eq
        (by ring))
  intro x hx
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const 3
  rw [zero_mul] at h
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds h
    (fun m => bound m x hx))

theorem local_flow_unique [Nontrivial H] (hz : Z ∈ unitary (Op H))
    (hk : ∀ x, 0 ≤ x → ‖K x‖ ≤ 1)
    (h : ∀ x, 0 ≤ x → StrongDeriv K (flow Z (K x)) x)
    (ht : 0 ≤ t) (he : R t = K t)
    (hd : ∀ᶠ x in 𝓝 t, HasDerivAt R (flow Z (R x)) x) :
    R =ᶠ[𝓝[Ici 0] t] K := by
  have hrt : ‖R t‖ < 2 := he.symm ▸ (hk t ht).trans_lt (by norm_num)
  have h₂ := ((hd.self_of_nhds).continuousAt.norm.eventually (gt_mem_nhds hrt))
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp ((hd.and h₂).and (ball_mem_nhds t
    (by norm_num : (0:ℝ) < 1/16)))
  let s := ball t ε ∩ Ici 0
  have hh (x) (hx : x ∈ s) := hs hx.1
  let T := fun x => R x - K x
  let T' := fun x => flow Z (R x) - flow Z (K x)
  have hz' := CStarRing.norm_of_mem_unitary hz
  have hu (x) (hx : x ∈ s) : ‖R x‖ ≤ 2 := (hh x hx).1.2.le
  have zero : ∀ x ∈ s, T x = 0 := by
    refine local_zero (T':=T') ((convex_ball t ε).inter (convex_Ici 0))
      ⟨mem_ball_self hε,ht⟩ (sub_eq_zero.mpr he) ?_ ?_ ?_ ?_
    · intro x hx
      rw [← dist_eq_norm]
      exact (hh x hx).2
    · intro x hx v
      let p := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ
      have h₁ := p.hasFDerivAt.comp_hasDerivAt x (hh x hx).1.1
      exact h₁.hasDerivWithinAt.sub ((h x hx.2 v).mono inter_subset_right)
    · intro x hx
      exact (norm_sub_le _ _).trans ((add_le_add (hu x hx) (hk x hx.2)).trans_eq (by norm_num))
    · intro x hx
      have hp := Schur.flow_lipschitz Z (hu x hx) ((hk x hx.2).trans (by norm_num))
      rw [norm_star,hz',show 2 * (2:ℝ) * (1^2 + 1^2) = 8 by norm_num] at hp
      exact hp
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds t hε)] with x hx
  exact sub_eq_zero.mp (zero x ⟨hx.2,hx.1⟩)

end Kpz.Profile.UniformColour.Certificate.Square
