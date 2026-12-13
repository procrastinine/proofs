module

public import Squeezing.GraphDynamicsBarrier
public import Squeezing.MixedStationary

@[expose] public section

/-!
# Leakage of the compressed propagator
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open Mixed

variable {R C D g r : ℝ} {L m : ℕ} {A : Op N} {x y : Space N}

theorem Below.global (x : Space N) : Below N x := fun l hl => by
  rw [P_zero (show N < 2*l by omega)]
  rfl

theorem Controlled.global (h : Controlled A R C) (x : Space N) :
    ‖A x‖ ≤ 10*C*(N+R) * ‖x‖ := by
  rw [mul_assoc (10*C)]
  exact (h.action x).trans (mul_le_mul_of_nonneg_left
    ((Below.global x).shifted_norm (zero_le_one.trans h.radius))
    (mul_nonneg (by norm_num) h.scale))

theorem cut_restrict (A : Op N) (L : ℕ) : Commute (cut N L) (restrict A L) := by
  unfold Commute SemiconjBy
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp,restrict_apply,cut_id]

theorem Below.propagate (h : Below L x) (A : Op N) (t : ℝ) :
    Below L (propagator (restrict A L) t x) := by
  have he : cut N L (propagator (restrict A L) t x) =
      propagator (restrict A L) t (cut N L x) :=
    DFunLike.congr_fun (propagator_commutes (cut_restrict A L).symm t).symm.eq x
  rw [h.fixed] at he
  exact he ▸ below_cut L (propagator (restrict A L) t x)

theorem time_norm (ha : A.toLinearMap.IsSymmetric) (t : ℝ) (v : Space N) :
    ‖propagator A t v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (propagator_unitary ha t) v

theorem cut_off (L : ℕ) (v : Space N) :
    cut N L (v-cut N L v) = 0 := by rw [map_sub,cut_id,sub_self]

theorem Below.off (h : Below L y) (A : Op N) :
    cut N L ((A-restrict A L) y) = 0 := by
  rw [sub_apply,restrict_apply,h.fixed,cut_off]

theorem Below.leak_identity (h : Below L y) (ha : A.toLinearMap.IsSymmetric)
    {z : Space N} (hz : z = (A-restrict A L) y) :
    ⟪cut N L (A z),y⟫_ℂ = ⟪z,z⟫_ℂ := by
  have he : cut N L z = 0 := hz.symm ▸ h.off A
  have hzero : ⟪z,restrict A L y⟫_ℂ = 0 := by
    rw [restrict_apply,←(cut_symm N L).apply_clm,he,inner_zero_left]
  rw [(cut_symm N L).apply_clm,h.fixed,ha.apply_clm]
  conv_rhs => rhs; rw [hz]
  rw [sub_apply,inner_sub_right,hzero,sub_zero]

theorem edge_source (hb : Band 2 A) {z : Space N} (hz : cut N L z = 0) :
    Above (L-1) (cut N L (A z)) := by
  have ha := off_above L z
  rw [hz,sub_zero] at ha
  exact ((ha.band hb).band (cut_band N L)).mono (by omega)

theorem Barrier.leak (h : Barrier (restrict A L) L m D g r) (ha : Controlled A R C)
    (hx : Below 0 x) (t : ℝ) :
    ‖(A-restrict A L) (propagator (restrict A L) t x)‖ ≤
      r^m * (10*C*(N+R)) * ‖x‖ := by
  let y := propagator (restrict A L) t x
  let z := (A-restrict A L) y
  have hy : Below L y := (hx.mono (Nat.zero_le L)).propagate A t
  have hh := h.decay (propagator_commutes (Commute.refl (restrict A L)) t)
    (fun v => (time_norm h.symm t v).le) hx (below_cut L (A z)) (edge_source ha.band (hy.off A))
  change ‖⟪cut N L (A z),y⟫_ℂ‖ ≤ _ at hh
  rw [hy.leak_identity ha.symm (z:=z) rfl] at hh
  have hr := h.ratio
  have hc := ha.scale
  have hR := zero_le_one.trans ha.radius
  have hn := (cut_norm L (A z)).trans (ha.global z)
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = (⟪z,z⟫_ℂ).re := by rw [Ward.norm_square,sq]
    _ ≤ _ := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hh
    _ ≤ r^m * (10*C*(N+R) * ‖z‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (by positivity)
    _ = _ := by ring

end Squeezing.GraphDynamics
