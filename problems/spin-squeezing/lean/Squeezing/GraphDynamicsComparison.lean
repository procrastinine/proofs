module

public import Squeezing.GraphDynamicsBounds
public import Squeezing.MixedNoiseFiber

@[expose] public section

/-!
# Uniform comparison of the two transverse spin actions
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}

open GraphEnergy QuarticThermal CollectiveTraces Conjecture
variable {p : Parameters} {K : Op N} {x z : Mat N}

open Mixed Velocity GraphCost Filter

theorem factor_action {A B : Op N} (hc : Commute A B) (hb : B.toLinearMap.IsSymmetric)
    (Z : Op N) (t : ℝ) (v : Space N) :
    ‖(translate (A+B) Z t - translate B Z t) v‖ =
      ‖(translate A Z t - Z) (propagator B t v)‖ := by
  conv_rhs => rw [←star_time_norm hb t]
  simp only [translate,MixedNoise.propagator_add hc,star_mul,mul_apply_eq_comp,
    sub_apply,map_sub]

theorem factor_ideal (hk : Rotational K) (J a : ℝ) (x z : Mat N) :
    Commute (generator K J x z) (ideal N a) :=
  commute_scale ((generator_charge hk J x z).pow_right 2) _

theorem initial_sector (N : ℕ) (a t : ℝ) :
    Below 0 (propagator (ideal N a) t (plusX N)) :=
  (below_zero (P_plusX N)).invariant
    (propagator_commutes (commute_scale ((spin_invariant N).2.2.pow_right 2) _).symm t).symm

structure Comparison (p : Parameters) (K : Op N) (x z : Mat N) (q : ℝ) : Prop where
  measuredX : ∀ a t, Action (model K p.J a x z) a (p.coefficient * GraphEnergy.cost x x z) t (jx N)
  measuredY : ∀ a t, Action (model K p.J a x z) a (p.coefficient * GraphEnergy.cost x x z) t (jy N)
  confinement : ∀ a t, ‖loss N (propagator (model K p.J a x z) t (plusX N))‖ ≤
    prefactor p.formScale p.slope p.slack * GraphEnergy.cost x x z + |t| * q^N

theorem Admissible.comparison (h : Admissible p K x z) {L m : ℕ} {D g r q : ℝ}
    (hw : Barrier (restrict (generator K p.J x z) L) L m D g r)
    (hL : L = ⌊p.radius*N⌋₊) (he : N * escape N m (GraphEnergy.cost x x z) p.formScale r ≤ q^N)
    (hq : q^N ≤ 1) : Comparison p K x z q := by
  subst L
  have hs (a t : ℝ) (Z : Op N)
      (hz : Controlled (torque Z (generator K p.J x z)) (GraphEnergy.cost x x z) p.torqueScale)
      (hn : ‖Z‖ ≤ (N:ℝ)/2) :
      Action (model K p.J a x z) a (p.coefficient * GraphEnergy.cost x x z) t Z := by
    rw [Action,model,factor_action (factor_ideal h.exchange.rotation _ _ _ _) (ideal_symmetric N a)]
    exact hw.measured h.controlled h.coercive p.slope_pos p.slack_pos.le (initial_sector N a t)
      (by rw [time_norm (ideal_symmetric N a),plusX_norm]) hz hn (he.trans hq) t
  refine ⟨fun a t => hs a t _ h.torque_x (jx_norm N),
    fun a t => hs a t _ h.torque_y (transverse_norm N 1 0 (by norm_num)),?_⟩
  intro a t
  rw [model,MixedNoise.propagator_add (factor_ideal h.exchange.rotation _ _ _ _),
    mul_apply_eq_comp]
  apply (hw.trapped h.controlled h.coercive p.slope_pos p.slack_pos.le
    (initial_sector N a t) t).trans
  rw [time_norm (ideal_symmetric N a),plusX_norm,mul_one,mul_assoc |t|]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (abs_nonneg _))

/-- There is a nonzero allowed cost density. Once the size is large enough,
every graph below this density satisfies the measured action estimates,
uniformly over the charge curvature and time. -/
theorem Parameters.comparison (p : Parameters) :
    ∃ ε q : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧
      ∀ᶠ N : ℕ in atTop, ∀ (K : Op N) (x z : Mat N), Admissible p K x z →
        GraphEnergy.cost x x z ≤ ε*N → Comparison p K x z q := by
  obtain ⟨σ,γ,d,r,s⟩ := scale_exists p.form_pos.le p.slope_pos p.slack_pos.le p.radius_pos
  refine ⟨σ,rate σ r,s.fraction,s.rate_range.1,s.rate_range.2,?_⟩
  filter_upwards [s.eventual] with N hn K x z h hw
  exact h.comparison (s.barrier hn.1 hw h.controlled h.coercive) rfl (hn.2 _ hw)
    (pow_le_one₀ s.rate_range.1.le s.rate_range.2.le)

end Squeezing.GraphDynamics
