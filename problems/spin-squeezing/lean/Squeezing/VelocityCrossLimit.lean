module

public import Squeezing.VelocityCross

@[expose] public section

/-!
# Unequal-time commutators vanish before a macroscopic rotation

For spatial averages normalized by R² and times in the interval from 0 to t,
the crossed product estimate depends on the ratio t/R. No condition on the
growth of the support of an evolved observable is required.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum Filter
open scoped Topology

theorem crossCost_bound {k : ℕ} {K C β u t R : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (ht : 1 ≤ t) (hr : 0 < R) :
    crossCost k K C β u t R ≤
      ((3*Real.exp (β*u)+1)*u*speedCost k K (2*C) β ^ 2 + bracketRate k K C)*(t/R) +
        speedCost k K (2*C) β*(4*C+2*localRate k K C)/u := by
  have hp : 0 ≤ bracketRate k K C := by unfold bracketRate localRate; positivity
  have hb : bracketRate k K C/R ≤ bracketRate k K C*(t/R) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hp ht) hr.le
  unfold crossCost
  dsimp only
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H D B A U : ∀ i, Op (N i)} {R t x y : α → ℝ} {k : ℕ} {β K C M : ℝ}

theorem Speed.left_limit (hv : ∀ᶠ i in l, Speed (H i) (D i) β C)
    (hw : ∀ᶠ i in l, work (H i) (U i) β ≤ M)
    (hu : Tendsto (fun i => thermal (H i) (U i) β) l (𝓝 0)) :
    Tendsto (fun i => thermal (H i) (D i * U i) β) l (𝓝 0) :=
  Velocity.left_limit (hv.mono fun _ hi => hi.left) hw hu

theorem Speed.right_limit (hv : ∀ᶠ i in l, Speed (H i) (D i) β C)
    (hn : ∀ᶠ i in l, ‖U i‖ ≤ M)
    (hu : Tendsto (fun i => thermal (H i) (U i) β) l (𝓝 0)) :
    Tendsto (fun i => thermal (H i) (U i * D i) β) l (𝓝 0) := by
  refine cutoff_limit (fun u => C*(3*Real.exp (β*u)*u)) (C*M) (fun _ => thermal_nonneg) hu ?_
  intro u h
  filter_upwards [hv,hn] with i vi ni
  refine (vi.right _ h).trans ?_
  rw [mul_add,←mul_assoc,←mul_div_assoc]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ni vi.positive) h.le) _

theorem crossed_limit (h : ∀ᶠ i in l, (H i).toLinearMap.IsSymmetric)
    (e : ∀ᶠ i in l, Expansion (H i) k K (K*N i))
    (a : ∀ᶠ i in l, Average (A i) k C (R i^2))
    (a' : ∀ᶠ i in l, Average (star (A i)) k C (R i^2))
    (b : ∀ᶠ i in l, Average (B i) k C (R i^2))
    (b' : ∀ᶠ i in l, Average (star (B i)) k C (R i^2))
    (hr : ∀ᶠ i in l, 0 < R i) (hβ : 0 < β) (ht : Tendsto t l atTop)
    (hw : Tendsto (fun i => t i / R i) l (𝓝 0))
    (hx : ∀ᶠ i in l, x i ∈ Set.uIcc 0 (t i)) (hy : ∀ᶠ i in l, y i ∈ Set.uIcc 0 (t i)) :
    Tendsto (fun i => thermal (H i)
      (translate (H i) (B i) (x i) * jump (H i) (A i) (R i) (t i) -
        jump (H i) (A i) (R i) (t i) * translate (H i) (B i) (y i)) β) l (𝓝 0) := by
  refine cutoff_limit (fun u => (3*Real.exp (β*u)+1)*u*speedCost k K (2*C) β ^ 2 +
      bracketRate k K C) (speedCost k K (2*C) β*(4*C+2*localRate k K C))
      (fun _ => thermal_nonneg) hw ?_
  intro u hu
  filter_upwards [h,e,a,a',b,b',hr,ht.eventually (eventually_ge_atTop 1),hx,hy]
    with i hi ei ai ai' bi bi' ri ti xi yi
  exact (crossed hi ei ai ai' bi bi' ri hβ (zero_lt_one.trans_le ti) hu xi yi).trans
    (crossCost_bound ei.positive ai.positive ti ri)

end Squeezing.Velocity
