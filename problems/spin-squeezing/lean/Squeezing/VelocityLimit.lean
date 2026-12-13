module

public import Squeezing.VelocityTransfer

@[expose] public section

/-!
# Vanishing thermal products along arbitrary families of finite systems

Both the number of spins and the number of preparation operators may vary.
No relation between the two is imposed. The quantitative inequalities
preceding these limits also apply to a single finite system.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H D Z U : ∀ x, Op (N x)} {β C L M : ℝ}

theorem cutoff_limit {z y : α → ℝ} (f : ℝ → ℝ) (C : ℝ)
    (hy : ∀ x, 0 ≤ y x) (hz : Tendsto z l (𝓝 0))
    (h : ∀ K, 0 < K → ∀ᶠ x in l, y x ≤ f K * z x + C/K) : Tendsto y l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le (hy x),
    fun u hu => ?_⟩
  let K := 1+|C|/u
  have hk : 0 < K := by unfold K; positivity
  have hc : C/K < u := by
    apply (div_lt_iff₀' hk).mpr
    unfold K
    rw [add_mul,div_mul_cancel₀ _ hu.ne']
    linarith only [le_abs_self C,hu]
  have hh := (hz.const_mul (f K)).add_const (C/K)
  rw [mul_zero,zero_add] at hh
  filter_upwards [h K hk,hh.eventually_lt_const hc] with x hx hx'
  exact hx.trans_lt hx'

theorem left_limit (hm : ∀ᶠ x in l, Multiplier (H x) (D x) β C)
    (hw : ∀ᶠ x in l, work (H x) (U x) β ≤ M)
    (hu : Tendsto (fun x => thermal (H x) (U x) β) l (𝓝 0)) :
    Tendsto (fun x => thermal (H x) (D x * U x) β) l (𝓝 0) := by
  refine cutoff_limit (fun K => C*K) (C*M) (fun _ => thermal_nonneg) hu ?_
  intro K hk
  filter_upwards [hm,hw] with x hmx hwx
  refine (hmx.bound _ hk).trans ?_
  rw [mul_add,←mul_assoc,←mul_div_assoc]
  exact add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwx hmx.positive) hk.le) _

theorem right_limit (h : ∀ᶠ x in l, (H x).toLinearMap.IsSymmetric)
    (s : ∀ᶠ x in l, (D x).toLinearMap.IsSymmetric)
    (hg : ∀ᶠ x in l, ∀ t, mgf (H x) (D x) β t ≤ Real.exp (L*t^2))
    (hβ : 0 < β) (hl : 0 < L) (hw : ∀ᶠ x in l, thermal (H x) (comm (H x) (D x)) β ≤ C)
    (hn : ∀ᶠ x in l, ‖U x‖ ≤ M)
    (hu : Tendsto (fun x => thermal (H x) (U x) β) l (𝓝 0)) :
    Tendsto (fun x => thermal (H x) (U x * D x) β) l (𝓝 0) := by
  refine cutoff_limit (fun K => 3*Real.exp (β*K)*K) (M*(4*projectionCost β L+C))
    (fun _ => thermal_nonneg) hu ?_
  intro K hk
  filter_upwards [h,s,hg,hw,hn] with x hx sx hgx hwx hnx
  refine (right_product hx sx hgx hβ hl hk hk).trans ?_
  rw [mul_div_assoc M,add_div]
  have hc := projectionCost_nonneg hβ hl
  exact add_le_add_right (mul_le_mul hnx (add_le_add_right (div_le_div_of_nonneg_right hwx hk.le) _)
    (add_nonneg (by positivity) (div_nonneg thermal_nonneg hk.le))
    ((norm_nonneg _).trans hnx)) _

theorem prepared_limit {ι : α → Type*} [∀ x, Fintype (ι x)]
    {T : ∀ x, ι x → Op (N x)}
    (h : ∀ᶠ x in l, (H x).toLinearMap.IsSymmetric) (hβ : 0 ≤ β)
    (hm : ∀ᶠ x in l, Multiplier (H x) (Z x) β C)
    (hw : ∀ᶠ x in l, workload (H x) (T x) β ≤ M)
    (hz : Tendsto (fun x => thermal (H x) (Z x) β) l (𝓝 0)) :
    Tendsto (fun x => prepared (H x) (Z x) (T x) β) l (𝓝 0) := by
  refine cutoff_limit (fun K => 3*Real.exp (β*K^2)*M) (5*C*M)
    (fun _ => prepared_nonneg) hz ?_
  intro K hk
  filter_upwards [h,hm,hw] with x hx hmx hwx
  refine (hmx.prepared hx hβ hk _).trans ((mul_le_mul_of_nonneg_left hwx
    (transferCost_nonneg hmx.positive hk)).trans_eq ?_)
  unfold transferCost
  ring

end Squeezing.Velocity
