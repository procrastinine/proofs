module

public import Squeezing.VelocityPointerResidual

@[expose] public section

/-!
# Joint control of the clipped residual and the charge tails

The order of limits is first the volume and then the clipping radius.
A comparison independent of the clipping radius passes back to the
original volume limit.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

def successive : Filter (ℝ × ℕ) := atTop.curry atTop

theorem cut : Tendsto Prod.fst successive atTop := by
  rw [tendsto_def]
  intro s h
  apply eventually_curry_iff.mpr
  exact Filter.eventually_of_mem h fun k hk => Eventually.of_forall (fun _ => hk)

theorem size : Tendsto Prod.snd successive atTop := by
  rw [tendsto_def]
  intro s h
  exact eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

theorem fixed {F : ℝ → ℕ → ℝ} {x : ℝ}
    (h : ∀ᶠ k in atTop, Tendsto (F k) atTop (𝓝 x)) :
    Tendsto (fun z => F z.1 z.2) successive (𝓝 x) :=
  Tendsto.curry (f:=F) h

theorem project {f : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun z => f z.2) successive (𝓝 x)) : Tendsto f atTop (𝓝 x) := by
  intro s hs
  exact (eventually_curry_iff.mp (h hs)).exists.choose_spec

theorem vanish_sq {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∀ᶠ z in l, 0 ≤ f z)
    (h : Tendsto (fun z => f z ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have hh := h.sqrt
  rw [Real.sqrt_zero] at hh
  exact hh.congr' (hf.mono fun z hz => Real.sqrt_sq hz)

variable {d : Scale} {r : ℝ} {g : ∀ n, Gibbs r (d.step n)} {u : ℕ → ℝ}

theorem residual_limit (h : Ordered d g) (hu : Window d u)
    (hp : Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1)) :
    Tendsto (fun z => regression (g z.2).law z.1 (u z.2) + r*tailMoment (g z.2) z.1)
      successive (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h.control.response
  obtain ⟨B,_,hb⟩ := h.control.total
  have h₁ := hp.comp size
  have h₂ := h.variance.comp size
  have h₃ : Tendsto (fun z => r*z.1^2*(g z.2).defect) successive (𝓝 0) := by
    apply fixed (F:=fun k n => r*k^2*(g n).defect)
    exact Eventually.of_forall fun k => by simpa using h.radius.const_mul (r*k^2)
  have h₄ : Tendsto (fun z => 4*z.1*u z.2*B) successive (𝓝 0) := by
    apply fixed (F:=fun k n => 4*k*u n*B)
    exact Eventually.of_forall fun k => by simpa using (hu.small.const_mul (4*k)).mul_const B
  have h₅ : Tendsto (fun z => 2*(1-C/z.1)) successive (𝓝 2) := by
    have hh := ((tendsto_inv_atTop_zero.comp cut).const_mul C).const_sub 1
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero,sub_zero,mul_one] using hh.const_mul 2
  have he := ((h₁.add (h₂.add h₃)).add h₄).sub h₅
  norm_num at he
  have hw : ∀ᶠ z in successive, 1-C/z.1 ≤ (g z.2).law.cross z.1 :=
    eventually_curry_iff.mpr ((eventually_ge_atTop (1:ℝ)).mono hc)
  refine squeeze_zero' ?_ ?_ he
  · refine Eventually.of_forall fun z => add_nonneg ((g z.2).law.avg_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (g z.2).scale.le ?_)
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((g z.2).prob i) (sq_nonneg _)
  filter_upwards [cut.eventually (eventually_ge_atTop (0:ℝ)),size.eventually hb,hw]
    with z hk hb' hc'
  have ha := regression_bound (g z.2) (hu.pos z.2) hk
  have ht := mul_le_mul_of_nonneg_left hb' (by have := hu.pos z.2; positivity :
    0 ≤ 4*z.1*u z.2)
  linarith only [ha,ht,hc']

theorem regression_limit (h : Ordered d g) (hu : Window d u)
    (hp : Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1)) :
    Tendsto (fun z => regression (g z.2).law z.1 (u z.2)) successive (𝓝 0) := by
  refine squeeze_zero (fun z => (g z.2).law.avg_nonneg fun _ => sq_nonneg _) ?_
    (residual_limit h hu hp)
  exact fun z => le_add_of_nonneg_right (mul_nonneg (g z.2).scale.le
    (Finset.sum_nonneg fun i _ => mul_nonneg ((g z.2).prob i) (sq_nonneg _)))

theorem tail_limit (h : Ordered d g) (hu : Window d u)
    (hp : Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1)) :
    Tendsto (fun z => tailMoment (g z.2) z.1) successive (𝓝 0) := by
  have hh := ((residual_limit h hu hp).sub (regression_limit h hu hp)).div_const r
  simpa only [zero_sub,zero_div,sub_self,add_sub_cancel_left,mul_div_cancel_left₀ _
    (g 0).scale.ne'] using hh

end Squeezing.Velocity.Pointer
