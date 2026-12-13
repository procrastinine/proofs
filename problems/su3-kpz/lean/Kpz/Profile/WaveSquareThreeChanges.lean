module

public import Kpz.Profile.WaveSquareStepSize
public import Kpz.Profile.WaveSquareImpulseMoments

/-!
# Three controls for a single extension

Along with the order-three approximation, the first-order bounds on
the projection and the drift make it possible to move both sides by
the same time increment.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Disk Schur Square.Cauchy

variable {n : ℕ} {A : Table n} {e : Bool} {X : Table.Edge n} {r : ℝ}

def cost (F G H : Colours n (Op Space)) (X : Table.Edge n) :=
  1+‖F‖+‖G‖+3*edgeCost X + ‖H‖

theorem Scaled.changes [NeZero n] (hA : Scaled A e X r) (ha : A.Factorization)
    (hX : Table.Ready X) (hr : 0 ≤ r) (hr' : r ≤ 1) {F G H : Colours n (Op Space)}
    (hp : H = ↑(directed A e false) * F * ↑(directed A e false)⁻¹)
    (hd : F-G = if e then -((1-F)*(1-↑(directed A e false)⁻¹)*G)
      else F*(1-↑(directed A e false)⁻¹)*(1-G)) :
    let M := cost F G H X
    ‖av F-av H-av (localChange e r (multiplierAt e) G X)‖ ≤ (40*r^3) * ‖M‖^6 ∧
    ‖av F-av H‖ ≤ (3*r)*‖M‖^6 ∧
    ∀ b : Bool, ‖source n b (multiplierAt b) (av F)-source n b (multiplierAt b) (av H)‖ ≤
      (120*r)*‖M‖^6 := by
  let M := cost F G H X
  have hX₀ := edgeCost_pos X
  have hF₀ := norm_nonneg F
  have hG₀ := norm_nonneg G
  have hH₀ := norm_nonneg H
  have hm : 1 ≤ M := by unfold M cost; linarith
  have hf : ‖F‖ ≤ M := by unfold M cost; linarith
  have hh : ‖H‖ ≤ M := by unfold M cost; linarith
  have hu : 3*edgeCost X ≤ M := by unfold M cost; linarith
  have hv := mul_le_mul_of_nonneg_left hu hr
  have he : ‖M‖ = M := Real.norm_of_nonneg (zero_le_one.trans hm)
  dsimp only
  rw [he]
  obtain ⟨u,v⟩ := hA.expansions ha hX hr hr'
  have hi : ‖av F - av H‖ ≤ 3*r*M^3 := by
    rw [← map_sub,hp]
    exact (av_bound _).trans (increment_bound _ hf hm hr hr'
      ((u.bound hr hr').trans hv) ((v.bound hr hr').trans hv))
  refine ⟨?_,hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide)) (by positivity)),?_⟩
  · rw [← map_sub,← map_sub]
    refine ((av_bound _).trans (hA.change ha hX hr hr' hp hd)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (norm_nonneg H)) 6) (by positivity)
  intro b
  have hm₀ := zero_le_one.trans hm
  refine (source_diff n b (multiplierAt_norm b) ((av_bound _).trans hf)
    ((av_bound _).trans hh) hm).trans ?_
  calc
    _ ≤ 40*M*(3*r*M^3) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 120*r*M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide)) (by positivity)

end Kpz.Profile.UniformColour.Certificate.Square.Circle
