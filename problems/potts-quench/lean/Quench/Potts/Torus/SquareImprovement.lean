module

public import Quench.Potts.Torus.SquareTail

/-!
# Short-distance control with arbitrarily small additional power

The vacuum correction need only have a finite limit. Its size
affects the order of the moment used in the proof, while the
final exponent is set by the growth of the square averages.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.SpinTorus

open Heat Real
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {l : ℝ} {P : Bulk l}
    {n j : ℕ} {A : ℕ → ℝ} {B γ : ℝ} {f : C → ℝ}

variable [Nonempty C] (D : Calibrated C P)
    {ε d : ℝ}

include D

theorem moment_improve (H : TorusBound C P) (hA : ∀ n, 0 < n → 0 < A n)
    (hf : ∀ n, 0 < n → meanSpin P f n ≤ A n)
    (hB : ∀ j n : ℕ, 0 < j → j ≤ n → A j ≤ B * ((n:ℝ)/j)^γ * A n)
    (hg : γ < 4)
    (h : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 d))
    (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n j : ℕ), 0 < j → j ≤ n →
      moment P f n n j ≤ M * ((n:ℝ)/j)^ε * A j := by
  obtain ⟨s,T,hs,hT,ht⟩ := exponential D H hA hf hB hg
  obtain ⟨U,hu,hU⟩ := square_bounded D H
  let ζ := 1+|2*d|
  obtain ⟨W,hw,hW⟩ := marked_power D (by unfold ζ; positivity : 0 ≤ ζ)
    (by unfold ζ; linarith [le_abs_self (2*d)]) h
  obtain ⟨M,hm,hM⟩ := Laplace.mean_power hs hu (mul_pos hw hT) hε ζ
  refine ⟨M,hm,fun n j hj hn => ?_⟩
  let : NeZero n := ⟨(hj.trans_le hn).ne'⟩
  let : NeZero j := ⟨hj.ne'⟩
  let w := fun x : Fin n → Fin n → C => weight (scale P) (bond l) x
  have he (t : ℝ) (h₀ : fieldSum P f A j t ≤ T) :
      Laplace.value w (fluctuation f A j) t ≤ W*T*((n:ℝ)/j)^ζ := by
    rw [fieldSum_marked] at h₀
    unfold w
    rw [← marked_value, mul_right_comm W]
    exact (hW f j n _ hj hn).trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have h₀ := hU n (hj.trans_le hn)
  rw [unmarked_eq] at h₀
  have hr : 1 ≤ (n:ℝ)/j := (one_le_div (by positivity)).2 (by exact_mod_cast hn)
  have he' := hM w (fluctuation f A j) _ hr
    (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute))
    h₀ (he _ (ht j hj).1) (he _ (ht j hj).2)
  unfold w at he'
  rw [fluctuation_second _ _ _ hn (hA j hj),div_le_iff₀ (hA j hj)] at he'
  exact he'

theorem moment_scale (H : TorusBound C P) (hA : ∀ n, 0 < n → 0 < A n)
    (hf : ∀ n, 0 < n → meanSpin P f n ≤ A n)
    (hb : 0 < B) (hB : ∀ j n : ℕ, 0 < j → j ≤ n → A j ≤ B * ((n:ℝ)/j)^γ * A n)
    (hg : γ < 4)
    (h : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 d))
    {u : ℝ} (hu : γ < u) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n j : ℕ), 0 < j → j ≤ n →
      moment P f n n j ≤ M * ((n:ℝ)/j)^u * A n := by
  obtain ⟨M,hm,hM⟩ := moment_improve D H hA hf hB hg h (sub_pos.mpr hu)
  refine ⟨M*B,by positivity,fun n j hj hn => ?_⟩
  have hn' := hj.trans_le hn
  have hr : 0 < (n:ℝ)/j := by positivity
  refine (hM n j hj hn).trans ((mul_le_mul_of_nonneg_left
    (hB j n hj hn) (by positivity : 0 ≤ M*((n:ℝ)/j)^(u-γ))).trans_eq ?_)
  rw [show ((n:ℝ)/j)^u = ((n:ℝ)/j)^(u-γ) * ((n:ℝ)/j)^γ by
    rw [← Real.rpow_add hr,sub_add_cancel]]
  ring

end Quench.Potts.SpinTorus
end
