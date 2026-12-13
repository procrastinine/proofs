import Gacs.PoissonTorus
import Gacs.Collective

/-!
# A majority can remain reliable through many expected flips

To change the majority, there must be many changes of individual spins.
Their rate is controlled by the number of disagreeing bonds. The argument
uses neither separation of the flips nor a limit theorem for interfaces.
-/

open Finset Filter Topology

noncomputable section

namespace Gacs.Readout

theorem mean_change {X : Type*} [Fintype X] (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (v w : Vec X) :
    mean g v ≤ mean g w + ∑ x, ‖v x - w x‖ := by
  rw [mean_eq,mean_eq,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he := mul_le_mul_of_nonneg_left (Complex.re_le_norm (v x-w x)) (hg x).1
  rw [Complex.sub_re] at he
  nlinarith [mul_le_mul_of_nonneg_right (hg x).2 (norm_nonneg (v x-w x))]

namespace Square

variable {m : ℕ} [NeZero m] {h t : ℝ}

def count (b : Bool) (a : Config (Cell m)) := dist a (ordered m b)

def fails (b : Bool) (a : Config (Cell m)) : ℝ :=
  if (m:ℝ)^2 ≤ 2 * count b a then 1 else 0

theorem count_eq (b : Bool) (a : Config (Cell m)) : count b a = (wrong b a).card := by
  simp only [count,dist,ordered,diff,wrong]
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases he : a i = b <;> simp [he]

theorem fails_iff (b : Bool) (a : Config (Cell m)) :
    fails b a = 1 ↔ majorityFailure (fun x => decide (a x = b)) := by
  have he : (univ.filter fun x => decide (a x = b) = false) = wrong b a := by
    ext; simp [wrong]
  rw [majorityFailure,he,fails,count_eq]
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not,pow_two]
  exact_mod_cast Iff.rfl

theorem fails_range (b : Bool) (a : Config (Cell m)) : 0 ≤ fails b a ∧ fails b a ≤ 1 := by
  unfold fails; split <;> norm_num

theorem count_price (b : Bool) (a : Config (Cell m)) :
    fails b a ≤ 2 / (m:ℝ)^2 * count b a := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  unfold fails
  rw [div_mul_eq_mul_div]
  split
  · rwa [le_div_iff₀ (by positivity : 0 < (m:ℝ)^2),one_mul]
  · rw [count_eq]
    positivity

theorem change_write (b : Bool) (a : Config (Cell m)) (j : Cell m) :
    count b (write j a) - count b a ≤ edges a j / 2 := by
  by_cases he : write j a = a
  · rw [he,sub_self,edges]
    exact div_nonneg (add_nonneg (diff_nn ..) (diff_nn ..)) (by norm_num)
  rw [(active_edges a j he).1]
  unfold count
  linarith [dist_write a j,dist_tri (write j a) a (ordered m b)]

theorem change_flip (b : Bool) (a : Config (Cell m)) (i : ZMod m) :
    count b ((spins m).model.flip i a) - count b a ≤ 2*(m:ℝ) := by
  unfold count
  exact sub_le_iff_le_add.mpr ((dist_tri _ a _).trans (add_le_add (dist_flip a i) le_rfl))

theorem count_drift (hm : 2 ≤ m) (h : ℝ) (b : Bool) (a : Config (Cell m)) :
    mean (count b) ((spins m).model.classical (clockRate m h) (atom a)) ≤
      2*m*switchingRate m h + (1/2) * perimeter a := by
  rw [Model.drift_eq]
  have hp := sum_le_sum (s := univ) fun j _ => change_write b a j
  have hq := sum_le_sum (s := univ) fun i _ => change_flip b a i
  apply (add_le_add hp (mul_le_mul_of_nonneg_left hq (clockRate_nn hm h))).trans_eq
  rw [← sum_div,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  unfold perimeter clockRate switchingRate
  ring

theorem mean_count (hm : 2 ≤ m) (h : ℝ) (b : Bool) (ht : 0 ≤ t) :
    mean (count b) (randomCrosses m h t b) ≤
      2*m*switchingRate m h*t + 2*m*switchingRate m h*t^2 := by
  let q := switchingRate m h
  let L := (spins m).model.classical (clockRate m h)
  have hb : ∀ u ∈ Set.Ico 0 t, mean (count b) (L (evolution L (atom (ordered m b)) u))
      ≤ 2*m*q + 4*m*q*u := by
    intro u hu
    have he := (randomCrosses_law hm h hu.1 b).average (f := perimeter)
      (b := 2*m*q) (c := 1/2) ((mean (count b)).comp (L.restrictScalars ℝ))
      (count_drift hm h b)
    have hf := (activity m).growth h (r_positive hm) (ordered m b) hu.1
    rw [ZMod.card,perimeter_ordered,zero_add] at hf
    change mean perimeter (randomCrosses m h u b) ≤ 8*m*q*u at hf
    apply he.trans
    linarith
  have he := drift_bound L (count b) (ordered m b) ht hb
  rw [show count b (ordered m b) = 0 by simp [count,dist,diff]] at he
  apply he.trans_eq
  unfold q
  ring

/-- Probability of an incorrect majority, counting ties. -/
def failure (m : ℕ) [NeZero m] (h t : ℝ) (b : Bool) :=
  mean (fails b) (readout m h t b)

theorem early (hm : 2 ≤ m) (hh : 0 < h) (hs : h ≤ 1/4) (ht : 0 ≤ t) (b : Bool) :
    failure m h t b ≤ (4*switchingRate m h*t+4*switchingRate m h*t^2)/m +
      allowance m h t := by
  have hv := randomCrosses_law hm h ht b
  have hn : 0 < (m:ℝ) := by positivity
  apply (mean_change _ (fails_range b) _ (randomCrosses m h t b)).trans
  apply add_le_add _ (poisson hm hh hs ht b)
  have he := hv.average (f := count b) (b := 0) (c := 2/(m:ℝ)^2) (mean (fails b))
    (by intro a; rw [mean_atom,zero_add]; exact count_price b a)
  rw [zero_add] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (mean_count hm h b ht) (by positivity : 0 ≤ 2/(m:ℝ)^2)).trans_eq
  field_simp
  ring

theorem early_simple (hm : 2 ≤ m) (hh : 0 < h) (hs : h ≤ 1/4) (ht : 0 ≤ t) (b : Bool) :
    failure m h t b ≤ (1 + 15*switchingRate m h*t^2)/m := by
  have hn : 0 < (m:ℝ) := by positivity
  have hq := rate_positive hm hh
  have h₁ : h^2 ≤ 1/16 := by nlinarith
  have h₂ := (rate_le hm h).trans h₁
  apply (early hm hh hs ht b).trans
  unfold allowance
  dsimp only
  rw [div_mul_eq_mul_div,← add_div,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hq.le ht)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hq.le (sq_nonneg t))
  have h₅ := mul_nonneg hq.le (sq_nonneg (1-t))
  nlinarith only [h₂,h₃,h₄,h₅,mul_nonneg hq.le (sq_nonneg t)]


theorem failure_nonneg (m : ℕ) [NeZero m] (h : ℝ) (ht : 0 ≤ t) (b : Bool) :
    0 ≤ failure m h t b := by
  rw [failure,mean_eq]
  exact sum_nonneg fun a _ =>
    mul_nonneg (fails_range b a).1 ((readout_law m h ht b).nonneg a)

/-- The measurement error tends to zero if `λ t² / m` tends to zero.
No separation condition on the classical flips is imposed. -/
theorem early_limit (M : ℕ → ℕ) [∀ n, NeZero (M n)] (H T : ℕ → ℝ)
    (hm : ∀ n, 2 ≤ M n) (hM : Tendsto M atTop atTop) (hh : ∀ n, 0 < H n)
    (hs : ∀ n, H n ≤ 1/4) (ht : ∀ n, 0 ≤ T n)
    (hu : Tendsto (fun n => switchingRate (M n) (H n) * T n ^ 2 / M n) atTop (𝓝 0))
    (b : Bool) : Tendsto (fun n => failure (M n) (H n) (T n) b) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => (M n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have he := (tendsto_const_nhds.div_atTop hc (a := 1)).add (hu.const_mul 15)
  rw [mul_zero,add_zero] at he
  apply squeeze_zero' (Eventually.of_forall fun n => failure_nonneg _ _ (ht n) b) _ he
  filter_upwards with n
  apply (early_simple (hm n) (hh n) (hs n) (ht n) b).trans_eq
  ring

end Square
end Gacs.Readout
