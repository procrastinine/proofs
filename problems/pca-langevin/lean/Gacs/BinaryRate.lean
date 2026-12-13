import Gacs.Information
import Gacs.ProductEntropy

/-!
# Information from imperfect letter measurements

For independent fair input bits, use a fictitious posterior distribution
centered on a decoder, with independent error probability `a`. The log
score gives a lower bound on the information even when the actual errors
are correlated.
-/

noncomputable section
namespace Gacs.Erasure
open Finset Real

variable {H X I : Type*} [Fintype H] [Fintype X] [Fintype I] [DecidableEq I]

theorem posterior {w : H → ℝ} {p : H → X → ℝ} (h : Ensemble w p)
    (g : X → H → ℝ) (hg : ∀ x i, 0 < g x i) (hm : ∀ x, ∑ i, g x i = 1) :
    ∑ i, w i * ∑ x, p i x * log (g x i / w i) ≤ information w p := by
  have he (i : H) :
      w i * (∑ x, p i x * log (g x i / w i)) + (w i - ∑ x, mix w p x * g x i)
      ≤ w i * kl (p i) (mix w p) := by
    have hh (x : X) : w i * (p i x * log (g x i / w i)) +
        (w i * p i x - mix w p x * g x i) ≤ w i * entry (p i x) (mix w p x) := by
      have v := h.row i
      have hb := mul_le_mul_of_nonneg_left
        (tangent (v.left x) (v.right x) (v.ac x)
          (div_pos (hg x i) (h.positive i))) (h.positive i).le
      rw [mul_add,mul_sub,mul_left_comm (w i) (mix w p x),
        mul_div_cancel₀ _ (h.positive i).ne'] at hb
      exact hb
    have ht := sum_le_sum (s := univ) fun x _ => hh x
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
      h.prob.total,mul_one] at ht
    exact ht
  have ht := sum_le_sum (s := univ) fun i _ => he i
  have hc : ∑ i, ∑ x, mix w p x * g x i = 1 := by
    rw [sum_comm]
    simp [← mul_sum,hm,mix_mass h]
  rw [sum_add_distrib,sum_sub_distrib,h.mass,hc,sub_self,add_zero] at ht
  exact ht

namespace Bits

def fair (_s : I → Bool) := (1/2 : ℝ)^Fintype.card I

def rate (a : ℝ) := log 2 + (1-a)*log (1-a) + a*log a

/-- Use the decoder only on the chosen letters. Guess all others fairly. -/
def guess (B : Finset I) (a : ℝ) (d s : I → Bool) :=
  ∏ j, if j ∈ B then (if s j = d j then 1-a else a) else 1/2

def error (p : (I → Bool) → X → ℝ) (d : X → I → Bool) (j : I) :=
  ∑ s, fair s * ∑ x, p s x * (if s j = d x j then 0 else 1)

theorem fair_mass : ∑ s : I → Bool, fair s = 1 := by
  simp [fair]

theorem fair_entropy : entropy (fair (I := I)) = (Fintype.card I : ℝ)*log 2 := by
  have h (s : I → Bool) : -log (fair s) = (Fintype.card I : ℝ)*log 2 := by
    rw [fair,log_pow,log_div one_ne_zero (by norm_num),log_one]
    ring
  unfold entropy
  simp_rw [h]
  rw [← sum_mul,fair_mass,one_mul]

theorem fair_ensemble {p : (I → Bool) → X → ℝ} (hp : Stochastic p) : Ensemble fair p :=
  ⟨fun _ => by unfold fair; positivity,fair_mass,hp⟩

theorem guess_mass (B : Finset I) (a : ℝ) (d : I → Bool) : ∑ s, guess B a d s = 1 := by
  apply product_mass (r := fun j b => if j ∈ B then (if b = d j then 1-a else a) else 1/2)
  intro j
  by_cases h : j ∈ B <;> cases e : d j <;> simp [h]

theorem guess_pos (B : Finset I) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (d s : I → Bool) :
    0 < guess B a d s := by
  refine prod_pos fun i _ => ?_
  split
  · split
    · exact sub_pos.mpr ha'
    · exact ha
  · norm_num

theorem score (B : Finset I) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (d s : I → Bool) :
    log (guess B a d s / fair s) =
      ∑ j ∈ B, (log 2 + log (1-a) + (if s j = d j then 0 else 1)*(log a - log (1-a))) := by
  let v (j : I) := if j ∈ B then (if s j = d j then 1-a else a) else 1/2
  rw [log_div (guess_pos B ha ha' d s).ne' (show fair s ≠ 0 by unfold fair; positivity),
    fair,log_pow,log_div one_ne_zero (by norm_num),log_one,guess,log_prod]
  · calc
      _ = ∑ j, (log 2 + log (v j)) := by
        rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
        dsimp [v]
        ring
      _ = ∑ j ∈ B, (log 2 + log (v j)) := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ h
        simp [v,h]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        by_cases e : s j = d j <;> simp [e,v,hj]
  · intro j _
    split
    · split
      · exact (sub_pos.mpr ha').ne'
      · exact ha.ne'
    · norm_num

theorem one_score {p : (I → Bool) → X → ℝ} (hp : Stochastic p)
    (d : X → I → Bool) (j : I) (x y : ℝ) :
    ∑ s, fair s * ∑ z, p s z * (x + (if s j = d z j then 0 else 1)*y) =
      x + error p d j * y := by
  simp only [mul_add,← mul_assoc (p _ _) _ y,sum_add_distrib,← sum_mul,hp.total,one_mul]
  unfold error
  simp only [← mul_assoc (fair _) _ y,← sum_mul,fair_mass,one_mul]

theorem readable_on (B : Finset I) {p : (I → Bool) → X → ℝ} (hp : Stochastic p)
    (d : X → I → Bool) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (herr : ∀ j ∈ B, error p d j ≤ a) :
    (B.card : ℝ)*rate a ≤ information fair p := by
  have hb : a < 1 := by linarith
  refine le_trans ?_ (posterior (fair_ensemble hp) (fun x => guess B a (d x))
    (fun x => guess_pos B ha hb (d x)) (fun x => guess_mass B a (d x)))
  let f := fun (s : I → Bool) (x : X) (j : I) =>
    p s x * (log 2 + log (1-a) + (if s j = d x j then 0 else 1)*(log a - log (1-a)))
  have he (s : I → Bool) :
      fair s * (∑ x, p s x * log (guess B a (d x) s / fair s)) =
      ∑ j ∈ B, fair s * ∑ x, f s x j := by
    simp_rw [score B ha hb,mul_sum]
    rw [sum_comm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ B, rate a := by simp
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      unfold f
      rw [one_score hp d j]
      have hneg := sub_nonpos.mpr (log_le_log ha (show a ≤ 1-a by linarith))
      unfold rate
      linarith [mul_le_mul_of_nonpos_right (herr j hj) hneg]

theorem readable {p : (I → Bool) → X → ℝ} (hp : Stochastic p)
    (d : X → I → Bool) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (herr : ∀ j, error p d j ≤ a) :
    (Fintype.card I : ℝ)*rate a ≤ information fair p := by
  simpa using readable_on univ hp d ha ha' (fun j _ => herr j)

end Bits
end Gacs.Erasure
