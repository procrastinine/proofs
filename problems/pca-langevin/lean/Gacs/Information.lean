import Gacs.ErasedKernel
import Gacs.EntropyChain

/-!
# Mutual information between a stored message and a finite system

The input label is drawn with positive weights. Each conditional row of
the ensemble can have arbitrary zero entries. Entropy and information
are in nats. All operations after the initial encoding use the same
channel for every label.
-/

noncomputable section
namespace Gacs.Erasure

open Finset Real

variable {H X Y Z : Type*} [Fintype H] [Fintype X] [Fintype Y] [Fintype Z]

structure Ensemble (w : H → ℝ) (p : H → X → ℝ) : Prop where
  positive : ∀ i, 0 < w i
  mass : ∑ i, w i = 1
  prob : Stochastic p

def information (w : H → ℝ) (p : H → X → ℝ) :=
  ∑ i, w i * kl (p i) (mix w p)

def entropy (w : H → ℝ) := ∑ i, w i * (-log (w i))

def after (p : H → X → ℝ) (K : X → Y → ℝ) (i : H) := mix (p i) K

def observe [DecidableEq Y] (p : H → X → ℝ) (f : X → Y) (i : H) := push f (p i)

variable {w : H → ℝ} {p : H → X → ℝ}

theorem mix_mass (h : Ensemble w p) : ∑ x, mix w p x = 1 := by
  unfold mix
  rw [sum_comm]
  simp [← mul_sum,h.prob.total,h.mass]

theorem mix_left (h : Ensemble w p) (x : X) : 0 ≤ mix w p x :=
  sum_nonneg fun i _ => mul_nonneg (h.positive i).le (h.prob.nonneg i x)

theorem mix_lower (h : Ensemble w p) (i : H) (x : X) : w i * p i x ≤ mix w p x :=
  single_le_sum (f := fun j => w j * p j x)
    (fun j _ => mul_nonneg (h.positive j).le (h.prob.nonneg j x)) (mem_univ i)

theorem Ensemble.row (h : Ensemble w p) (i : H) : Valid (p i) (mix w p) := by
  refine ⟨h.prob.nonneg i,mix_left h,?_⟩
  intro x e
  have hl := (mix_lower h i x).trans_eq e
  exact le_antisymm (nonpos_of_mul_nonpos_right hl (h.positive i)) (h.prob.nonneg i x)

theorem information_nonneg (h : Ensemble w p) : 0 ≤ information w p :=
  sum_nonneg fun i _ => mul_nonneg (h.positive i).le
    (nonneg (h.row i) (h.prob.total i) (mix_mass h))

theorem information_le (h : Ensemble w p) : information w p ≤ entropy w := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.positive i).le
  have he (x : X) : entry (p i x) (mix w p x) ≤ p i x * (-log (w i)) := by
    rcases (h.prob.nonneg i x).eq_or_lt with hz|hp
    · simp [entry,← hz]
    have ht := mul_pos (h.positive i) hp
    have hq := ht.trans_le (mix_lower h i x)
    have hl := log_le_log ht (mix_lower h i x)
    rw [log_mul (h.positive i).ne' hp.ne'] at hl
    rw [entry,log_div hp.ne' hq.ne']
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  refine (sum_le_sum (s := univ) fun x _ => he x).trans_eq ?_
  rw [← sum_mul,h.prob.total,one_mul]

omit [Fintype H] in
theorem Stochastic.after {K : X → Y → ℝ} (hp : Stochastic p) (hK : Stochastic K) :
    Stochastic (Erasure.after p K) := by
  constructor
  · exact fun i y => sum_nonneg fun x _ => mul_nonneg (hp.nonneg i x) (hK.nonneg x y)
  · intro i
    unfold Erasure.after mix
    rw [sum_comm]
    simp [← mul_sum,hK.total,hp.total]

omit [Fintype Y] in
theorem mix_after (w : H → ℝ) (p : H → X → ℝ) (K : X → Y → ℝ) :
    mix w (after p K) = mix (mix w p) K := by
  funext y
  simp only [after,mix,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem information_after (h : Ensemble w p) {K : X → Y → ℝ} (hK : Stochastic K) :
    information w (after p K) ≤ information w p := by
  rw [information,mix_after]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hK.bound (h.row i)) (h.positive i).le

theorem Ensemble.observe [DecidableEq Y] (h : Ensemble w p) (f : X → Y) :
    Ensemble w (Erasure.observe p f) :=
  ⟨h.positive,h.mass,fun i _ => sum_nonneg fun x _ => h.prob.nonneg i x,
    fun i => (push_sum _ _).trans (h.prob.total i)⟩

omit [Fintype Y] in
theorem mix_observe [DecidableEq Y] (w : H → ℝ) (p : H → X → ℝ) (f : X → Y) :
    mix w (observe p f) = push f (mix w p) := by
  funext y
  simp only [observe,mix,push,mul_sum]
  rw [sum_comm]

theorem information_observe [DecidableEq Y] (h : Ensemble w p) (f : X → Y) :
    information w (observe p f) ≤ information w p := by
  rw [information,mix_observe]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (process (h.row i) f) (h.positive i).le

end Gacs.Erasure
