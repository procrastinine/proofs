import Gacs.QubitCost
import Gacs.QubitReconstruction

/-!
# Separability of the full table

From the individual transitions of the array construct a probability
law on products of physical Bloch vectors that reproduces the whole
table. No assumption on the number or positions of the affected
qubits is needed other than the cost through each qubit.
-/

open Finset
noncomputable section
namespace Gacs.Critical
open LocalWeights

variable {X : Type*} [Fintype X] [DecidableEq X]

def product (h : ℝ) (l : X → Label) (b : X → Pair) := ∏ x, atom h (l x) (b x)

def mixture (w : ArrayTable X) : Prop :=
  ∃ (p : (X → Label) → ℝ) (u v : (X → Label) → X → Axis → ℝ),
    (∀ l, 0 ≤ p l) ∧ (∑ l, p l) = 1 ∧
    (∀ l x, physical (u l x) ∧ physical (v l x)) ∧
    ∀ b, w b = ∑ l, p l * ∏ x, (bloch (u l x) (b x).1 * bloch (v l x) (b x).2)

namespace Drive

variable {P : Footprints ℕ X} {D : Drive P} {a : ℕ → ℝ} {h : ℝ} {n : ℕ}

theorem unit (D : Drive P) (a : ℕ → ℝ) (n : ℕ)
    (trace : ∀ i < n, ∃ x, D.mult i x none = 0) :
    (D.circuit a).run n (fun _ => (none,none)) = 1 := by
  induction n with
  | zero => simp [circuit,ArrayCircuit.run,depol,shrink]
  | succ n ih =>
    obtain ⟨x,hx⟩ := trace n (by omega)
    have hz : (∏ y, D.factor n y (none,none)) = 0 :=
      prod_eq_zero (mem_univ x) (by simp [factor,hx])
    rw [ArrayCircuit.run]
    change D.step a n _ _ = 1
    simp [step,hz,shrink,ih (fun i hi => trace i (by omega))]

namespace Small

variable (S : D.Small a n h)

def probability (l : X → Label) :=
  Z (S.response l).weight (range n) / 72 ^ Fintype.card X

theorem positive (l : X → Label) : 0 < S.probability l :=
  div_pos ((S.response l).positive _) (by positivity)

/-- The linear array itself is reconstructed, with no volume-dependent
error term. -/
theorem entries (b : X → Pair) :
    (D.circuit a).run n b = ∑ l, S.probability l * product h l b := by
  rw [(D.circuit a).expansion]
  simp only [ArrayTable, Finset.sum_apply]
  simp only [probability,Z_eq,sum_div,sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl ?_
  intro A _
  let v := fun x => (D.circuit a).line x A n
  change (∏ i ∈ A, a i) * (∏ x, v x (b x)) =
    ∑ l : X → Label, ((∏ i ∈ A, a i) * ∏ x, coord h (v x) (l x)) /
      72 ^ Fintype.card X * ∏ x, atom h (l x) (b x)
  have hv (x : X) := (reconstruct S.pos.ne' (v x) (b x)).symm
  rw [prod_congr (s₁ := univ) rfl (fun x _ => hv x), Fintype.prod_sum,mul_sum]
  refine sum_congr rfl ?_
  intro l _
  rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ]
  ring

theorem total (trace : ∀ i < n, ∃ x, D.mult i x none = 0) :
    (∑ l, S.probability l) = 1 := by
  have h₁ := S.entries (fun _ => (none,none))
  rw [D.unit a n trace] at h₁
  simpa [product,atom,bloch] using h₁.symm

include S in
/-- Positive decomposition into physical product states in Pauli
coordinates of the partially transposed Choi matrix. -/
theorem separable (trace : ∀ i < n, ∃ x, D.mult i x none = 0) :
    mixture ((D.circuit a).run n) := by
  refine ⟨S.probability,(fun l x => first (l x).1 (l x).2.2.1),
    (fun l x => second h (l x).1 (l x).2.1 (l x).2.2.1 (l x).2.2.2.1 (l x).2.2.2.2),
    fun l => (S.positive l).le, S.total trace, ?_, ?_⟩
  · exact fun _ _ => ⟨first_valid _ _, second_valid S.small _ _ _ _ _⟩
  · exact S.entries

end Small
end Drive
end Gacs.Critical
