import Gacs.Born

/-!
# Coherent rotations until the first successful pulse

A common ancilla has a blank label and one label for each attempted rotation.
The amplitudes of earlier successes are left unchanged. On a blank input the
rotation makes a superposition of the blank and the new label. This gives
an exact norm calculation and a lower bound for any final test that accepts
all the nonblank labels. We extend the maps by zero off the admissible inputs
at each cut. All input vectors reached in the circuit are admissible.
-/

open Real
open scoped NNReal

noncomputable section

namespace Gacs.Hybrid

structure Pulses where
  G : Finset ℕ
  sine : ℕ → ℝ
  pos : ∀ i, 0 ≤ sine i
  small : ∀ i, sine i ≤ 1
  idle : ∀ i, i ∉ G → sine i = 0

namespace Pulses

variable (p : Pulses)

abbrev Label := Option ↥p.G

def cosine (i : ℕ) : ℝ := √(1 - p.sine i ^ 2)

theorem orthogonal (i : ℕ) : p.cosine i ^ 2 + p.sine i ^ 2 = 1 := by
  have h : 0 ≤ 1 - p.sine i ^ 2 := by nlinarith [p.pos i, p.small i]
  rw [cosine, Real.sq_sqrt h]
  ring

theorem cosine_pos (i : ℕ) : 0 ≤ p.cosine i := Real.sqrt_nonneg _

/-- The last coefficient is one to preserve earlier labels, zero for
the difference between the actual and reference gates. -/
def go (i : ℕ) (c s d : ℝ) : Ket p.Label →+ Ket p.Label where
  toFun v := WithLp.toLp 2 (fun
    | none => (c:ℂ) * v none
    | some j => if j.val < i then (d:ℂ) * v (some j)
        else if j.val = i then (s:ℂ) * v none else 0)
  map_zero' := by ext a; cases a <;> simp
  map_add' := by
    intro v w
    ext a
    cases a <;> simp [mul_add, ite_add_ite]

@[simp] theorem blank (i : ℕ) (c s d : ℝ) (v : Ket p.Label) :
    p.go i c s d v none = (c:ℂ) * v none := rfl

theorem label (i : ℕ) (c s d : ℝ) (v : Ket p.Label) (j : ↥p.G) :
    p.go i c s d v (some j) = if j.val < i then (d:ℂ) * v (some j)
      else if j.val = i then (s:ℂ) * v none else 0 := rfl

theorem mass (v : Ket p.Label) :
    ‖v‖ ^ 2 = ‖v none‖ ^ 2 + ∑ j : ↥p.G, ‖v (some j)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

theorem blank_le (v : Ket p.Label) : ‖v none‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [p.mass]
  exact le_add_of_nonneg_right (by positivity)

theorem go_mass (i : ℕ) (c s d : ℝ) (v : Ket p.Label) (hs : i ∉ p.G → s = 0) :
    ‖p.go i c s d v‖ ^ 2 = (c ^ 2 + s ^ 2) * ‖v none‖ ^ 2 +
      d ^ 2 * ∑ j : ↥p.G, if j.val < i then ‖v (some j)‖ ^ 2 else 0 := by
  have hh : (∑ j : ↥p.G, if j.val = i then s ^ 2 * ‖v none‖ ^ 2 else 0) =
      s ^ 2 * ‖v none‖ ^ 2 := by
    rw [← Finset.sum_subtype p.G (p := fun j => j ∈ p.G) (fun _ => Iff.rfl)
      (fun j => if j = i then s ^ 2 * ‖v none‖ ^ 2 else 0), Finset.sum_ite_eq']
    split
    · rfl
    · simp [hs ‹_›]
  rw [p.mass, p.blank, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    add_mul, add_assoc, ← hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [p.label]
  rcases lt_trichotomy j.val i with h|h|h
  · simp [h, h.ne, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp [h, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp [h.not_gt, h.ne']

theorem contraction (i : ℕ) (c s : ℝ) (v : Ket p.Label) (hs : i ∉ p.G → s = 0)
    (h : c ^ 2 + s ^ 2 = 1) : ‖p.go i c s 1 v‖₊ ≤ ‖v‖₊ := by
  refine NNReal.coe_le_coe.mp ?_
  change ‖_‖ ≤ ‖v‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [p.go_mass _ _ _ _ _ hs, h, one_pow, one_mul, one_mul, p.mass v]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  split <;> simp

theorem difference (i : ℕ) (v : Ket p.Label) :
    p.go i (p.cosine i) (p.sine i) 1 v - p.go i 1 0 1 v =
      p.go i (p.cosine i - 1) (p.sine i) 0 v := by
  ext a
  cases a with
  | none => simp [sub_mul]
  | some j => by_cases h : j.val < i <;> simp [p.label, h]

theorem diff_norm (i : ℕ) (v : Ket p.Label) :
    ‖p.go i (p.cosine i) (p.sine i) 1 v - p.go i 1 0 1 v‖ ≤ ‖v‖ * (2 * p.sine i) := by
  have hc := p.orthogonal i
  have h₀ := p.cosine_pos i
  have h₁ : p.cosine i ≤ 1 := by nlinarith [sq_nonneg (p.sine i)]
  have hs := p.pos i
  rw [p.difference]
  apply le_of_sq_le_sq _ (by positivity)
  rw [p.go_mass _ _ _ _ _ (p.idle i), zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
    mul_pow, mul_comm (‖v‖ ^ 2)]
  exact mul_le_mul (by nlinarith [sq_nonneg (p.sine i)]) (p.blank_le v)
    (sq_nonneg _) (sq_nonneg _)

def circuit : Circuit (Ket p.Label) where
  actual i := p.go i (p.cosine i) (p.sine i) 1
  ideal i := p.go i 1 0 1
  cost i := ⟨2 * p.sine i, mul_nonneg (by norm_num) (p.pos i)⟩
  actual_le i v := p.contraction _ _ _ v (p.idle i) (p.orthogonal i)
  ideal_le i v := p.contraction _ _ _ v (fun _ => rfl) (by norm_num)
  diff_le i v := NNReal.coe_le_coe.mp (p.diff_norm i v)


def input : Ket p.Label := EuclideanSpace.single none 1

def state (i : ℕ) : Ket p.Label := p.circuit.run ∅ ∅ p.input i

theorem state_zero : p.state 0 = p.input := rfl

theorem state_succ (i : ℕ) :
    p.state (i+1) = p.go i (p.cosine i) (p.sine i) 1 (p.state i) := by
  simp [state, Circuit.run, Circuit.gate, circuit]

theorem ready (i : ℕ) (j : ↥p.G) (h : i ≤ j.val) : p.state i (some j) = 0 := by
  cases i with
  | zero => simp [p.state_zero, input]
  | succ i => simp [p.state_succ, p.label, show ¬j.val < i by omega, show j.val ≠ i by omega]

theorem initial : ‖p.input‖₊ = 1 := by simp [input]

theorem normalized (i : ℕ) : ‖p.state i‖₊ = 1 := by
  induction i with
  | zero => exact p.initial
  | succ i ih =>
    rw [← ih]
    refine NNReal.eq ?_
    change ‖_‖ = ‖_‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [p.state_succ, p.go_mass _ _ _ _ _ (p.idle i), p.orthogonal, one_pow, one_mul,
      one_mul, p.mass (p.state i)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    split
    · rfl
    · simp [p.ready i j (by omega)]

theorem blank_decay (i : ℕ) :
    ‖p.state i none‖ ^ 2 ≤ Real.exp (-(∑ j ∈ Finset.range i, p.sine j ^ 2)) := by
  induction i with
  | zero => simp [p.state_zero, input]
  | succ i ih =>
    rw [p.state_succ, p.blank, norm_mul, mul_pow, Complex.norm_of_nonneg (p.cosine_pos i),
      Finset.sum_range_succ, neg_add, add_comm, Real.exp_add]
    have h : p.cosine i ^ 2 = 1 - p.sine i ^ 2 := by linarith [p.orthogonal i]
    exact mul_le_mul (h.trans_le (Real.one_sub_le_exp_neg _)) ih (sq_nonneg _)
      (Real.exp_pos _).le

theorem failure (n : ℕ) (hg : p.G ⊆ Finset.range n)
    (B : Set p.Label) (h : ∀ j, some j ∈ B) :
    1 - Real.exp (-(∑ j ∈ p.G, p.sine j ^ 2)) ≤ ‖select B (p.state n)‖ ^ 2 := by
  classical
  rw [Finset.sum_subset hg (fun j _ hj => by simp [p.idle j hj])]
  have h₁ : ‖p.state n‖ = 1 := congrArg (fun r : ℝ≥0 => (r:ℝ)) (p.normalized n)
  have hm := p.mass (p.state n)
  rw [h₁, one_pow] at hm
  rw [p.mass]
  have he (j : ↥p.G) : select B (p.state n) (some j) = p.state n (some j) := by
    simp [select_apply, h j]
  simp_rw [he]
  linarith [p.blank_decay n, sq_nonneg ‖select B (p.state n) none‖]

/-- Either the label remains unchanged or a pulse takes the blank to
its own label. The latter case is excluded by the reference gates. -/
theorem transition (i : ℕ) (c s : ℝ) (a b : p.Label)
    (h : Entry (p.go i c s 1) a b) :
    (a = b ∧ ∀ j, a = some j → j.val < i) ∨
    (a = none ∧ ∃ j : ↥p.G, b = some j ∧ j.val = i ∧ s ≠ 0) := by
  obtain ⟨z,hz⟩ := h
  cases b with
  | none =>
    cases a with
    | none => simp
    | some k => simp at hz
  | some j =>
    rw [p.label] at hz
    split at hz
    · rename_i hj
      have ha : a = some j := by
        by_contra he
        simp [Ne.symm he] at hz
      left
      subst a
      simp [hj]
    · split at hz
      · rename_i hj
        cases a with
        | none =>
          right
          exact ⟨rfl, j, rfl, hj, fun he => hz (by simp [he])⟩
        | some k => simp at hz
      · contradiction

end Pulses
end Gacs.Hybrid
