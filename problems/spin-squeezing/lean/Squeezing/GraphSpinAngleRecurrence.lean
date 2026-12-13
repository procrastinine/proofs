module

public import Squeezing.GraphSpinAngleShapes

@[expose] public section

/-!
# The endpoint fixes all charge blocks
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}


variable {E : Type*} [AddCommGroup E] [Module ℝ E] {F : ℕ → E}

/-- Count steps below the top of the shorter spin ladder. -/
def Recurs (d : ℕ) (S : ℝ) (F : ℕ → E) : Prop :=
  ∀ i : ℕ, (i:ℝ) < 2*S →
    center d S (S-i) • F i =
      pair d S (S-i) • F (i-1) + pair d S (S-i-1) • F (i+1)

theorem pair_top (d : ℕ) (S : ℝ) : pair d S S = 0 := by
  simp [pair,step]

theorem pair_positive (d : ℕ) (hi : (i:ℝ) < 2*S) : 0 < pair d S (S-i-1) := by
  have h₁ := Nat.cast_nonneg (α:=ℝ) i
  have h₂ := Nat.cast_nonneg (α:=ℝ) d
  exact mul_pos (step_pos (by linarith) (by linarith)) (step_pos (by linarith) (by linarith))

theorem shape_top (hd : d ≤ 2) (hs : 1 ≤ S) : 0 < shape d S S := by
  have h := shell_pos (S:=S) (q:=S) (by rw [abs_of_pos (by linarith : 0 < S)])
  have h' := shell_pos (S:=S+1) (q:=S) (by rw [abs_of_pos (by linarith : 0 < S)]; linarith)
  interval_cases d <;> simp only [shape]
  · nlinarith
  · exact mul_pos (by linarith) h
  exact mul_pos h h'

theorem shape_recurs (hd : d ≤ 2) (v : E) :
    Recurs d S (fun i => shape d S (S-i) • v) := by
  intro i hi
  have hq : |S-(i:ℝ)| ≤ S := abs_le.mpr ⟨by linarith,sub_le_self _ (by positivity)⟩
  simp only [smul_smul,←add_smul,Nat.cast_add,Nat.cast_one,←sub_sub]
  rw [recurrence hd hq]
  cases i with
  | zero => simp [pair_top]
  | succ i =>
    rw [Nat.succ_sub_one,Nat.cast_succ,show S-(i+1)+1 = S-(i:ℝ) by ring]

theorem Recurs.unique {G : ℕ → E} (h : Recurs d S F) (g : Recurs d S G)
    (h₀ : F 0 = G 0) (hi : (i:ℝ) ≤ 2*S) : F i = G i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact h₀
    | succ i =>
      rw [Nat.cast_succ] at hi
      have hi' : (i:ℝ) < 2*S := by linarith
      have hb : ((i-1:ℕ):ℝ) ≤ 2*S :=
        le_trans (Nat.cast_le.mpr (by omega : i-1 ≤ i)) hi'.le
      have he := h i hi'
      rw [ih i (by omega) hi'.le,ih (i-1) (by omega) hb,g i hi'] at he
      have ht := (add_left_cancel he).symm
      have hg := congrArg (fun z : E => (pair d S (S-i-1))⁻¹ • z) ht
      simpa only [inv_smul_smul₀ (pair_positive d hi').ne'] using hg

theorem Recurs.matrix (h : Recurs d S F) (hd : d ≤ 2) (hs : 1 ≤ S) :
    ∃ C : E, ∀ i : ℕ, (i:ℝ) ≤ 2*S → F i = shape d S (S-i) • C := by
  let C := (shape d S S)⁻¹ • F 0
  refine ⟨C,fun i hi => h.unique (shape_recurs hd C) ?_ hi⟩
  simp only [C,Nat.cast_zero,sub_zero,smul_inv_smul₀ (shape_top hd hs).ne']

end Squeezing.GraphSpin.Angle
