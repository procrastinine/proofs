import Gacs.CA

/-!
# Crossing and confinement for directed paths

Use the spatial coordinates `u = x + y` and `v = x - y`. Every positive
coordinate path moves one unit in `u` and one signed unit in `v`. The
parity condition prevents two paths from reversing order between levels.
-/

namespace Gacs.Feedback.Paths

def Walk (v : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ i < n, v (i+1) = v i + 1 ∨ v (i+1) = v i - 1

def Same (v w : ℕ → ℤ) := v 0 % 2 = w 0 % 2

def Meets (v w : ℕ → ℤ) (n : ℕ) := ∃ i ≤ n, v i = w i

variable {v w : ℕ → ℤ} {n : ℕ}

theorem separate (hv : Walk v n) (hw : Walk w n) (h : Same v w)
    (a : v 0 < w 0) (hne : ¬ Meets v w n) : v n < w n := by
  have aux (i : ℕ) (hi : i ≤ n) : v i < w i ∧ v i % 2 = w i % 2 := by
    induction i with
    | zero => exact ⟨a,h⟩
    | succ i ih =>
      have he : v (i+1) ≠ w (i+1) := fun e => hne ⟨_, hi, e⟩
      obtain ⟨hl, hp⟩ := ih (by omega)
      have h₁ := hv i hi
      have h₂ := hw i hi
      omega
  exact (aux n le_rfl).1

theorem crossing (hv : Walk v n) (hw : Walk w n) (h : Same v w)
    (a : v 0 ≤ w 0) (b : w n ≤ v n) : Meets v w n := by
  rcases a.eq_or_lt with e|e
  · exact ⟨_, Nat.zero_le _, e⟩
  by_contra hne
  exact (separate hv hw h e hne).not_ge b

theorem wedge {l r : ℕ → ℤ} (hv : Walk v n) (hl : Walk l n) (hr : Walk r n)
    (h₁ : Same l v) (h₂ : Same v r) (a : l 0 ≤ v 0) (b : v 0 ≤ r 0)
    (c : r n ≤ l n) : Meets l v n ∨ Meets v r n := by
  rcases le_total (v n) (l n) with e|e
  · exact Or.inl (crossing hl hv h₁ a e)
  exact Or.inr (crossing hv hr h₂ b (c.trans e))

/-- Successive lifts of a directed cycle. We allow different fluctuations
about the parallel lines for every lift. -/
structure Barrier (v : ℕ → ℤ) (n : ℕ) (scale slope gap width : ℤ) where
  line : ℤ → ℕ → ℤ
  offset : ℤ
  walks : ∀ k, Walk (line k) n
  parity : ∀ k, Same v (line k)
  tube : ∀ k i, i ≤ n →
    |scale * line k i - slope * (i : ℤ) - (offset + k * gap)| ≤ width

namespace Barrier

variable {a b M W : ℤ} (bar : Barrier v n a b M W)

theorem brackets (ha : 0 < a) (hm : W < M) (hw : 0 ≤ W) :
    ∃ k : ℤ, bar.line (k-1) 0 < v 0 ∧ v 0 < bar.line (k+2) 0 ∧
      bar.offset + k * M ≤ a * v 0 ∧ a * v 0 < bar.offset + k * M + M := by
  let t := a * v 0 - bar.offset
  let k := t / M
  have hp : 0 < M := by omega
  have hk : 0 ≤ t - k*M ∧ t - k*M < M := by
    unfold k
    rw [mul_comm, ← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  unfold t at hk
  have h₁ := abs_le.mp (bar.tube (k-1) 0 (Nat.zero_le _))
  have h₂ := abs_le.mp (bar.tube (k+2) 0 (Nat.zero_le _))
  simp only [Nat.cast_zero, mul_zero, sub_zero, sub_mul, add_mul, one_mul] at h₁ h₂
  refine ⟨k, ?_, ?_, by omega, by omega⟩
  · exact lt_of_mul_lt_mul_left (by omega : a * bar.line (k-1) 0 < a * v 0) ha.le
  · exact lt_of_mul_lt_mul_left (by omega : a * v 0 < a * bar.line (k+2) 0) ha.le

def Hit := ∃ k, Meets v (bar.line k) n

theorem confined (hv : Walk v n) (ha : 0 < a) (hm : W < M) (hw : 0 ≤ W)
    (avoid : ¬bar.Hit) :
    |a * v n - b * (n : ℤ) - a * v 0| ≤ 2*M + W := by
  obtain ⟨k, hl, hr, h₁, h₂⟩ := bar.brackets ha hm hw
  have l := separate (bar.walks (k-1)) hv (Eq.symm (bar.parity (k-1))) hl
    (fun ⟨i, hi, he⟩ => avoid ⟨k-1, i, hi, he.symm⟩)
  have r := separate hv (bar.walks (k+2)) (bar.parity (k+2)) hr
    (fun he => avoid ⟨k+2, he⟩)
  have ll := mul_lt_mul_of_pos_left l ha
  have rr := mul_lt_mul_of_pos_left r ha
  have h₃ := abs_le.mp (bar.tube (k-1) n le_rfl)
  have h₄ := abs_le.mp (bar.tube (k+2) n le_rfl)
  simp only [sub_mul, add_mul, one_mul] at h₃ h₄
  rw [abs_le]
  omega

theorem forced (l : Barrier v n a 1 M W) (r : Barrier v n a (-1) M W)
    (hv : Walk v n) (ha : 0 < a) (hm : W < M) (hw : 0 ≤ W)
    (long : 2*M + W < n) : l.Hit ∨ r.Hit := by
  by_contra! he
  have h₁ := abs_le.mp (l.confined hv ha hm hw he.1)
  have h₂ := abs_le.mp (r.confined hv ha hm hw he.2)
  simp only [neg_one_mul, one_mul] at h₁ h₂
  omega

end Barrier
end Gacs.Feedback.Paths
