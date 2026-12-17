import Kpz.ThermalRegister.LogHit

/-!
# Uniform time scale for a tracial register

An estimate on the drift at large Casimir and an estimate on the
second moment at small Casimir give an explicit supersolution.
A common factor q in the moment bounds accounts for rapidity
dependence. In particular q = (1+(u/s)²)⁻² costs its reciprocal.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Real Kpz.LaxFamily Kpz.Rows

namespace Kpz.ThermalRegister

namespace Casimir

variable {ι : Type} [Fintype ι] {p : ι → ι → ℝ} {c : ι → ℝ}
  {s b B L D : ℝ}

variable {q : ℝ}

def factor (B L : ℝ) := 2*B^2*(L+1)^2

def time (B L : ℝ) := factor B L * ((B+1)/log 2+2)

lemma factor_bounds (hB : 1 ≤ B) (hL : 1 ≤ L) :
    B^2 ≤ factor B L ∧ 2*B*(L+1)^2 ≤ factor B L ∧ 1 ≤ factor B L := by
  have h₂ := le_self_pow₀ hB (by decide : (2:ℕ) ≠ 0)
  have h₃ : 1 ≤ (L+1)^2 := one_le_pow₀ (by linarith)
  have h₄ : B^2 ≤ factor B L := by
    rw [factor, mul_assoc, mul_comm (B^2), ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  refine ⟨h₄,?_,hB.trans (h₂.trans h₄)⟩
  exact mul_le_mul_of_nonneg_right (by linarith : 2*B ≤ 2*B^2) (sq_nonneg _)

/-- A sector may use either estimate. This allows any overlap
between the small- and large-Casimir ranges. -/
def MomentBound (p : ι → ι → ℝ) (c : ι → ℝ) (s q B : ℝ) (i : ι) : Prop :=
  B * drift p c i ≤ -q ∨
    (drift p c i * s^3 ≤ B*q*(1+c i) ∧
     q*(1+c i)^2 ≤ B*s^2*second p c i)

lemma MomentBound.decrease {i : ι} (h : MomentBound p c s q B i)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hl : factor B L * B ≤ s) (hq : 0 < q) (hc : 0 ≤ c i) (hmax : 1+c i ≤ B*s^2) :
    Decrease p c L (q/(factor B L*s^2)) i := by
  obtain ⟨h₁,h₂,h₃⟩ := factor_bounds hB hL
  have hB' := zero_lt_one.trans_le hB
  have hf := zero_lt_one.trans_le h₃
  have hs' := zero_lt_one.trans_le hs
  rcases h with h | ⟨hd,hv⟩
  · left
    apply le_trans ((le_div_iff₀' hB').mpr h)
    rw [neg_div,neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,div_le_div_iff₀
      (by positivity) hB']
    calc
      _ ≤ q*(B*s^2)*B := by gcongr
      _ = q*(B^2*s^2) := by ring
      _ ≤ _ := by gcongr
  right
  constructor
  · apply le_trans ((le_div_iff₀ (by positivity : 0 < s^3)).mpr hd)
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = q * (1+c i) * (factor B L * B) * s^2 := by ring
      _ ≤ q * (1+c i) * s * s^2 := by gcongr
      _ = _ := by ring
  apply le_trans _ ((div_le_iff₀' (by positivity : 0 < B*s^2)).mpr hv)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = q*(1+c i)^2*(2*B*(L+1)^2)*s^2 := by ring
    _ ≤ q*(1+c i)^2*factor B L*s^2 := by gcongr
    _ = _ := by ring

theorem time_pos (hB : 1 ≤ B) (hL : 1 ≤ L) : 0 < time B L := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hf := (factor_bounds hB hL).2.2
  unfold time
  positivity

theorem time_bounds (hB : 1 ≤ B) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hq : 0 < q) (hq' : q ≤ 1) :
    1 ≤ time B L * s^2 * log (2*s) / q ∧
    ∀ x : ℝ, 0 ≤ x → 1+x ≤ B*s^2 →
      log (1+x) ≤ time B L * s^2 * log (2*s) / q * (q / (factor B L*s^2)) := by
  have hf := (factor_bounds hB hL).2.2
  have hf' := zero_lt_one.trans_le hf
  have hs' := zero_lt_one.trans_le hs
  have hB' := zero_lt_one.trans_le hB
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hls : log 2 ≤ log (2*s) := log_le_log (by norm_num) (by linarith)
  have hls' := hl.trans_le hls
  have h₀ : B+1 ≤ (B+1)/log 2 * log (2*s) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    gcongr
  have h₁ : B+1+2*log (2*s) ≤
      time B L * s^2 * log (2*s) / q * (q / (factor B L*s^2)) := by
    rw [time]
    calc
      _ ≤ (B+1)/log 2 * log (2*s)+2*log (2*s) := by linarith
      _ = _ := by field_simp
  have ht := time_pos hB hL
  constructor
  · apply le_trans _ (mul_le_of_le_one_right
      (by positivity : 0 ≤ time B L*s^2*log (2*s)/q) ((div_le_one (by positivity)).mpr
        (hq'.trans (one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (n:=2) hs)))))
    exact le_trans (by linarith) h₁
  intro x hx hmax
  apply le_trans _ h₁
  apply le_trans (Real.log_le_log (show 0 < 1+x by positivity) hmax)
  rw [Real.log_mul hB'.ne' (by positivity),Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos hB',Real.log_le_log hs' (by linarith : s ≤ 2*s)]

end Casimir

end Kpz.ThermalRegister
