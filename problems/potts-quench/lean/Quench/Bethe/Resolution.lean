module

public import Quench.Bethe.Overlap

/-!
# The two parities separate all vectors at half filling

The character sums isolate each vertical label. At a fixed second
bit the remaining ambiguity is the orientation of one arrow.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

abbrev Half (n : ℕ) := { y : Arrows n // balanced y }

variable [NeZero n]

def transform (d : Bit) : Matrix (Half n) (Spin n) ℝ :=
  fun y x => overlap d y.1 x

theorem flip_odd (w : Half n → ℝ) (x : Spin n) :
    ((transform 1)ᵀ *ᵥ w) (reverse x) = -((transform 1)ᵀ *ᵥ w) x := by
  simp [Matrix.mulVec,dotProduct,transform,overlap_reverse]

theorem parity_sum (y z : Arrows n) (b : Row n) (hb : horizontal y = gradient b) :
    amplitude 0 z b + sign (y.1 0 + b 0) * amplitude 1 z b =
      if horizontal y = horizontal z ∧ y.1 0 = z.1 0 then 2 else 0 := by
  by_cases h : horizontal z = gradient b
  · have he : y.1 0 + b 0 + (z.1 0 + b 0) = y.1 0 + z.1 0 := by
      rw [bit_pair,bit_twice,add_zero]
    simp only [amplitude,h,hb,ite_true,zero_mul,one_mul,sign_zero,← sign_add,he,
      true_and]
    by_cases hl : y.1 0 = z.1 0
    · rw [ite_eq_left hl,(bit_eq _ _).mp hl,sign_zero]
      norm_num
    rw [ite_eq_right hl,(bit_flip _ _).mp hl,sign_one]
    ring
  simp [amplitude,h,hb,Ne.symm h]

def probe (y : Half n) (b : Row n) (f : Spin n → ℝ) :=
  ∑ a : Row n, phase (vertical y.1) a * f (join a b)

theorem probe_entry (d : Bit) (y z : Half n) (b : Row n) :
    probe y b (transform d z) =
       (if vertical y.1 = vertical z.1 then (Fintype.card (Row n):ℝ) else 0) *
         amplitude d z.1 b := by
  simp only [probe,transform,overlap,fst_join,snd_join,← mul_assoc,← sum_mul,
    phase_orthogonal]

theorem probe_pair (y z : Half n) (b : Row n) (hb : horizontal y.1 = gradient b) :
    probe y b (transform 0 z) + sign (y.1.1 0 + b 0) * probe y b (transform 1 z) =
        if y = z then 2 * (Fintype.card (Row n):ℝ) else 0 := by
  rw [probe_entry,probe_entry,mul_left_comm (sign _),← mul_add,parity_sum _ _ _ hb]
  by_cases h : y=z
  · subst z
    simp [mul_comm]
  rw [ite_eq_right h]
  split_ifs with hv hh
  · exact False.elim (h (Subtype.ext (determined hv hh.1 hh.2)))
  all_goals ring

theorem probe_sum (d : Bit) (y : Half n) (b : Row n) (w : Half n → ℝ) :
    probe y b ((transform d)ᵀ *ᵥ w) = ∑ z, probe y b (transform d z) * w z := by
  simp only [probe,mulVec,dotProduct,transpose_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem injective {w : Half n → ℝ}
    (h₀ : (transform 0)ᵀ *ᵥ w = 0) (h₁ : (transform 1)ᵀ *ᵥ w = 0) : w = 0 := by
  funext y
  obtain ⟨b,hb⟩ := compatible y.2
  have h : probe y b ((transform 0)ᵀ *ᵥ w) +
      sign (y.1.1 0 + b 0) * probe y b ((transform 1)ᵀ *ᵥ w) = 0 := by
    simp [h₀,h₁,probe]
  simp only [probe_sum,mul_sum,← mul_assoc,← sum_add_distrib,← add_mul,
    probe_pair y _ b hb,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

def start (n : ℕ) : Half n :=
  ⟨(fun _ => 0,fun _ => 1),by
    have h : (1:Bit).val = 1 := by decide
    simp [balanced,number,h]⟩

theorem positive {f : Spin n → ℝ} (h : ∀ x, 0 < f x) :
    transform 0 *ᵥ f ≠ 0 := by
  have hv : vertical (start n).1 = 0 := funext fun _ => by
    change (0:Bit)+1+1 = 0
    rw [zero_add,bit_twice]
  have ha : horizontal (start n).1 = gradient 0 := by
    funext i
    change (0:Bit)+1+1 = 0+0
    rw [zero_add,bit_twice,zero_add]
  have hp : 0 < (transform 0 *ᵥ f) (start n) := by
    simp only [mulVec,dotProduct,transform,overlap,hv,phase_zero,one_mul,amplitude,
      zero_mul,sign_zero]
    refine sum_pos' (fun i _ => mul_nonneg (by split_ifs <;> norm_num) (h i).le)
      ⟨join 0 0,mem_univ _,?_⟩
    simpa [ha] using h (join 0 0)
  exact fun he => hp.ne' (congrFun he _)

end Quench.Bethe.Four
end
