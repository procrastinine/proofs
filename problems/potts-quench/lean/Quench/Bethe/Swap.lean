module

public import Quench.Bethe.Resolution

/-!
# The two local terms after the binary Fourier transformation

The transverse term exchanges unlike arrows within one pair.
The exchange between sites exchanges the two arrows across the bond.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

theorem recolour_action (f : Spin n → ℝ) (x : Spin n) (j : Fin n) :
    ∑ z, recolour j x z * f z = ∑ a, f (Function.update x j a) := by
  simp only [recolour_eq,sum_mul]
  rw [sum_comm,← Equiv.sum_comp (Equiv.addLeft (x j)) (fun a => f (Function.update x j a))]
  refine sum_congr rfl fun c _ => ?_
  have he : x + Pi.single j c = Function.update x j (x j+c) := by
    funext i
    by_cases h : i=j
    · simp [h]
    simp [h]
  simp [δ,he,ite_mul]

theorem row_rewrite (u : Row n) (j : Fin n) (a : Bit) :
    Function.update u j a = u + Pi.single j (u j + a) := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [Function.update_self,Pi.add_apply,Pi.single_eq_same,← add_assoc,bit_twice,zero_add]
  simp [h]

theorem phase_update (u v : Row n) (j : Fin n) (a : Bit) :
    phase u (Function.update v j a) = phase u v * sign (u j * v j) * sign (u j * a) := by
  rw [phase_symm,row_rewrite,phase_add,phase_symm v u]
  have he (x : Bit) : phase (Pi.single j x) u = sign (x * u j) := by
    simp [phase,Pi.single_apply]
  rw [he,add_mul,sign_add,mul_comm _ (u j),mul_comm a,mul_assoc]

theorem update_pair (f : Row n → ℝ) (v : Row n) (j : Fin n) :
    f (Function.update v j 0) + f (Function.update v j 1) = f v + f (change v j) := by
  rw [row_rewrite,row_rewrite]
  rcases bit (v j) with h|h <;> simp [h,change,add_comm]

variable [NeZero n]

theorem overlap_update (d : Bit) (y : Arrows n) (x : Spin n) (j : Fin n) (a : Colour) :
    overlap d y (Function.update x j a) =
        phase (vertical y) (fstRow x) * sign (vertical y j * high (x j)) *
          (sign (vertical y j * high a) *
            amplitude d y (Function.update (sndRow x) j (low a))) := by
  have hu (g : Colour → Bit) :
      g ∘ Function.update x j a = Function.update (g ∘ x) j (g a) := by
    funext i
    by_cases h : i=j <;> simp [h]
  rw [overlap,fstRow,sndRow,hu,hu,phase_update]
  simp only [Function.comp_apply,fstRow,sndRow,mul_assoc]

theorem on_site (d : Bit) (y : Arrows n) (x : Spin n) (j : Fin n) :
    ∑ z, recolour j x z * overlap d y z =
      if vertical y j = 0 then 2 * (overlap d y x + overlap d (odd y j) x) else 0 := by
  rw [recolour_action]
  simp only [overlap_update,← mul_sum]
  rw [high_fourier _ (fun v => amplitude d y (Function.update (sndRow x) j v)),update_pair,
    overlap_odd,overlap]
  split_ifs with h
  · rw [h,zero_mul,sign_zero]
    ring
  ring

theorem cut_add (a b : Bit) (j : Fin n) : cut (a+b) j = cut a j + cut b j := by
  by_cases h : j=0 <;> simp [cut,h]

theorem on_bond (s d : Bit) (y : Arrows n) (x : Spin n) (j : Fin n) :
    q Colour * δ (x j + seam (cut (s+d) j)) (x (prev j)) * overlap d y x =
      if horizontal y j = 0 then
        2 * (overlap d y x + sign (cut s j) * overlap d (even y j) x)
      else 0 := by
  rw [overlap_even]
  by_cases ho : overlap d y x = 0
  · simp [ho]
  have hc := supported d y x j ho
  simp only [q,ZMod.card,δ,high_eq,high_shift,low_shift]
  by_cases he : horizontal y j = 0
  · simp only [he,ite_true,hc.mp he,and_true,Nat.cast_ofNat]
    rw [mul_ite,mul_one,mul_zero,character_eq,cut_add]
    simp only [sign_add]
    ring
  simp [he,mt hc.mpr he]

end Quench.Bethe.Four
end
