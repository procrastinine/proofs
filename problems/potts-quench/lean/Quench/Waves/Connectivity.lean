module

public import Quench.Waves.Links
public import Quench.Matrices.PositiveBranch

/-!
# Positive paths between any two half-filled configurations
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}

namespace Sorting

def countAt (y : Half n) (k : Fin (2*n)) : ℕ := (bits y.1 k).val

def moment (y : Half n) := ∑ k, k.val * countAt y k

theorem mass (y : Half n) : (∑ k, countAt y k) = n := (sum_bits y.1).trans y.2

theorem binary (y : Half n) (k : Fin (2*n)) : countAt y k < 2 := (bits y.1 k).val_lt

private theorem le_sorted {y z : Half n}
    (hy : Antitone (countAt y)) (hz : Antitone (countAt z)) (k : Fin (2*n)) :
    countAt y k ≤ countAt z k := by
  by_contra! h
  have ht := binary y k
  have hs (i : Fin (2*n)) : countAt z i ≤ countAt y i := by
    rcases le_total i k with hi|hi
    · have := hy hi
      have := binary z i
      omega
    have := hz hi
    omega
  have hl := sum_lt_sum (s := univ) (fun i _ => hs i) ⟨k,mem_univ _,h⟩
  rw [mass,mass] at hl
  exact lt_irrefl _ hl

theorem sorted_unique {y z : Half n}
    (hy : Antitone (countAt y)) (hz : Antitone (countAt z)) : y=z := by
  refine Subtype.ext (bits_injective (funext fun k => ?_))
  exact ZMod.val_injective _ (le_antisymm (le_sorted hy hz k) (le_sorted hz hy k))

private theorem rise {m : ℕ} (f : Fin m → ℕ) (h : ¬ Antitone f) :
    ∃ k : Fin m, k.val+1 < m ∧ f k < f (finRotate m k) := by
  cases m with
  | zero => exact (h fun i => i.elim0).elim
  | succ m =>
    rw [Fin.antitone_iff_succ_le] at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    have he : finRotate (m+1) i.castSucc = i.succ := by
      apply Fin.ext
      rw [rotate_val,Fin.val_castSucc,Fin.val_succ]
      split <;> omega
    exact ⟨i.castSucc,Nat.succ_lt_succ i.isLt,by rwa [he]⟩

theorem decrease {y z : Half n} {k l : Fin (2*n)} (hkl : k.val < l.val)
    (h : countAt y k < countAt y l)
    (hs : ∀ p, bits z.val p = bits y.val (Equiv.swap k l p)) : moment z < moment y := by
  have he (p : Fin (2*n)) : countAt z (Equiv.swap k l p) = countAt y p := by simp [countAt,hs]
  have hb := binary y l
  have hk : countAt y k = 0 := by omega
  have hl : countAt y l = 1 := by omega
  rw [moment,← Equiv.sum_comp (Equiv.swap k l) (fun p => p.val * countAt z p),moment]
  refine sum_lt_sum ?_ ⟨l,mem_univ _,by rw [he,Equiv.swap_apply_right,hl,mul_one,mul_one];exact hkl⟩
  intro p _
  rw [he]
  by_cases hp : p=k
  · simp [hp,hk]
  by_cases hq : p=l
  · simp [hq,hl,hkl.le]
  simp [Equiv.swap_apply_def,hp,hq]

theorem sorted [NeZero n] {d : ℝ} (hd : 0 ≤ d) (P : Half n → Prop)
    (step : ∀ i j, P i → 0 < realB n d 0 i j → P j) (y : Half n) :
    ∃ z, Antitone (countAt z) ∧ (P z ↔ P y) := by
  induction y using WellFounded.induction (measure moment).wf with
  | h y ih =>
    by_cases hy : Antitone (countAt y)
    · exact ⟨y,hy,Iff.rfl⟩
    obtain ⟨k,hk,hu⟩ := rise _ hy
    have hv : bits y.1 k ≠ bits y.1 (finRotate (2*n) k) :=
      fun he => hu.ne (congrArg ZMod.val he)
    obtain ⟨z,hs,hz,hz'⟩ := adjacent_hop hd y k hv
    have hlt : k.val < (finRotate (2*n) k).val := by rw [rotate_val,ite_eq_right hk.ne]; omega
    obtain ⟨w,hw,hw'⟩ := ih z (decrease hlt hu hs)
    exact ⟨w,hw,hw'.trans ⟨fun h => step z y h hz',fun h => step y z h hz⟩⟩

end Sorting

/-- Adjacent swaps sort the occupied sites without using the cut. -/
theorem realB_linked (n : ℕ) [NeZero n] (d : ℝ) (hd : 0 ≤ d) :
    Perron.Linked (realB n d 0) := by
  intro P step y hy z
  obtain ⟨y',h₁,e₁⟩ := Sorting.sorted hd _ step y
  obtain ⟨z',h₂,e₂⟩ := Sorting.sorted hd _ step z
  exact e₂.mp ((Sorting.sorted_unique h₁ h₂) ▸ e₁.mpr hy)

end Quench.Bethe
end
