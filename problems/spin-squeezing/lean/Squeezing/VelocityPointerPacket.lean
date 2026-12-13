module

public import Squeezing.VelocityPointerFourier

@[expose] public section

/-!
# A pointer packet with finite support

A plateau of width w between two linear ramps gives a normalized packet on
3w levels whose discrete Dirichlet energy is at most 3/w².
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {w : ℕ} [NeZero w]

def ramp (i : Fin (3*w)) := min i.val (min w (3*w-i.val))

theorem ramp_start : ramp (0 : Fin (3*w)) = 0 := by simp [ramp]

omit [NeZero w] in
theorem ramp_mass (w : ℕ) :
    (w:ℝ)^3 ≤ ∑ i : Fin (3*w), (ramp i:ℝ)^2 := by
  let mid : Fin w → Fin (3*w) := fun i => ⟨i.val + w,by omega⟩
  have hinj : Function.Injective mid := by
    intro i j h
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val h)
  have hmid (i : Fin w) : ramp (mid i) = w := by
    change min (i.val+w) (min w (3*w-(i.val+w))) = w
    omega
  let s := Finset.univ.image mid
  calc
    (w:ℝ)^3 = ∑ i ∈ s, (ramp i:ℝ)^2 := by
      rw [Finset.sum_image hinj.injOn]
      simp only [hmid,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => sq_nonneg _

theorem next_cases {n : ℕ} [NeZero n] (i : Fin n) :
    (i+1).val = i.val + 1 ∨ (i+1 = 0 ∧ i.val + 1 = n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Fin.val_add_one]
    split
    next h => subst i; simp
    next => exact .inl rfl

theorem ramp_diff (i : Fin (3*w)) :
    ((ramp i:ℝ) - ramp (i+1))^2 ≤ 1 := by
  have he : ramp i ≤ ramp (i+1) + 1 ∧ ramp (i+1) ≤ ramp i + 1 := by
    unfold ramp
    rcases next_cases i with h|⟨h,e⟩
    · omega
    · rw [h,Fin.val_zero]; omega
  have h₁ : (ramp i:ℝ) ≤ ↑(ramp (i+1)) + 1 := by exact_mod_cast he.1
  have h₂ : (ramp (i+1):ℝ) ≤ ↑(ramp i) + 1 := by exact_mod_cast he.2
  nlinarith

def mass (w : ℕ) := Real.sqrt (∑ i : Fin (3*w), (ramp i:ℝ)^2)

theorem mass_bound (w : ℕ) [NeZero w] : 0 < (w:ℝ)^3 ∧ (w:ℝ)^3 ≤ mass w^2 := by
  have hw : 0 < w := NeZero.pos w
  have hw' : 0 < (w:ℝ)^3 := by positivity
  have he := ramp_mass w
  rw [mass,Real.sq_sqrt (hw'.le.trans he)]
  exact ⟨hw',he⟩

def packet (i : Fin (3*w)) := (ramp i:ℝ)/mass w

theorem packet_start : packet (0 : Fin (3*w)) = 0 := by
  rw [packet,ramp_start,Nat.cast_zero,zero_div]

theorem packet_unit (w : ℕ) [NeZero w] :
    ∑ i : Fin (3*w), packet i^2 = 1 := by
  have hm := (mass_bound w).1.trans_le (ramp_mass w)
  simp only [packet,div_pow,←Finset.sum_div,mass,Real.sq_sqrt hm.le]
  exact div_self hm.ne'

theorem packet_diff (w : ℕ) [NeZero w] :
    ∑ i : Fin (3*w), (packet i - packet (i+1))^2 ≤ 3/(w:ℝ)^2 := by
  simp only [packet,←sub_div,div_pow,←Finset.sum_div]
  obtain ⟨hw,hb⟩ := mass_bound w
  have hw' : (0:ℝ) < w := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ ≤ (3*w:ℝ) / mass w^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa using Finset.sum_le_card_nsmul Finset.univ
        (fun i : Fin (3*w) => ((ramp i:ℝ)-ramp (i+1))^2) 1 (fun i _ => ramp_diff i)
    _ ≤ (3*w:ℝ) / (w:ℝ)^3 := div_le_div_of_nonneg_left (by positivity) hw hb
    _ = _ := by field_simp

end Squeezing.Velocity.Pointer
