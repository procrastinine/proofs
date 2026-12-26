import Kpz.ThermalOrder.Primitive

/-!
# Contractions of the third charge

The symmetrized product of an ordered pair with a sum of charges splits exactly into products of three separated operators and products in which the third charge is close to one member of the pair.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d]

theorem Near.commute_far {l l' x y : ℝ} {X Y : Obs d n} (hx : Near l x X) (hy : Near l' y Y) (h : l+l' < |x-y|) : Commute X Y := by
  rcases lt_abs.mp h with h | h
  · exact (commute_real (a:=y+l') (b:=x-l) (by linarith) (hy.mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)) (hx.mono fun i hi => by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _))).symm
  · exact commute_real (a:=x+l) (b:=y-l') (by linarith) (hx.mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _)) (hy.mono fun i hi => by
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _))

/-- Sites at distance less than `L`. -/
def close (n L : ℕ) (x : ℤ) : Finset ℤ := (box n).filter fun z => |z-x| < L

/-- Sites at distance at least `L` from two given sites. -/
def far (n L : ℕ) (x y : ℤ) : Finset ℤ := (box n).filter fun z => L ≤ |z-x| ∧ L ≤ |z-y|

/-- The sum of the symmetrized products with a charge at distance less than `L`. -/
def merge (L : ℕ) (A D : ℤ → Obs d (n+1)) (x : ℤ) : Obs d (n+1) := ∑ z ∈ close n L x, sym (A x) (D z)

theorem split_box {L : ℕ} {x y : ℤ} (h : 2*(L:ℤ) ≤ |x-y|) {M : Type*} [AddCommMonoid M] (u : ℤ → M) :
    ∑ z ∈ box n, u z = ∑ z ∈ far n L x y, u z+(∑ z ∈ close n L x, u z+∑ z ∈ close n L y, u z) := by
  have hd : Disjoint (close n L x) (close n L y) := disjoint_left.mpr fun z h₁ h₂ => by
    have k₁ := (mem_filter.mp h₁).2
    have k₂ := (mem_filter.mp h₂).2
    have k₃ : |x-y| ≤ |z-y|+|z-x| := by
      rw [show x-y = (z-y)-(z-x) by ring]
      exact abs_sub _ _
    omega
  rw [← sum_union hd,← sum_filter_add_sum_filter_not (box n) (fun z => (L:ℤ) ≤ |z-x| ∧ (L:ℤ) ≤ |z-y|) u]
  congr 1
  refine sum_congr (ext fun z => ?_) fun _ _ => rfl
  simp only [close,mem_filter,mem_union]
  constructor
  · rintro ⟨h₁,h₂⟩
    by_cases h₃ : (L:ℤ) ≤ |z-x|
    · exact .inr ⟨h₁,not_le.mp fun h₄ => h₂ ⟨h₃,h₄⟩⟩
    · exact .inl ⟨h₁,not_le.mp h₃⟩
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact ⟨h₁,fun h₃ => absurd h₃.1 (not_le.mpr h₂)⟩
    · exact ⟨h₁,fun h₃ => absurd h₃.2 (not_le.mpr h₂)⟩

variable {A B D : ℤ → Obs d (n+1)} {l L : ℕ}

/-- The exact decomposition for one pair. The coefficient of the third charge is a constant near both members of the pair. -/
theorem third (hA : ∀ x : ℤ, Near l x (A x)) (hB : ∀ x : ℤ, Near l x (B x)) (hD : ∀ x : ℤ, Near l x (D x)) (hL : 2*l < L) {x y : ℤ} (h : 2*(L:ℤ) ≤ |x-y|) (g : ℤ → ℂ) (c : ℂ)
    (hg : ∀ z, |z-x| < L ∨ |z-y| < L → g z = c) :
    sym (A x*B y) (∑ z ∈ box n, g z•D z) = ∑ z ∈ far n L x y, g z•(A x*B y*D z)+c•(merge L A D x*B y+A x*merge L B D y) := by
  have hl : (2*l:ℝ) < L := by exact_mod_cast hL
  have ha (z : ℤ) (hz : (L:ℤ) ≤ |z-x|) : Commute (A x) (D z) := (hA x).commute_far (hD z) (by
    rw [abs_sub_comm]
    have : (L:ℝ) ≤ |(z:ℝ)-x| := by exact_mod_cast hz
    linarith)
  have hb (z : ℤ) (hz : (L:ℤ) ≤ |z-y|) : Commute (B y) (D z) := (hB y).commute_far (hD z) (by
    rw [abs_sub_comm]
    have : (L:ℝ) ≤ |(z:ℝ)-y| := by exact_mod_cast hz
    linarith)
  have hx (z : ℤ) (hz : |z-x| < L) : (L:ℤ) ≤ |z-y| := by
    have : |x-y| ≤ |z-y|+|z-x| := by
      rw [show x-y = (z-y)-(z-x) by ring]
      exact abs_sub _ _
    omega
  have hy (z : ℤ) (hz : |z-y| < L) : (L:ℤ) ≤ |z-x| := by
    have : |x-y| ≤ |z-y|+|z-x| := by
      rw [show x-y = (z-y)-(z-x) by ring]
      exact abs_sub _ _
    omega
  rw [split_box h fun z => g z•D z,map_add,map_add,map_sum,map_sum,map_sum]
  simp only [map_smul]
  congr 1
  · refine sum_congr rfl fun z hz => congrArg _ ?_
    have hz' := (mem_filter.mp hz).2
    have hc : Commute (A x*B y) (D z) := (ha z hz'.1).mul_left (hb z hz'.2)
    rw [sym_apply,← hc.eq,← two_smul ℂ,smul_smul]
    norm_num
  · rw [smul_add,merge,merge,sum_mul,mul_sum,smul_sum,smul_sum]
    congr 1
    · refine sum_congr rfl fun z hz => ?_
      have hz' := (mem_filter.mp hz).2
      rw [hg z (.inl hz'),sym_apply,sym_apply,smul_mul_assoc,add_mul,Matrix.mul_assoc,(hb z (hx z hz')).eq,Matrix.mul_assoc,Matrix.mul_assoc]
    · refine sum_congr rfl fun z hz => ?_
      have hz' := (mem_filter.mp hz).2
      rw [hg z (.inr hz'),sym_apply,sym_apply,mul_smul_comm,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,(ha z (hy z hz')).eq]

end Kpz.ThermalOrder
