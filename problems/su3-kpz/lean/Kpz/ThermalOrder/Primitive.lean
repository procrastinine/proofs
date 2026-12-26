import Kpz.ThermalOrder.Fields

/-!
# The time derivative of an ordered pair times a third charge

Take an ordered pair with a cutoff in its separation and multiply it by a third charge near the pair. When the pair is conserved after a local correction, partial summation leaves only products in which
one of the two cutoffs has been differentiated.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState

variable {d n w : ℕ} [NeZero d]

/-- Half of the anticommutator, as a bilinear map. -/
def sym : Obs d w →ₗ[ℂ] Obs d w →ₗ[ℂ] Obs d w := (1/2:ℂ)•(LinearMap.mul ℂ (Obs d w)+(LinearMap.mul ℂ (Obs d w)).flip)

omit [NeZero d] in
theorem sym_apply (X Y : Obs d w) : sym X Y = (1/2:ℂ)•(X*Y+Y*X) := rfl

theorem dot_sym (H X Y : Obs d w) : dot H (sym X Y) = sym (dot H X) Y+sym X (dot H Y) := by
  rw [sym_apply,map_smul,map_add,dot_mul,dot_mul,sym_apply,sym_apply,← smul_add]
  refine congrArg _ ?_
  abel

/-- A function on the positive integers extended by zero. -/
def positive (f : ℤ → ℂ) (r : ℤ) : ℂ := if 1 ≤ r then f r else 0

/-- The decrease of a function at the nonnegative integers. -/
def drop (f : ℤ → ℂ) (r : ℤ) : ℂ := if 0 ≤ r then f r-f (r+1) else 0

theorem positive_step {f : ℤ → ℂ} (h₀ : f 0 = 1) (h₁ : f 1 = 1) (r : ℤ) : positive f (r+1)-positive f r = -drop f r+if r = 0 then 1 else 0 := by
  unfold positive drop
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    ring
  · simp [h₀,h₁]
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    ring

/-- A sum over the second position of a pair. -/
def row (a : ℤ → ℂ) (A B : ℤ → Obs d (n+1)) (x : ℤ) : Obs d (n+1) := ∑ y ∈ box n, a (y-x)•(A x*B y)

/-- The third factor, a sum of a charge with a cutoff around a given position. -/
def around (g : ℤ → ℂ) (D : ℤ → Obs d (n+1)) (x : ℤ) : Obs d (n+1) := ∑ z ∈ box n, g (z-x)•D z

/-- Operators that vanish outside the open chain. -/
def Inside (n : ℕ) (A : ℤ → Obs d (n+1)) : Prop := ∀ x : ℤ, ¬(0 ≤ x ∧ x ≤ n) → A x = 0

omit [NeZero d] in
theorem Inside.of_ne {A : ℤ → Obs d (n+1)} (h : Inside n A) {x : ℤ} (hx : A x ≠ 0) : 0 ≤ x ∧ x ≤ n := by
  by_contra hc
  exact hx (h x hc)

variable {H₀ H : Obs d (n+1)} {D j D' j' : ℤ → Obs d (n+1)} {f g : ℤ → ℂ}

omit [NeZero d] in
theorem around_dot (hj : Inside n j) (hd : ∀ x, dot H (D x) = j (x-1)-j x) (g : ℤ → ℂ) (x : ℤ) :
    dot H (around g D x) = -around (fun s => g s-g (s+1)) j x := by
  have h := sum_shift (fun z => g (z+1-x)•j z) fun z hz => hj.of_ne (right_ne_zero_of_smul hz)
  unfold around
  simp only [map_sum,map_smul,hd,smul_sub,sum_sub_distrib,sub_smul]
  rw [neg_sub]
  congr 1
  convert h using 2 with z _ z _
  · congr 2
    ring
  · congr 2
    ring

omit [NeZero d] in
theorem around_shift (hD : Inside n D) (g : ℤ → ℂ) (x : ℤ) : around g D x-around g D (x-1) = around (fun s => g s-g (s+1)) D x := by
  unfold around
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← sub_smul]
  congr 3
  ring

/-- The time derivative of an ordered pair with a cutoff. -/
theorem row_dot (hj' : Inside n j') (hd : ∀ x, dot H (D x) = j (x-1)-j x) (hd' : ∀ x, dot H (D' x) = j' (x-1)-j' x) (h₀ : f 0 = 1) (h₁ : f 1 = 1) {x : ℤ} (hx : 0 ≤ x ∧ x ≤ n) :
    dot H (row (positive f) D D' x) = row (positive f) (fun x => j (x-1)) D' x-row (positive f) (fun x => j (x-1)) D' (x+1)+
      (row (fun r => drop f (r-1)) j D' x-row (drop f) D j' x)+(D x*j' x-j x*D' (x+1)) := by
  have e₁ : D x*j' x = ∑ y ∈ box n, (if y-x = 0 then (1:ℂ) else 0)•(D x*j' y) := by
    rw [sum_eq_single (s:=box n) x (fun y _ hy => by rw [ite_eq_right (by omega),zero_smul]) fun h => (h (mem_Icc.mpr ⟨by omega,by omega⟩)).elim,sub_self,ite_eq_left rfl,one_smul]
  have e₂ : j x*D' (x+1) = ∑ y ∈ box n, (if y-x-1 = 0 then (1:ℂ) else 0)•(j x*D' y) := by
    rw [sum_eq_single (s:=box n) (x+1) (fun y _ hy => by rw [ite_eq_right (by omega),zero_smul]) fun h => (h (mem_Icc.mpr ⟨by omega,by omega⟩)).elim,ite_eq_left (by ring),one_smul]
  have h := sum_shift (fun y => positive f (y+1-x)•(D x*j' y)) fun y hy => hj'.of_ne (right_ne_zero_of_mul (right_ne_zero_of_smul hy))
  have h' : ∑ y ∈ box n, positive f (y-x)•(D x*j' (y-1)) = ∑ y ∈ box n, positive f (y-x+1)•(D x*j' y) := by
    convert h using 2 with y _ y _
    · congr 2
      ring
    · congr 2
      ring
  rw [e₁,e₂]
  unfold row
  simp only [map_sum,map_smul,dot_mul,hd,hd',Matrix.sub_mul,Matrix.mul_sub,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib]
  rw [h',add_sub_cancel_right]
  have k₁ (y : ℤ) : positive f (y-x+1)•(D x*j' y) = positive f (y-x)•(D x*j' y)-drop f (y-x)•(D x*j' y)+(if y-x = 0 then (1:ℂ) else 0)•(D x*j' y) := by
    rw [← sub_smul,← add_smul]
    congr 1
    linear_combination positive_step h₀ h₁ (y-x)
  have k₂ (y : ℤ) : positive f (y-x)•(j x*D' y) = positive f (y-(x+1))•(j x*D' y)-drop f (y-x-1)•(j x*D' y)+(if y-x-1 = 0 then (1:ℂ) else 0)•(j x*D' y) := by
    rw [← sub_smul,← add_smul]
    congr 1
    have := positive_step h₀ h₁ (y-x-1)
    rw [sub_add_cancel] at this
    rw [show y-(x+1) = y-x-1 by ring]
    linear_combination this
  rw [sum_congr rfl fun y _ => k₁ y,sum_congr rfl fun y _ => k₂ y]
  simp only [sum_add_distrib,sum_sub_distrib]
  abel

/-- The product rule for a weighted sum of symmetrized products, after moving a difference of the first factor to the second. -/
theorem product_dot {F : ℤ → ℂ} (hF : ∀ x, F x ≠ 0 → 1 ≤ x ∧ x+1 ≤ n) (P V T G G' : ℤ → Obs d (n+1)) (hP : ∀ x, F x ≠ 0 → dot H (P x) = V x-V (x+1)+T x)
    (hG : ∀ x, F x ≠ 0 → dot H (G x) = -G' x) :
    dot H (∑ x ∈ box n, F x•sym (P x) (G x)) = ∑ x ∈ box n, F x•sym (T x) (G x)+∑ x ∈ box n, F x•sym (V x) (G x-G (x-1))-
      ∑ x ∈ box n, F x•sym (P x) (G' x)+∑ x ∈ box n, (F x-F (x-1))•sym (V x) (G (x-1)) := by
  have h := sum_shift (n:=n) (fun x => F x•sym (V (x+1)) (G x)) fun x hx => by
    have := hF x (left_ne_zero_of_smul hx)
    exact ⟨by omega,by omega⟩
  simp only [sub_add_cancel] at h
  have k (x : ℤ) : dot H (F x•sym (P x) (G x)) = F x•sym (T x) (G x)+(F x•sym (V x) (G x)-F x•sym (V (x+1)) (G x))-F x•sym (P x) (G' x) := by
    by_cases hx : F x = 0
    · simp [hx]
    · rw [map_smul,dot_sym,hP x hx,hG x hx,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,map_neg,smul_add,smul_add,smul_sub,smul_neg]
      abel
  rw [map_sum,sum_congr rfl fun x _ => k x]
  simp only [sum_add_distrib,sum_sub_distrib,sub_smul,map_sub,smul_sub]
  rw [← h]
  abel

end Kpz.ThermalOrder
