import Kpz.ThermalOrder.Grid

/-!
# Triples of integers in a tube

The kernels in the three-point sums are supported where the first point is in an interval, all points are close to each other, and two of the points are even closer. This file counts the points of a grid in such a set.
-/

namespace Kpz.ThermalOrder
open Finset

/-- Triples with the first point in an interval of length `a`, distances at most `R`, and one distance at most `e`. -/
def Region (x₀ : ℤ) (a e R : ℕ) (p : Fin 3 → ℤ) : Prop := (x₀ ≤ p 0 ∧ p 0 ≤ x₀+a) ∧ |p 1-p 0| ≤ R ∧ |p 2-p 0| ≤ R ∧ (|p 1-p 0| ≤ e ∨ |p 2-p 0| ≤ e ∨ |p 2-p 1| ≤ e)

variable {x₀ : ℤ} {a e R ρ : ℕ} {p q : Fin 3 → ℤ}

theorem Region.move (h : Region x₀ a e R p) (hq : ∀ s, |q s-p s| ≤ ρ) : Region (x₀-ρ) (a+2*ρ) (e+2*ρ) (R+2*ρ) q := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := h
  have k (s : Fin 3) := abs_le.mp (hq s)
  have k₀ := k 0
  have k₁ := k 1
  have k₂ := k 2
  rw [abs_le] at h₃ h₄
  refine ⟨⟨by omega,by push_cast; omega⟩,abs_le.mpr ⟨by push_cast; omega,by push_cast; omega⟩,abs_le.mpr ⟨by push_cast; omega,by push_cast; omega⟩,?_⟩
  rcases h₅ with h | h | h
  · exact .inl (abs_le.mpr (by have := abs_le.mp h; push_cast; constructor <;> omega))
  · exact .inr (.inl (abs_le.mpr (by have := abs_le.mp h; push_cast; constructor <;> omega)))
  · exact .inr (.inr (abs_le.mpr (by have := abs_le.mp h; push_cast; constructor <;> omega)))

/-- Multiples of `ρ` in an interval. -/
theorem multiples (hρ : 0 < ρ) (u : ℤ) (v : ℕ) : ∃ s : Finset ℤ, (∀ c : ℤ, u ≤ ρ*c → ρ*c ≤ u+v → c ∈ s) ∧ s.card*ρ ≤ v+ρ := by
  have hρ' : (0:ℤ) < ρ := by omega
  refine ⟨Icc (-((-u)/ρ)) ((u+v)/ρ),fun c h₁ h₂ => mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · have : -c ≤ -u/ρ := by rw [Int.le_ediv_iff_mul_le hρ']; linarith
    omega
  · rw [Int.le_ediv_iff_mul_le hρ']
    linarith
  · rw [Int.card_Icc]
    have h₁ := Int.ediv_mul_le (u+v) hρ'.ne'
    have h₂ := Int.ediv_mul_le (-u) hρ'.ne'
    rcases le_or_gt ((u+v)/ρ+1- -(-u/ρ)) 0 with h | h
    · rw [Int.toNat_of_nonpos h]
      omega
    · zify
      rw [Int.toNat_of_nonneg h.le]
      linarith

theorem card_three (s₀ s₁ s₂ : Finset ℤ) (φ : ℤ × ℤ × ℤ → Fin 3 → ℤ) {A B D : ℕ} (h₀ : s₀.card*ρ ≤ A) (h₁ : s₁.card*ρ ≤ B) (h₂ : s₂.card*ρ ≤ D) : ((s₀ ×ˢ (s₁ ×ˢ s₂)).image φ).card*ρ^3 ≤ A*B*D := by
  refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
  rw [card_product,card_product]
  calc _ = s₀.card*ρ*(s₁.card*ρ)*(s₂.card*ρ) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₀ h₁) h₂

/-- The number of grid points in a tube. -/
theorem region_card (hρ : 0 < ρ) (ha : ρ ≤ a) (he : ρ ≤ e) (heR : e ≤ R) (x₀ : ℤ) : ∃ T : Finset (Fin 3 → ℤ), (∀ c : Fin 3 → ℤ, Region x₀ a e R (fun s => ρ*c s) → c ∈ T) ∧ T.card*ρ^3 ≤ 54*(a*e*R) := by
  classical
  obtain ⟨s,hs,hs'⟩ := multiples hρ x₀ a
  obtain ⟨u,hu,hu'⟩ := multiples hρ (-e) (2*e)
  obtain ⟨v,hv,hv'⟩ := multiples hρ (-R) (2*R)
  have mu {c : ℤ} (h : |ρ*c| ≤ e) : c ∈ u := hu c (by have := abs_le.mp h; omega) (by have := abs_le.mp h; push_cast; omega)
  have mv {c : ℤ} (h : |ρ*c| ≤ R) : c ∈ v := hv c (by have := abs_le.mp h; omega) (by have := abs_le.mp h; push_cast; omega)
  let φ : ℤ × ℤ × ℤ → Fin 3 → ℤ := fun q => ![q.1,q.1+q.2.1,q.1+q.2.2]
  let ψ : ℤ × ℤ × ℤ → Fin 3 → ℤ := fun q => ![q.1,q.1+q.2.1,q.1+q.2.1+q.2.2]
  have b₀ : s.card*ρ ≤ 2*a := by omega
  have b₁ : u.card*ρ ≤ 3*e := by omega
  have b₂ : v.card*ρ ≤ 3*R := by omega
  refine ⟨(s ×ˢ (u ×ˢ v)).image φ ∪ ((s ×ˢ (v ×ˢ u)).image φ ∪ (s ×ˢ (v ×ˢ u)).image ψ),fun c hc => ?_,?_⟩
  · obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := hc
    have m₀ := hs (c 0) h₁ h₂
    have m₁ : c 1-c 0 ∈ v := mv (by rw [mul_sub]; exact h₃)
    have m₂ : c 2-c 0 ∈ v := mv (by rw [mul_sub]; exact h₄)
    rcases h₅ with h | h | h
    · refine mem_union_left _ (mem_image.mpr ⟨(c 0,c 1-c 0,c 2-c 0),mem_product.mpr ⟨m₀,mem_product.mpr ⟨mu (by rw [mul_sub]; exact h),m₂⟩⟩,?_⟩)
      ext i; fin_cases i <;> simp [φ]
    · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(c 0,c 1-c 0,c 2-c 0),mem_product.mpr ⟨m₀,mem_product.mpr ⟨m₁,mu (by rw [mul_sub]; exact h)⟩⟩,?_⟩))
      ext i; fin_cases i <;> simp [φ]
    · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(c 0,c 1-c 0,c 2-c 1),mem_product.mpr ⟨m₀,mem_product.mpr ⟨m₁,mu (by rw [mul_sub]; exact h)⟩⟩,?_⟩))
      ext i; fin_cases i <;> simp [ψ]
  · have k₁ := card_three s u v φ b₀ b₁ b₂
    have k₂ := card_three s v u φ b₀ b₂ b₁
    have k₃ := card_three s v u ψ b₀ b₂ b₁
    have k₄ := Nat.mul_le_mul_right (ρ^3) ((card_union_le ((s ×ˢ (u ×ˢ v)).image φ) ((s ×ˢ (v ×ˢ u)).image φ ∪ (s ×ˢ (v ×ˢ u)).image ψ)).trans (Nat.add_le_add_left (card_union_le _ _) _))
    refine k₄.trans ?_
    rw [Nat.add_mul,Nat.add_mul]
    calc _ ≤ 2*a*(3*e)*(3*R)+(2*a*(3*R)*(3*e)+2*a*(3*R)*(3*e)) := Nat.add_le_add k₁ (Nat.add_le_add k₂ k₃)
      _ = _ := by ring

end Kpz.ThermalOrder
