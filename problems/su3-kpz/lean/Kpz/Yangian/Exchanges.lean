import Kpz.Yangian.Ordering

/-!
# The two ways to reverse three sites

For a given spin direction, `S` is total spin, `P` the rapidity-weighted
spin, `X` the contribution of an adjacent pair and `F` the sum of the
contributions involving the remaining site. The following identities
keep track of the changing signs in the two possible reversals.
-/

noncomputable section

open Matrix Kpz.LaxFamily

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

structure Step (M S P X F : Mat ρ) : Prop where
  total : Commute M S
  here : M * (P + X) = (P - X) * M
  other : Commute M F

variable {S P X Y Z L R T F : Mat ρ}

lemma Step.plus (h : Step L S P X F) :
    L * (P + X + F) = (P - X + F) * L := by
  rw [mul_add, h.here, h.other.eq, add_mul]

omit [DecidableEq ρ] in
lemma Step.minus (h : Step L S P X F) :
    L * (P + X - F) = (P - X - F) * L := by
  rw [mul_sub, h.here, h.other.eq, sub_mul (P-X)]

/-- First exchange sites 2 and 3, then 1 and 3, then 1 and 2. -/
lemma reverse_left (h₁₂ : Step L S P X (Y+Z)) (h₁₃ : Step R S P Y (X-Z))
    (h₂₃ : Step T S P Z (X+Y)) :
    (L * R * T) * (P + (X+Y+Z)) = (P - (X+Y+Z)) * (L * R * T) := by
  rw [mul_assoc, show P+(X+Y+Z) = P+Z+(X+Y) by abel, h₂₃.plus,
    show P-Z+(X+Y) = P+Y+(X-Z) by abel, ← mul_assoc (L*R), mul_assoc L R,
    h₁₃.plus, show P-Y+(X-Z) = P+X-(Y+Z) by abel,
    ← mul_assoc L, h₁₂.minus, show P-X-(Y+Z) = P-(X+Y+Z) by abel,
    mul_assoc, mul_assoc, mul_assoc]

/-- The reverse sequence of exchanges has the same intertwining property. -/
lemma reverse_right (h₁₂ : Step L S P X (Y+Z)) (h₁₃ : Step R S P Y (X-Z))
    (h₂₃ : Step T S P Z (X+Y)) :
    (T * R * L) * (P + (X+Y+Z)) = (P - (X+Y+Z)) * (T * R * L) := by
  rw [mul_assoc, show P+(X+Y+Z) = P+X+(Y+Z) by abel, h₁₂.plus,
    show P-X+(Y+Z) = P+Y-(X-Z) by abel, ← mul_assoc (T*R), mul_assoc T R,
    h₁₃.minus, show P-Y-(X-Z) = P+Z-(X+Y) by abel,
    ← mul_assoc T, h₂₃.minus, show P-Z-(X+Y) = P-(X+Y+Z) by abel,
    mul_assoc, mul_assoc, mul_assoc]

theorem reverse_difference (h₁₂ : Step L S P X (Y+Z)) (h₁₃ : Step R S P Y (X-Z))
    (h₂₃ : Step T S P Z (X+Y)) :
    adM S (L*R*T - T*R*L) = 0 ∧
    (L*R*T - T*R*L) * (P + (X+Y+Z)) = (P - (X+Y+Z)) * (L*R*T - T*R*L) := by
  have hl := (h₁₂.total.mul_left h₁₃.total).mul_left h₂₃.total
  have hr := (h₂₃.total.mul_left h₁₃.total).mul_left h₁₂.total
  exact ⟨ad_eq_zero (hl.sub_left hr).symm.eq, by
    rw [sub_mul, reverse_left h₁₂ h₁₃ h₂₃, reverse_right h₁₂ h₁₃ h₂₃, mul_sub]⟩

/-- Lift the two-spin relation to three spins. The spectator commutes
with the embedded gate. -/
theorem GateAt.lift {A : Rep G ι} {B : Rep G κ} {M : PairM ι κ} {u v : ℝ}
    (h : GateAt A B (u-v) M) (φ : PairM ι κ →ₐ[ℂ] Mat ρ)
    {U V W : Fin N → Mat ρ} (hL : ∀ b, φ (siteL A b) = U b)
    (hR : ∀ b, φ (siteR B b) = V b) (hW : ∀ b, Commute (φ M) (W b))
    (w : ℝ) (a : Fin N) :
    Step (φ M) (U a + V a + W a) ((u : ℂ) • U a + (v : ℂ) • V a + (w : ℂ) • W a)
      (twist G U V a) (twist G U W a + twist G V W a) := by
  have hp (b : Fin N) : Commute (φ M) (U b + V b) := by
    change φ M * _ = _ * φ M
    simpa only [map_mul, map_add, hL, hR] using congrArg φ (h.total b).eq
  refine ⟨(hp a).add_right (hW a), ?_, commute_twist_sum hp hW a⟩
  have he := congrArg φ (h.exchange a)
  simp only [map_mul, map_add, map_sub, map_smul, twist_map, hL, hR] at he
  rw [add_right_comm]
  rw [mul_add, he, mul_smul_comm, (hW a).eq, ← smul_mul_assoc,
    ← add_mul]
  congr 1
  abel

end Kpz.Yangian
