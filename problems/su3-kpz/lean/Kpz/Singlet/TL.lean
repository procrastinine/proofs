import Kpz.Singlet.Defs
import Mathlib

/-! The Temperley--Lieb generators on the chain (lem:TL).

In the alternating basis of lem:alternating the bond term is `e = Σ_{a,b} |aa⟩⟨bb|`. This file
defines it for any pair of distinct sites (`tl i j`), computes its action on rows and columns of a
matrix, and proves the Temperley--Lieb relations `e² = d e`, `e_x e_{x±1} e_x = e_x` and the
commutation of generators on disjoint bonds. -/

noncomputable section
open Matrix

namespace Kpz.Singlet

variable {d L : ℕ}

/-- Operators on the chain of `L` sites. -/
abbrev Op (d L : ℕ) := Matrix (Config d L) (Config d L) ℂ

/-- Two configurations agree away from the sites `i` and `j`. -/
def AgreeOff (w w' : Config d L) (i j : Fin L) : Prop := ∀ k, k ≠ i → k ≠ j → w k = w' k

instance (w w' : Config d L) (i j : Fin L) : Decidable (AgreeOff w w' i j) := by
  unfold AgreeOff; infer_instance

theorem AgreeOff.symm {w w' : Config d L} {i j : Fin L} (h : AgreeOff w w' i j) :
    AgreeOff w' w i j := fun k hi hj => (h k hi hj).symm

/-- The Temperley--Lieb generator `e = Σ_{a,b} |aa⟩⟨bb|` on the sites `i`, `j` (lem:alternating). -/
def tl (i j : Fin L) : Op d L :=
  fun w w' => if w i = w j ∧ w' i = w' j ∧ AgreeOff w w' i j then 1 else 0

theorem tl_apply (i j : Fin L) (w w' : Config d L) :
    tl i j w w' = if w i = w j ∧ w' i = w' j ∧ AgreeOff w w' i j then 1 else 0 := rfl

/-- The generator is the bond term of `Kpz.Singlet.singletBond` for `J = 1`. -/
theorem tl_eq_singletBond (i j : Fin L) : (tl i j : Op d L) = singletBond 1 i j := by
  ext w w'
  simp only [tl, singletBond, conjTranspose_one, Matrix.one_apply, AgreeOff]
  by_cases h1 : w i = w j <;> by_cases h2 : w' i = w' j <;>
    by_cases h3 : ∀ k, k ≠ i → k ≠ j → w k = w' k <;> simp [h1, h2, h3]

theorem tl_symm (i j : Fin L) (w w' : Config d L) : tl i j w w' = tl i j w' w := by
  simp only [tl]
  refine if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ rfl rfl

theorem tl_transpose (i j : Fin L) : (tl i j : Op d L)ᵀ = tl i j := by
  ext w w'; exact tl_symm i j w' w

theorem tl_conjTranspose (i j : Fin L) : (tl i j : Op d L)ᴴ = tl i j := by
  ext w w'
  rw [conjTranspose_apply, tl_symm, tl_apply]
  split_ifs <;> simp

theorem tl_ne_zero {i j : Fin L} {w w' : Config d L} (h : tl i j w w' ≠ 0) :
    w i = w j ∧ w' i = w' j ∧ AgreeOff w w' i j := by
  by_contra h'
  exact h (by rw [tl_apply, ite_eq_right h'])

/-- The configuration `w` with the letter `b` written at both sites `i` and `j`. -/
def setPair (w : Config d L) (i j : Fin L) (b : Fin d) : Config d L :=
  Function.update (Function.update w i b) j b

theorem setPair_left {i j : Fin L} (hij : i ≠ j) (w : Config d L) (b : Fin d) :
    setPair w i j b i = b := by simp [setPair, hij]

@[simp] theorem setPair_right (i j : Fin L) (w : Config d L) (b : Fin d) :
    setPair w i j b j = b := by simp [setPair]

theorem setPair_of_ne {i j k : Fin L} (hi : k ≠ i) (hj : k ≠ j) (w : Config d L) (b : Fin d) :
    setPair w i j b k = w k := by simp [setPair, hi, hj]

theorem agreeOff_setPair {i j : Fin L} (w : Config d L) (b : Fin d) :
    AgreeOff (setPair w i j b) w i j := fun _ hi hj => setPair_of_ne hi hj w b

theorem tl_apply_eq_sum {i j : Fin L} (hij : i ≠ j) (w v : Config d L) :
    tl i j w v = if w i = w j then ∑ b : Fin d, if v = setPair w i j b then (1 : ℂ) else 0
      else 0 := by
  rw [tl_apply]
  by_cases h1 : w i = w j
  · rw [ite_eq_left h1]
    by_cases h2 : v i = v j ∧ AgreeOff w v i j
    · rw [ite_eq_left ⟨h1, h2⟩, Finset.sum_eq_single (v i)]
      · rw [ite_eq_left]
        funext k
        by_cases hkj : k = j
        · subst hkj; rw [setPair_right]; exact h2.1.symm
        · by_cases hki : k = i
          · subst hki; rw [setPair_left hij]
          · rw [setPair_of_ne hki hkj]; exact (h2.2 k hki hkj).symm
      · intro b _ hb
        rw [ite_eq_right]
        intro h
        apply hb
        rw [h, setPair_left hij]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (fun h => h2 h.2)]
      symm
      apply Finset.sum_eq_zero
      intro b _
      rw [ite_eq_right]
      intro h
      apply h2
      subst h
      exact ⟨by rw [setPair_left hij, setPair_right], fun k hi hj => (setPair_of_ne hi hj w b).symm⟩
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

/-- Action of a generator on the rows of a matrix: lem:path-action in matrix form. -/
theorem tl_mul_apply {i j : Fin L} (hij : i ≠ j) (A : Op d L) (w w' : Config d L) :
    (tl i j * A : Op d L) w w' = if w i = w j then ∑ b : Fin d, A (setPair w i j b) w' else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [tl_apply_eq_sum hij]
  by_cases h1 : w i = w j
  · simp only [ite_eq_left h1, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  · simp [ite_eq_right h1]

/-- Action of a generator on the columns of a matrix. -/
theorem mul_tl_apply {i j : Fin L} (hij : i ≠ j) (A : Op d L) (w w' : Config d L) :
    (A * tl i j : Op d L) w w' = if w' i = w' j then ∑ b : Fin d, A w (setPair w' i j b) else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [tl_symm i j _ w', tl_apply_eq_sum hij]
  by_cases h1 : w' i = w' j
  · simp only [ite_eq_left h1, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp
  · simp [ite_eq_right h1]

theorem tl_setPair_left {i j : Fin L} (hij : i ≠ j) (w w' : Config d L) (b : Fin d) :
    tl i j (setPair w i j b) w' = if w' i = w' j ∧ AgreeOff w w' i j then 1 else 0 := by
  rw [tl_apply]
  refine if_congr ⟨fun h => ⟨h.2.1, fun k hi hj => ?_⟩, fun h => ⟨?_, h.1, fun k hi hj => ?_⟩⟩
    rfl rfl
  · rw [← h.2.2 k hi hj, setPair_of_ne hi hj]
  · rw [setPair_left hij, setPair_right]
  · rw [setPair_of_ne hi hj]; exact h.2 k hi hj

/-- lem:TL: `e² = d e`. -/
theorem tl_mul_self {i j : Fin L} (hij : i ≠ j) : (tl i j : Op d L) * tl i j = (d : ℂ) • tl i j := by
  ext w w'
  rw [tl_mul_apply hij, Matrix.smul_apply, smul_eq_mul, tl_apply]
  simp_rw [tl_setPair_left hij]
  by_cases h1 : w i = w j
  · by_cases h2 : w' i = w' j ∧ AgreeOff w w' i j
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- lem:TL: `e_x e_{x±1} e_x = e_x`, for any three distinct sites. -/
theorem tl_mul_tl_mul_tl {i j k : Fin L} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (tl i j : Op d L) * tl j k * tl i j = tl i j := by
  ext w w'
  rw [Matrix.mul_assoc, tl_mul_apply hij]
  simp_rw [tl_mul_apply hjk, setPair_right, setPair_of_ne hik.symm hjk.symm]
  by_cases h1 : w i = w j
  · rw [ite_eq_left h1, Finset.sum_eq_single (w k)]
    · rw [ite_eq_left rfl, Finset.sum_eq_single (w k)]
      · rw [tl_apply, tl_apply]
        refine if_congr ⟨fun h => ⟨h1, h.2.1, fun l hi hj => ?_⟩,
          fun h => ⟨?_, h.2.1, fun l hi hj => ?_⟩⟩ rfl rfl
        · rw [← h.2.2 l hi hj]
          by_cases hlk : l = k
          · subst hlk; rw [setPair_right]
          · rw [setPair_of_ne hj hlk, setPair_of_ne hi hj]
        · rw [setPair_of_ne hij hik, setPair_left hij, setPair_left hjk]
        · rw [← h.2.2 l hi hj]
          by_cases hlk : l = k
          · subst hlk; rw [setPair_right]
          · rw [setPair_of_ne hj hlk, setPair_of_ne hi hj]
      · intro c _ hc
        rw [tl_apply, ite_eq_right]
        intro h
        apply hc
        have := h.1
        rw [setPair_of_ne hij hik, setPair_left hij, setPair_left hjk] at this
        exact this.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [ite_eq_right hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right h1, tl_apply, ite_eq_right (fun h => h1 h.1)]

/-- The product of two generators on disjoint pairs of sites. -/
theorem tl_mul_tl_disjoint {i j k l : Fin L} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (w w' : Config d L) :
    ((tl i j : Op d L) * (tl k l : Op d L) : Op d L) w w' =
      if w i = w j ∧ w k = w l ∧ w' i = w' j ∧ w' k = w' l ∧
        ∀ m, m ≠ i → m ≠ j → m ≠ k → m ≠ l → w m = w' m then 1 else 0 := by
  rw [tl_mul_apply hij]
  by_cases h1 : w i = w j
  · rw [ite_eq_left h1]
    by_cases h2 : w' i = w' j
    · rw [Finset.sum_eq_single (w' i)]
      · rw [tl_apply]
        refine if_congr ⟨fun h => ⟨h1, ?_, h2, h.2.1, fun m hi hj hk hl => ?_⟩,
          fun h => ⟨?_, h.2.2.2.1, fun m hk hl => ?_⟩⟩ rfl rfl
        · have := h.1
          rwa [setPair_of_ne hik.symm hjk.symm, setPair_of_ne hil.symm hjl.symm] at this
        · rw [← h.2.2 m hk hl, setPair_of_ne hi hj]
        · rw [setPair_of_ne hik.symm hjk.symm, setPair_of_ne hil.symm hjl.symm]; exact h.2.1
        · by_cases hmj : m = j
          · subst hmj; rw [setPair_right]; exact h2
          · by_cases hmi : m = i
            · subst hmi; rw [setPair_left hij]
            · rw [setPair_of_ne hmi hmj]; exact h.2.2.2.2 m hmi hmj hk hl
      · intro b _ hb
        rw [tl_apply, ite_eq_right]
        intro h
        apply hb
        have := h.2.2 i hik hil
        rwa [setPair_left hij] at this
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (fun h => h2 h.2.2.1)]
      apply Finset.sum_eq_zero
      intro b _
      rw [tl_apply, ite_eq_right]
      intro h
      apply h2
      rw [← h.2.2 i hik hil, ← h.2.2 j hjk hjl, setPair_left hij, setPair_right]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

/-- lem:TL: generators on disjoint bonds commute. -/
theorem tl_commute_tl {i j k l : Fin L} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) : Commute (tl i j : Op d L) (tl k l) := by
  ext w w'
  rw [tl_mul_tl_disjoint hij hik hil hjk hjl, tl_mul_tl_disjoint hkl hik.symm hjk.symm hil.symm
    hjl.symm]
  refine if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun m hk hl hi hj =>
    h.2.2.2.2 m hi hj hk hl⟩, fun h => ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun m hi hj hk hl =>
    h.2.2.2.2 m hk hl hi hj⟩⟩ rfl rfl

/-- A generator commutes with a diagonal operator whose value is the same on any two
configurations that the generator connects. -/
theorem tl_commute_diagonal (i j : Fin L) (g : Config d L → ℂ)
    (hg : ∀ w w' : Config d L, w i = w j → w' i = w' j → AgreeOff w w' i j → g w = g w') :
    Commute (tl i j : Op d L) (diagonal g) := by
  ext w w'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : tl i j w w' = 0
  · rw [h, zero_mul, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := tl_ne_zero h
    rw [hg w w' h1 h2 h3, mul_comm]

/-- The diagonal of a generator. -/
theorem tl_apply_self (i j : Fin L) (w : Config d L) :
    (tl i j : Op d L) w w = if w i = w j then 1 else 0 := by
  rw [tl_apply]
  exact if_congr ⟨fun h => h.1, fun h => ⟨h, h, fun _ _ _ => rfl⟩⟩ rfl rfl

end Kpz.Singlet
