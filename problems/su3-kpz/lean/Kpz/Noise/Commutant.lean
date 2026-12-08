import Kpz.Noise.Bond

/-! The commutant of the diagonal action on two sites (thm:noise-class).

A two-site operator that commutes with `A ⊗ 1 + 1 ⊗ A` for every one-site matrix `A` is a
combination of the identity and the permutation of the two sites. The manuscript quotes this
from the decomposition of `ℂ^d ⊗ ℂ^d` into the symmetric and antisymmetric squares; here it is
proved from the matrix elements of the commutators with the matrix units. -/

noncomputable section
open Matrix Finset

namespace Kpz.Noise

variable {d L : ℕ}

theorem one_vec2 (a b a' b' : Fin d) :
    (1 : Op d 2) ![a, b] ![a', b'] = if a = a' ∧ b = b' then 1 else 0 := by
  rw [Matrix.one_apply]
  simp only [vec2_eq_iff]

theorem swap_vec2 (a b a' b' : Fin d) :
    (swapOp 0 1 : Op d 2) ![a, b] ![a', b'] = if a' = b ∧ b' = a then 1 else 0 := by
  rw [swapOp_apply, vec2_comp_swap]
  simp only [vec2_eq_iff]

/-- Two pairs of colours with the same number of occurrences of every colour agree up to
order. -/
theorem pair_eq_of_count (a b a' b' : Fin d)
    (h : ∀ e : Fin d, ((if a' = e then 1 else 0) + (if b' = e then 1 else 0)
      - (if a = e then 1 else 0) - (if b = e then 1 else 0) : ℂ) = 0) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  have ha := h a
  have hb := h b
  by_cases h1 : a' = a
  · left
    refine ⟨h1, ?_⟩
    subst h1
    by_contra h5
    rw [ite_eq_right h5, ite_eq_left rfl] at hb
    norm_num at hb
  · right
    rw [ite_eq_right h1, ite_eq_left rfl] at ha
    have h3 : b' = a := by
      by_contra h3
      rw [ite_eq_right h3] at ha
      split_ifs at ha <;> norm_num at ha
    have h4 : ¬ b = a := by
      intro h4
      rw [ite_eq_left h3, ite_eq_left h4] at ha
      norm_num at ha
    refine ⟨?_, h3⟩
    by_contra h6
    rw [ite_eq_right h6, ite_eq_left rfl, h3, ite_eq_right (Ne.symm h4)] at hb
    norm_num at hb

/-- A matrix element of a two-site operator between pairs of colours that do not agree up to
order vanishes if the commutators with the diagonal matrix unit charges vanish there. -/
theorem pair_of_comm (m : Op d 2) (a b a' b' : Fin d) (hne : m ![a, b] ![a', b'] ≠ 0)
    (hz : ∀ e : Fin d,
      (m * charge 2 (unit e e) - charge 2 (unit e e) * m : Op d 2) ![a, b] ![a', b'] = 0) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  refine pair_eq_of_count a b a' b' fun e => ?_
  have h1 := hz e
  rw [comm_charge_unit_apply] at h1
  have h2 : ((if a' = e then 1 else 0) + (if b' = e then 1 else 0)
      - (if a = e then 1 else 0) - (if b = e then 1 else 0) : ℂ) * m ![a, b] ![a', b']
      = (if a' = e then m ![a, b] ![e, b'] else 0) + (if b' = e then m ![a, b] ![a', e] else 0)
        - (if a = e then m ![e, b] ![a', b'] else 0)
        - (if b = e then m ![a, e] ![a', b'] else 0) := by
    split_ifs <;> subst_vars <;> ring
  rw [h1] at h2
  exact (mul_eq_zero.1 h2).resolve_right hne

/-- **The commutant on two sites** is spanned by the identity and the permutation. -/
theorem commutant_two_site (hd : 2 ≤ d) (m : Op d 2)
    (hm : ∀ p q : Fin d, m * charge 2 (unit p q) - charge 2 (unit p q) * m = 0) :
    ∃ α β : ℂ, m = α • 1 + β • swapOp 0 1 := by
  have E : ∀ p q a b a' b' : Fin d,
      (if a' = q then m ![a, b] ![p, b'] else 0) + (if b' = q then m ![a, b] ![a', p] else 0)
        - (if a = p then m ![q, b] ![a', b'] else 0)
        - (if b = p then m ![a, q] ![a', b'] else 0) = 0 := by
    intro p q a b a' b'
    rw [← comm_charge_unit_apply, hm p q]
    rfl
  -- the relations between the matrix elements
  have R1 : ∀ p q : Fin d, p ≠ q →
      m ![p, p] ![p, p] = m ![q, p] ![p, q] + m ![p, q] ![p, q] := by
    intro p q hpq
    have := E p q p p p q
    rw [ite_eq_right hpq, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl] at this
    linear_combination this
  have R2 : ∀ p q : Fin d, p ≠ q →
      m ![p, p] ![p, p] = m ![q, p] ![q, p] + m ![p, q] ![q, p] := by
    intro p q hpq
    have := E p q p p q p
    rw [ite_eq_left rfl, ite_eq_right hpq, ite_eq_left rfl, ite_eq_left rfl] at this
    linear_combination this
  have R3 : ∀ p q : Fin d, p ≠ q →
      m ![p, q] ![p, q] + m ![p, q] ![q, p] = m ![q, q] ![q, q] := by
    intro p q hpq
    have := E p q p q q q
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hpq)] at this
    linear_combination this
  have R4 : ∀ p q : Fin d, p ≠ q →
      m ![q, p] ![p, q] + m ![q, p] ![q, p] = m ![q, q] ![q, q] := by
    intro p q hpq
    have := E p q q p q q
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hpq), ite_eq_left rfl] at this
    linear_combination this
  have hS : ∀ p q : Fin d, p ≠ q → m ![p, q] ![q, p] = m ![q, p] ![p, q] := by
    intro p q hpq
    linear_combination (1 / 2 : ℂ) * R1 p q hpq - (1 / 2 : ℂ) * R2 p q hpq
      + (1 / 2 : ℂ) * R3 p q hpq - (1 / 2 : ℂ) * R4 p q hpq
  have hγ : ∀ p q : Fin d, p ≠ q → m ![p, p] ![p, p] = m ![q, q] ![q, q] := by
    intro p q hpq
    linear_combination R1 p q hpq + R3 p q hpq - hS p q hpq
  have hT : ∀ p q e : Fin d, p ≠ e → q ≠ e → m ![p, e] ![e, p] = m ![q, e] ![e, q] := by
    intro p q e hpe hqe
    rcases eq_or_ne p q with rfl | hpq
    · rfl
    have := E p q p e e q
    rw [ite_eq_right (Ne.symm hqe), ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (Ne.symm hpe)] at this
    linear_combination this
  -- two reference colours
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  have hoz : o ≠ z := by
    intro h
    have := congrArg Fin.val h
    simp [o, z] at this
  have hβ : ∀ a b : Fin d, a ≠ b → m ![a, b] ![b, a] = m ![o, z] ![z, o] := by
    intro a b hab
    rcases eq_or_ne b z with rfl | hbz
    · exact hT a o z hab hoz
    · rw [hT a z b hab (Ne.symm hbz), hS z b (Ne.symm hbz)]
      exact hT b o z hbz hoz
  have hγ' : ∀ a : Fin d, m ![a, a] ![a, a] = m ![z, z] ![z, z] := by
    intro a
    rcases eq_or_ne a z with rfl | haz
    · rfl
    · exact hγ a z haz
  refine ⟨m ![z, z] ![z, z] - m ![o, z] ![z, o], m ![o, z] ![z, o], ?_⟩
  ext v v'
  rw [vec2_eta v, vec2_eta v']
  generalize v 0 = a
  generalize v 1 = b
  generalize v' 0 = a'
  generalize v' 1 = b'
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, one_vec2, swap_vec2, smul_eq_mul,
    smul_eq_mul]
  by_cases hA : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := hA
    rcases eq_or_ne a b with rfl | hab
    · rw [ite_eq_left ⟨rfl, rfl⟩, hγ' a]
      ring
    · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right fun h => hab h.1]
      have := R3 a b hab
      rw [hβ a b hab, hγ' b] at this
      linear_combination this
  · rw [ite_eq_right hA]
    by_cases hB : a' = b ∧ b' = a
    · obtain ⟨rfl, rfl⟩ := hB
      have hab : b' ≠ a' := fun h => hA ⟨h, h.symm⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, hβ b' a' hab]
      ring
    · rw [ite_eq_right hB]
      have : m ![a, b] ![a', b'] = 0 := by
        by_contra hne
        rcases pair_of_comm m a b a' b' hne (fun e => by rw [hm e e]; rfl) with h | h
        · exact hA ⟨h.1.symm, h.2.symm⟩
        · exact hB h
      rw [this]
      ring

end Kpz.Noise
