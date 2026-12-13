module

public import Quench.Fields.Lowering

/-!
# The magnetic singular vector

The Virasoro commutator determines the action of L₁ and L₂ on the
ordered descendants. Linear independence through level five lets us
read off every coefficient of their images. At level six a nontrivial
dependence fixes the central charge and the null relation.
-/

@[expose] public section
noncomputable section

namespace Quench.Virasoro.Primary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {c : ℝ}
    {M : Modes V c} (v : Primary M (1/15))

theorem free0 (x1 : ℂ) (h : x1 • v.v = 0) : x1 = 0 :=
  (smul_eq_zero.mp h).resolve_right v.nonzero

theorem free1 (x1 : ℂ) (h : x1 • M.L (-1) v.v = 0) : x1 = 0 := by
  have hh := congrArg (M.L 1) h
  simp only [map_smul, Modes.swap1_n1, one, map_zero, weight, zero_add] at hh
  have h0 := v.free0 (x1 * (2 * (1/15))) (by rw [← hh]; module)
  exact (mul_eq_zero.mp h0).resolve_right (by norm_num)

theorem free2 (hc : 4/5 ≤ c) (x1 x2 : ℂ)
    (h : x1 • M.L (-2) v.v +
        x2 • M.L (-1) (M.L (-1) v.v) = 0) :
    x1 = 0 ∧ x2 = 0 := by
  have ha : 0 < 255*c - 134 := by linarith
  have hn : 255*(c:ℂ) - 134 ≠ 0 := by
    exact_mod_cast ha.ne'
  have eq1 := congrArg (M.L 1) h
  simp only [map_smul, map_add, map_zero, one, weight, Modes.swap0_n1,
      Modes.swap1_n1, Modes.swap1_n2] at eq1
  obtain r1_0 := v.free1
    (3 * x1 + 34/15 * x2) (by rw [← eq1]; module)
  have eq2 := congrArg (M.L 2) h
  simp only [map_smul, map_add, map_zero, one, two, weight, Modes.swap1_n1,
      Modes.swap2_n1, Modes.swap2_n2] at eq2
  obtain r2_0 := v.free0
    (((c:ℂ)/2 + 4/15) * x1 + 2/5 * x2) (by rw [← eq2]; module)
  exact Lowering.solve2 _ hn x1 x2
    r1_0 r2_0

theorem free3 (hc : 4/5 ≤ c) (x1 x2 x3 : ℂ)
    (h : x1 • M.L (-3) v.v +
        x2 • M.L (-2) (M.L (-1) v.v) +
        x3 • M.L (-1) (M.L (-1) (M.L (-1) v.v)) = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  have ha : 0 < 20*c + 29 := by linarith
  have hn : 20*(c:ℂ) + 29 ≠ 0 := by
    exact_mod_cast ha.ne'
  have eq1 := congrArg (M.L 1) h
  simp only [map_smul, map_add, map_zero, one, weight, Modes.swap0_n1,
      Modes.swap1_n1, Modes.swap1_n2, Modes.swap1_n3] at eq1
  obtain ⟨r1_0, r1_1⟩ := v.free2 hc
    (4 * x1 + 2/15 * x2)
    (3 * x2 + 32/5 * x3) (by rw [← eq1]; module)
  have eq2 := congrArg (M.L 2) h
  simp only [map_smul, map_add, map_zero, one, two, weight, Modes.swap0_n1,
      Modes.swap1_n1, Modes.swap2_n1, Modes.swap2_n2, Modes.swap2_n3] at eq2
  obtain r2_0 := v.free1
    (5 * x1 + ((c:ℂ)/2 + 64/15) * x2 + 36/5 * x3) (by rw [← eq2]; module)
  exact Lowering.solve3 _ hn x1 x2 x3
    r1_0 r1_1 r2_0

theorem free4 (hc : 4/5 ≤ c) (x1 x2 x3 x4 x5 : ℂ)
    (h : x1 • M.L (-4) v.v +
        x2 • M.L (-3) (M.L (-1) v.v) +
        x3 • M.L (-2) (M.L (-2) v.v) +
        x4 • M.L (-2) (M.L (-1) (M.L (-1) v.v)) +
        x5 • M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v))) = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 := by
  have ha : 0 < 15*c - 7 := by linarith
  have hb : 0 < 3525*c + 13636 := by linarith
  have hn : (15*(c:ℂ) - 7)*(3525*(c:ℂ) + 13636) ≠ 0 := by
    exact_mod_cast (mul_pos ha hb).ne'
  have eq1 := congrArg (M.L 1) h
  simp only [map_smul, map_add, map_zero, one, weight, Modes.swapn1_n2,
      Modes.swap0_n1, Modes.swap1_n1, Modes.swap1_n2, Modes.swap1_n3,
      Modes.swap1_n4] at eq1
  obtain ⟨r1_0, r1_1, r1_2⟩ := v.free3 hc
    (5 * x1 + 2/15 * x2 + 3 * x3)
    (4 * x2 + 6 * x3 + 34/15 * x4)
    (3 * x4 + 188/15 * x5) (by rw [← eq1]; module)
  have eq2 := congrArg (M.L 2) h
  simp only [map_smul, map_add, map_zero, one, two, weight, Modes.swap0_n2,
      Modes.swap0_n1, Modes.swap1_n1, Modes.swap2_n1, Modes.swap2_n2,
      Modes.swap2_n3, Modes.swap2_n4] at eq2
  obtain ⟨r2_0, r2_1⟩ := v.free2 hc
    (6 * x1 + ((c:ℂ) + 128/15) * x3 + 2/5 * x4)
    (5 * x2 + ((c:ℂ)/2 + 124/15) * x4 + 132/5 * x5) (by rw [← eq2]; module)
  exact Lowering.solve4 _ hn x1 x2 x3 x4 x5
    r1_0 r1_1 r1_2 r2_0 r2_1

theorem free5 (hc : 4/5 ≤ c) (x1 x2 x3 x4 x5 x6 x7 : ℂ)
    (h : x1 • M.L (-5) v.v +
        x2 • M.L (-4) (M.L (-1) v.v) +
        x3 • M.L (-3) (M.L (-2) v.v) +
        x4 • M.L (-3) (M.L (-1) (M.L (-1) v.v)) +
        x5 • M.L (-2) (M.L (-2) (M.L (-1) v.v)) +
        x6 • M.L (-2) (M.L (-1) (M.L (-1) (M.L (-1) v.v))) +
        x7 • M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v)))) = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have ha : 0 < 30*c + 13 := by linarith
  have hb : 0 < 465*c + 3016 := by linarith
  have hn : (30*(c:ℂ) + 13)*(465*(c:ℂ) + 3016) ≠ 0 := by
    exact_mod_cast (mul_pos ha hb).ne'
  have eq1 := congrArg (M.L 1) h
  simp only [map_smul, map_add, map_zero, one, weight, Modes.swapn1_n2,
      Modes.swap0_n1, Modes.swap1_n1, Modes.swap1_n2, Modes.swap1_n3,
      Modes.swap1_n4, Modes.swap1_n5] at eq1
  obtain ⟨r1_0, r1_1, r1_2, r1_3, r1_4⟩ := v.free4 hc
    (6 * x1 + 2/15 * x2)
    (5 * x2 + 3 * x3 + 34/15 * x4 + 3 * x5)
    (4 * x3 + 2/15 * x5)
    (4 * x4 + 6 * x5 + 32/5 * x6)
    (3 * x6 + 62/3 * x7) (by rw [← eq1]; module)
  have eq2 := congrArg (M.L 2) h
  simp only [map_smul, map_add, map_zero, one, two, weight, Modes.swapn1_n2,
      Modes.swap0_n2, Modes.swap0_n1, Modes.swap1_n1, Modes.swap2_n1,
      Modes.swap2_n2, Modes.swap2_n3, Modes.swap2_n4, Modes.swap2_n5] at eq2
  obtain ⟨_, r2_1, r2_2⟩ := v.free3 hc
    (7 * x1 + ((c:ℂ)/2 + 79/15) * x3 + 2/5 * x4)
    (6 * x2 + 5 * x3 + ((c:ℂ) + 248/15) * x5 + 36/5 * x6)
    (5 * x4 + ((c:ℂ)/2 + 184/15) * x6 + 64 * x7) (by rw [← eq2]; module)
  exact Lowering.solve5 _ hn x1 x2 x3 x4 x5 x6 x7
    r1_0 r1_1 r1_2 r1_3 r1_4 r2_1 r2_2

theorem relation6 (hc : 4/5 ≤ c) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℂ)
    (h : x1 • M.L (-6) v.v +
        x2 • M.L (-5) (M.L (-1) v.v) +
        x3 • M.L (-4) (M.L (-2) v.v) +
        x4 • M.L (-4) (M.L (-1) (M.L (-1) v.v)) +
        x5 • M.L (-3) (M.L (-3) v.v) +
        x6 • M.L (-3) (M.L (-2) (M.L (-1) v.v)) +
        x7 • M.L (-3) (M.L (-1) (M.L (-1) (M.L (-1) v.v))) +
        x8 • M.L (-2) (M.L (-2) (M.L (-2) v.v)) +
        x9 • M.L (-2) (M.L (-2) (M.L (-1) (M.L (-1) v.v))) +
        x10 • M.L (-2) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v)))) +
        x11 • M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) (M.L (-1) v.v))))) = 0) :
    (5*(c:ℂ) - 4)*x11 = 0 ∧
    x1 = 6304/675 * x11 ∧ x2 = (-1792/675) * x11 ∧ x3 = 3056/135 * x11 ∧
    x4 = (-344/15) * x11 ∧ x5 = (-16328/2025) * x11 ∧
    x6 = 2392/675 * x11 ∧ x7 = 406/45 * x11 ∧ x8 = (-2048/375) * x11 ∧
    x9 = 3472/225 * x11 ∧ x10 = (-154/15) * x11 := by
  have ha : 0 < 30*c + 91 := by linarith
  have hb : 0 < 275*c + 2534 := by linarith
  have hn : (30*(c:ℂ) + 91)*(275*(c:ℂ) + 2534) ≠ 0 := by
    exact_mod_cast (mul_pos ha hb).ne'
  have eq1 := congrArg (M.L 1) h
  simp only [map_smul, map_add, map_zero, one, weight, Modes.swapn2_n3,
      Modes.swapn1_n2, Modes.swap0_n1, Modes.swap1_n1, Modes.swap1_n2,
      Modes.swap1_n3, Modes.swap1_n4, Modes.swap1_n5, Modes.swap1_n6] at eq1
  obtain ⟨r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6⟩ := v.free5 hc
    (7 * x1 + 2/15 * x2 + 4 * x5 + 6 * x8)
    (6 * x2 + 3 * x3 + 34/15 * x4)
    (5 * x3 + 8 * x5 + 2/15 * x6 + 9 * x8)
    (5 * x4 + 3 * x6 + 32/5 * x7 + 3 * x9)
    (4 * x6 + 9 * x8 + 34/15 * x9)
    (4 * x7 + 6 * x9 + 188/15 * x10)
    (3 * x10 + 154/5 * x11) (by rw [← eq1]; module)
  have eq2 := congrArg (M.L 2) h
  simp only [map_smul, map_add, map_zero, one, two, weight, Modes.swapn1_n3,
      Modes.swapn1_n2, Modes.swap0_n2, Modes.swap0_n1, Modes.swap1_n1,
      Modes.swap2_n1, Modes.swap2_n2, Modes.swap2_n3, Modes.swap2_n4,
      Modes.swap2_n5, Modes.swap2_n6] at eq2
  obtain ⟨_, r2_1, r2_2, r2_3, r2_4⟩ := v.free4 hc
    (8 * x1 + ((c:ℂ)/2 + 4/15) * x3 + 2/5 * x4 + 10 * x5)
    (7 * x2 + 10 * x5 + ((c:ℂ)/2 + 139/15) * x6 + 36/5 * x7)
    (6 * x3 + (3*(c:ℂ)/2 + 124/5) * x8 + 2/5 * x9)
    (6 * x4 + 5 * x6 + ((c:ℂ) + 368/15) * x9 + 132/5 * x10)
    (5 * x7 + ((c:ℂ)/2 + 244/15) * x10 + 126 * x11) (by rw [← eq2]; module)
  exact Lowering.solve6 _ hn x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6 r2_1 r2_2 r2_3 r2_4

end Quench.Virasoro.Primary
