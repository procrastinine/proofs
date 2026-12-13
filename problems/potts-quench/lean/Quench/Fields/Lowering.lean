module

public import Quench.Fields.Virasoro

/-!
# The two lowering equations through degree six

At weight 1/15, the two maps to levels n-1 and n-2 give a small
rectangular system at each level. We isolate the coefficient of the
all-ones partition first. Up through degree five it vanishes. At
degree six the equations give the central charge times this coefficient
and then give the entire relation in terms of the coefficient.
-/

@[expose] public section
noncomputable section

namespace Quench.Virasoro.Lowering

theorem solve2 (c : ℂ) (hn : 255*c - 134 ≠ 0)
    (x1 x2 : ℂ)
    (h1 : 3 * x1 + 34/15 * x2 = 0)
    (h2 : (c/2 + 4/15) * x1 + 2/5 * x2 = 0) :
    x1 = 0 ∧ x2 = 0 := by
  have key : (255*c - 134) * x2 = 0 := by
    linear_combination (15*(15*c + 8)/2) * h1 - (675) * h2
  have g2 := (mul_eq_zero.mp key).resolve_left hn
  have g1 : x1 = 0 := by
    linear_combination (1/3) * h1 - (34/45) * g2
  exact ⟨g1, g2⟩

theorem solve3 (c : ℂ) (hn : 20*c + 29 ≠ 0)
    (x1 x2 x3 : ℂ)
    (h1 : 4 * x1 + 2/15 * x2 = 0)
    (h2 : 3 * x2 + 32/5 * x3 = 0)
    (h3 : 5 * x1 + (c/2 + 64/15) * x2 + 36/5 * x3 = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  have key : (20*c + 29) * x3 = 0 := by
    linear_combination (375/16) * h1 + (5*(5*c + 41)/8) * h2 - (75/4) * h3
  have g3 := (mul_eq_zero.mp key).resolve_left hn
  have g2 : x2 = 0 := by
    linear_combination (1/3) * h2 - (32/15) * g3
  have g1 : x1 = 0 := by
    linear_combination (1/4) * h1 - (1/30) * g2
  exact ⟨g1, g2, g3⟩

theorem solve4 (c : ℂ) (hn : (15*c - 7)*(3525*c + 13636) ≠ 0)
    (x1 x2 x3 x4 x5 : ℂ)
    (h1 : 5 * x1 + 2/15 * x2 + 3 * x3 = 0)
    (h2 : 4 * x2 + 6 * x3 + 34/15 * x4 = 0)
    (h3 : 3 * x4 + 188/15 * x5 = 0)
    (h4 : 6 * x1 + (c + 128/15) * x3 + 2/5 * x4 = 0)
    (h5 : 5 * x2 + (c/2 + 124/15) * x4 + 132/5 * x5 = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 := by
  have key : ((15*c - 7)*(3525*c + 13636)) * x5 = 0 := by
    linear_combination (455625/2) * h1 + (16875*(15*c + 74)/8) * h2 + (15*(1125*c^2 + 18045*c + 71524)/4) * h3 -
        (759375/4) * h4 + (-675*(75*c + 388)/2) * h5
  have g5 := (mul_eq_zero.mp key).resolve_left hn
  have g4 : x4 = 0 := by
    linear_combination (1/3) * h3 - (188/45) * g5
  have g2 : x2 = 0 := by
    linear_combination (1/5) * h5 + (-c/10 - 124/75) * g4 - (132/25) * g5
  have g3 : x3 = 0 := by
    linear_combination (1/6) * h2 - (2/3) * g2 - (17/45) * g4
  have g1 : x1 = 0 := by
    linear_combination (1/5) * h1 - (2/75) * g2 - (3/5) * g3
  exact ⟨g1, g2, g3, g4, g5⟩

theorem solve5 (c : ℂ) (hn : (30*c + 13)*(465*c + 3016) ≠ 0)
    (x1 x2 x3 x4 x5 x6 x7 : ℂ)
    (h1 : 6 * x1 + 2/15 * x2 = 0)
    (h2 : 5 * x2 + 3 * x3 + 34/15 * x4 + 3 * x5 = 0)
    (h3 : 4 * x3 + 2/15 * x5 = 0)
    (h4 : 4 * x4 + 6 * x5 + 32/5 * x6 = 0)
    (h5 : 3 * x6 + 62/3 * x7 = 0)
    (h6 : 6 * x2 + 5 * x3 + (c + 248/15) * x5 + 36/5 * x6 = 0)
    (h7 : 5 * x4 + (c/2 + 184/15) * x6 + 64 * x7 = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧
    x7 = 0 := by
  have key : ((30*c + 13)*(465*c + 3016)) * x7 = 0 := by
    linear_combination (36450) * h2 + (42525/4) * h3 + (135*(150*c + 1933)/4) * h4 +
        (3*(450*c^2 + 11475*c + 143128)/2) * h5 - (30375) * h6 +
        (-135*(30*c + 509)) * h7
  have g7 := (mul_eq_zero.mp key).resolve_left hn
  have g6 : x6 = 0 := by
    linear_combination (1/3) * h5 - (62/9) * g7
  have g4 : x4 = 0 := by
    linear_combination (1/5) * h7 + (-c/10 - 184/75) * g6 - (64/5) * g7
  have g5 : x5 = 0 := by
    linear_combination (1/6) * h4 - (2/3) * g4 - (16/15) * g6
  have g3 : x3 = 0 := by
    linear_combination (1/4) * h3 - (1/30) * g5
  have g2 : x2 = 0 := by
    linear_combination (1/5) * h2 - (3/5) * g3 - (34/75) * g4 - (3/5) * g5
  have g1 : x1 = 0 := by
    linear_combination (1/6) * h1 - (1/45) * g2
  exact ⟨g1, g2, g3, g4, g5, g6, g7⟩

theorem solve6 (c : ℂ) (hn : (30*c + 91)*(275*c + 2534) ≠ 0)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℂ)
    (h1 : 7 * x1 + 2/15 * x2 + 4 * x5 + 6 * x8 = 0)
    (h2 : 6 * x2 + 3 * x3 + 34/15 * x4 = 0)
    (h3 : 5 * x3 + 8 * x5 + 2/15 * x6 + 9 * x8 = 0)
    (h4 : 5 * x4 + 3 * x6 + 32/5 * x7 + 3 * x9 = 0)
    (h5 : 4 * x6 + 9 * x8 + 34/15 * x9 = 0)
    (h6 : 4 * x7 + 6 * x9 + 188/15 * x10 = 0)
    (h7 : 3 * x10 + 154/5 * x11 = 0)
    (h8 : 7 * x2 + 10 * x5 + (c/2 + 139/15) * x6 + 36/5 * x7 = 0)
    (h9 : 6 * x3 + (3*c/2 + 124/5) * x8 + 2/5 * x9 = 0)
    (h10 : 6 * x4 + 5 * x6 + (c + 368/15) * x9 + 132/5 * x10 = 0)
    (h11 : 5 * x7 + (c/2 + 244/15) * x10 + 126 * x11 = 0) :
    (5*c - 4)*x11 = 0 ∧
    x1 = 6304/675 * x11 ∧ x2 = (-1792/675) * x11 ∧ x3 = 3056/135 * x11 ∧
    x4 = (-344/15) * x11 ∧ x5 = (-16328/2025) * x11 ∧
    x6 = 2392/675 * x11 ∧ x7 = 406/45 * x11 ∧ x8 = (-2048/375) * x11 ∧
    x9 = 3472/225 * x11 ∧ x10 = (-154/15) * x11 := by
  have key : ((30*c + 91)*(275*c + 2534)) * ((5*c - 4)*x11) = 0 := by
    linear_combination (168750) * h2 + (1265625/7) * h3 + (11250*(45*c + 124)/7) * h4 +
        (5625*(195*c + 2324)/28) * h5 + (375*(750*c^2 + 17455*c + 50726)/28) * h6 +
        (5*(3750*c^3 + 134975*c^2 + 3270640*c + 6677684)/14) * h7 -
        (1012500/7) * h8 - (3290625/14) * h9 + (-5625*(75*c + 286)/7) * h10 +
        (-75*(750*c^2 + 26095*c + 55094)/7) * h11
  have g11 := (mul_eq_zero.mp key).resolve_left hn
  have gz : c*x11 = 4/5*x11 := by linear_combination g11 / 5
  have g10 : x10 = (-154/15) * x11 := by
    linear_combination (1/3) * h7
  have g7 : x7 = 406/45 * x11 := by
    linear_combination (1/5) * h11 + (-c/10 - 244/75) * g10 + (77/75) * gz
  have g9 : x9 = 3472/225 * x11 := by
    linear_combination (1/6) * h6 - (2/3) * g7 - (94/45) * g10
  have g6 : x6 = 2392/675 * x11 := by
    linear_combination -(6/7) * h4 + (5/7) * h10 + (192/35) * g7 + (-5*c/7 - 314/21) * g9 -
        (132/7) * g10 - (496/45) * gz
  have g4 : x4 = (-344/15) * x11 := by
    linear_combination (1/5) * h4 - (3/5) * g6 - (32/25) * g7 - (3/5) * g9
  have g8 : x8 = (-2048/375) * x11 := by
    linear_combination (1/9) * h5 - (4/9) * g6 - (34/135) * g9
  have g3 : x3 = 3056/135 * x11 := by
    linear_combination (1/6) * h9 + (-c/4 - 62/15) * g8 - (1/15) * g9 + (512/375) * gz
  have g2 : x2 = (-1792/675) * x11 := by
    linear_combination (1/6) * h2 - (1/2) * g3 - (17/45) * g4
  have g5 : x5 = (-16328/2025) * x11 := by
    linear_combination (1/8) * h3 - (5/8) * g3 - (1/60) * g6 - (9/8) * g8
  have g1 : x1 = 6304/675 * x11 := by
    linear_combination (1/7) * h1 - (2/105) * g2 - (4/7) * g5 - (6/7) * g8
  exact ⟨g11, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩

end Quench.Virasoro.Lowering
