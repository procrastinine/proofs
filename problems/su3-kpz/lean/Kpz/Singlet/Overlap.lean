import Kpz.Singlet.Current

/-!
# The overlap of a diagonal current with the energy current (lem:overlap)

On the open Temperley–Lieb chain of `L` sites (sites `0, …, L-1`, the bond `e_l = bond l` acting
on the sites `l, l+1`), let `B` be a diagonal operator, `J_B = i[e_j, B]` and
`𝓔_l = i[e_l, e_{l+1}]` (`i • cm l`). The two trace formulas of lem:overlap are
`Kpz.Singlet.overlap_left` and `Kpz.Singlet.overlap_right`. This file proves the rest of the
lemma:

* `overlap_eq_zero`: `tr(J_B 𝓔_l) = 0` for `l ∉ {j-1, j}`. The matrix elements of `[e_j, B]`
  vanish unless the two configurations differ exactly at the sites `j, j+1`
  (`bond_apply_ne_zero`), and those of `𝓔_l` vanish between configurations that differ outside
  `{l, l+1, l+2}` (`cm_apply_eq_zero`).
* The Busemann function. An end of the tree is given by an infinite reduced word `ζ`
  (`ζ (i+1) ≠ ζ i`), the geodesic ray `o = z_0, z_1, …` with `z_l = ζ_0 ⋯ ζ_{l-1}`. For a vertex
  `x` with reduced word `u`, `dist(x, z_l) = |u| + l - 2p` for `l ≥ |u|`, `p` the length of the
  longest common prefix of `u` and `ζ` (`rayPre`), so `𝔟(x) = lim_l [dist(x, z_l) - l] = |u| - 2p`
  (`busemann`). `busemann_push`: at every vertex one neighbour has a smaller value of `𝔟` (by one)
  and the other `d - 1` a larger one; `avg_busemann`: under the uniform law `E 𝔟(x_l) = v l`.
* `overlap_busemann_left`, `overlap_busemann_right`, `overlap_busemann_cur`: for `B = 𝔟(x_j)`
  (the manuscript's `j` is `k + 2` here, `2 ≤ j ≤ N - 2`), `τ(J_B 𝓔_{j-1}) = 4v/d`,
  `τ(J_B 𝓔_j) = 0` and `τ(J_B 𝓔) = 4v/d`, with `τ = tr / d^L`.
-/

noncomputable section
open Matrix Finset

namespace Kpz.Singlet

variable {d L : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Supports of the matrix elements -/

/-- A nonzero matrix element of `e_l` joins two configurations with equal letters at `l, l+1`
that agree off `{l, l+1}`. -/
theorem bond_apply_ne_zero {l : ℕ} {w v : Config d L} (h : (bond l : Op d L) w v ≠ 0) :
    ∃ hl : l + 1 < L, w ⟨l, by omega⟩ = w ⟨l + 1, hl⟩ ∧ v ⟨l, by omega⟩ = v ⟨l + 1, hl⟩ ∧
      AgreeOff w v ⟨l, by omega⟩ ⟨l + 1, hl⟩ := by
  by_cases hl : l + 1 < L
  · rw [bond_of_lt hl, tl_apply] at h
    split_ifs at h with hc
    · exact ⟨hl, hc⟩
    · exact absurd rfl h
  · rw [bond_of_ge (by omega)] at h
    exact absurd rfl h

/-- The matrix elements of `[e_l, e_{l+1}]` between configurations that differ at a site outside
`{l, l+1, l+2}` vanish. -/
theorem cm_apply_eq_zero {l : ℕ} {w v : Config d L} (k : Fin L) (hk0 : k.val ≠ l)
    (hk1 : k.val ≠ l + 1) (hk2 : k.val ≠ l + 2) (hne : w k ≠ v k) : (cm l : Op d L) w v = 0 := by
  have key : ∀ p r : ℕ, (p = l ∧ r = l + 1 ∨ p = l + 1 ∧ r = l) →
      ∀ u, (bond p : Op d L) w u * (bond r : Op d L) u v = 0 := by
    intro p r hpr u
    by_contra hz
    obtain ⟨_, _, _, hA⟩ := bond_apply_ne_zero (left_ne_zero_of_mul hz)
    obtain ⟨_, _, _, hB⟩ := bond_apply_ne_zero (right_ne_zero_of_mul hz)
    refine hne ((hA k ?_ ?_).trans (hB k ?_ ?_)) <;> intro e <;> have := congrArg Fin.val e <;>
      simp only at this <;> omega
  unfold cm
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_zero fun u _ => key l (l + 1) (Or.inl ⟨rfl, rfl⟩) u,
    Finset.sum_eq_zero fun u _ => key (l + 1) l (Or.inr ⟨rfl, rfl⟩) u, sub_self]

/-- **lem:overlap, vanishing**: for every diagonal `B`, `tr(J_B 𝓔_l) = 0` for `l ∉ {j-1, j}`,
with `J_B = i[e_j, B]` and `𝓔_l = i[e_l, e_{l+1}]`. -/
theorem overlap_eq_zero {j l : ℕ} (h1 : l ≠ j) (h2 : l + 1 ≠ j) (b : Config d L → ℂ) :
    trace ((Complex.I • ⁅(bond j : Op d L), diagonal b⁆) * (Complex.I • (cm l : Op d L))) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
  suffices h : trace (⁅(bond j : Op d L), diagonal b⁆ * (cm l : Op d L)) = 0 by
    rw [h, smul_zero, smul_zero]
  unfold trace
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hb : (bond j : Op d L) w v = 0
  · rw [hb]; ring
  by_cases hbv : b v = b w
  · rw [hbv]; ring
  obtain ⟨hj, hw, hv, hA⟩ := bond_apply_ne_zero hb
  have hwv : w ≠ v := fun e => hbv (by rw [e])
  have key : w ⟨j, by omega⟩ = v ⟨j, by omega⟩ → w = v := by
    intro e
    funext k
    by_cases k0 : k = ⟨j, by omega⟩
    · rw [k0, e]
    by_cases k1 : k = ⟨j + 1, hj⟩
    · rw [k1, ← hw, e, hv]
    · exact hA k k0 k1
  have hd0 : v ⟨j, by omega⟩ ≠ w ⟨j, by omega⟩ := fun e => hwv (key e.symm)
  have hd1 : v ⟨j + 1, hj⟩ ≠ w ⟨j + 1, hj⟩ := fun e => hd0 (by rw [hv, e, ← hw])
  have hz : (cm l : Op d L) v w = 0 := by
    rcases lt_or_ge j l with hjl | hjl
    · exact cm_apply_eq_zero ⟨j, by omega⟩ (by simp only; omega) (by simp only; omega)
        (by simp only; omega) hd0
    · exact cm_apply_eq_zero ⟨j + 1, hj⟩ (by simp only; omega) (by simp only; omega)
        (by simp only; omega) hd1
  rw [hz, mul_zero]

/-! ### Diagonals of products of generators -/

/-- The diagonal of `e_i e_j`-type products: `⟨w| t_{ab} t_{bc} |w⟩ = 1{w_a = w_b = w_c}`. -/
theorem tl_mul_tl_apply_self {a b c : Fin L} (hab : a ≠ b) (hac : a ≠ c) (w : Config d L) :
    (tl a b * tl b c : Op d L) w w = if w a = w b ∧ w b = w c then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · rw [tl_apply_self, tl_apply_self]
    split_ifs <;> simp_all
  · intro v _ hvw
    rw [tl_apply, tl_apply]
    split_ifs with h1 h2 <;> simp
    exfalso
    apply hvw
    funext x
    by_cases xb : x = b
    · rw [xb, ← h1.2.1, ← h1.1, h2.2.2 a hab hac]
    by_cases xa : x = a
    · rw [xa]; exact h2.2.2 a hab hac
    · exact (h1.2.2 x xa xb).symm
  · intro h; exact absurd (Finset.mem_univ w) h

theorem bond_mul_succ_apply_self {l : ℕ} (h : l + 2 < L) (w : Config d L) :
    ((bond l : Op d L) * (bond (l + 1) : Op d L) : Op d L) w w =
      if w ⟨l, by omega⟩ = w ⟨l + 1, by omega⟩ ∧ w ⟨l + 1, by omega⟩ = w ⟨l + 2, h⟩
      then 1 else 0 := by
  rw [bond_of_lt (by omega), bond_of_lt h]
  exact tl_mul_tl_apply_self (by simp only [ne_eq, Fin.mk.injEq]; omega)
    (by simp only [ne_eq, Fin.mk.injEq]; omega) w

theorem bond_succ_mul_apply_self {l : ℕ} (h : l + 2 < L) (w : Config d L) :
    ((bond (l + 1) : Op d L) * (bond l : Op d L) : Op d L) w w =
      if w ⟨l, by omega⟩ = w ⟨l + 1, by omega⟩ ∧ w ⟨l + 1, by omega⟩ = w ⟨l + 2, h⟩
      then 1 else 0 := by
  rw [← bond_mul_succ_apply_self h, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [bond_of_lt (l := l) (by omega), bond_of_lt (l := l + 1) h,
    tl_symm (⟨l + 1, by omega⟩ : Fin L) ⟨l + 1 + 1, h⟩ w v,
    tl_symm (⟨l, by omega⟩ : Fin L) ⟨l + 1, by omega⟩ v w, mul_comm]

/-- `tr(diag(β) X) = Σ_w β(w) X_{ww}`. -/
theorem trace_diagonal_mul (β : Config d L → ℂ) (X : Op d L) :
    trace (diagonal β * X) = ∑ w, β w * X w w := by
  unfold trace
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, Matrix.diagonal_mul]

/-! ### The Busemann function -/

/-- The length of the longest common prefix of the word `u` and the infinite word `ζ`. -/
def rayPre : (ℕ → Fin d) → List (Fin d) → ℕ
  | _, [] => 0
  | ζ, a :: u => if a = ζ 0 then rayPre (fun i => ζ (i + 1)) u + 1 else 0

theorem rayPre_le (ζ : ℕ → Fin d) (u : List (Fin d)) : rayPre ζ u ≤ u.length := by
  induction u generalizing ζ with
  | nil => simp [rayPre]
  | cons a u ih =>
    simp only [rayPre, List.length_cons]
    split_ifs
    · have := ih (fun i => ζ (i + 1)); omega
    · omega

theorem rayPre_concat (ζ : ℕ → Fin d) (u : List (Fin d)) (a : Fin d) :
    rayPre ζ (u ++ [a]) =
      if rayPre ζ u = u.length ∧ a = ζ u.length then u.length + 1 else rayPre ζ u := by
  induction u generalizing ζ with
  | nil => simp [rayPre]
  | cons b u ih =>
    simp only [List.cons_append, rayPre, List.length_cons, ih]
    by_cases hb : b = ζ 0
    · simp only [hb, ite_true]
      by_cases hc : rayPre (fun i => ζ (i + 1)) u = u.length ∧ a = ζ (u.length + 1)
      · rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨by omega, h.2⟩)]
    · simp only [hb, ite_false]
      rw [ite_eq_right (by omega)]

/-- **The Busemann function** of the end `ζ` (before lem:energy-current):
`𝔟(u) = |u| - 2 · (length of the longest common prefix of u and ζ)`, i.e.
`lim_l [dist(u, z_l) - l]` for the geodesic ray `z_l = ζ_0 ⋯ ζ_{l-1}`. -/
def busemann (ζ : ℕ → Fin d) (u : List (Fin d)) : ℤ := u.length - 2 * (rayPre ζ u : ℤ)

/-- One step of the walk changes `𝔟` by `-1` for exactly one letter: `ζ_{|u|}` if `u` is a prefix
of `ζ` (moving along the ray), the last letter of `u` otherwise (moving back). -/
theorem busemann_push (ζ : ℕ → Fin d) (hζ : ∀ i, ζ (i + 1) ≠ ζ i) (u : List (Fin d))
    (a : Fin d) :
    busemann ζ (push u a) = busemann ζ u +
      if (rayPre ζ u = u.length ∧ a = ζ u.length) ∨
          (rayPre ζ u ≠ u.length ∧ u.getLast? = some a) then -1 else 1 := by
  have hle := rayPre_le ζ u
  by_cases hl : u.getLast? = some a
  · obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.1 hl
    rw [push_concat_self]
    have hv := rayPre_le ζ v
    unfold busemann
    rw [rayPre_concat]
    simp only [List.length_append, List.length_singleton]
    by_cases hc : rayPre ζ v = v.length ∧ a = ζ v.length
    · have hne : a ≠ ζ (v.length + 1) := by rw [hc.2]; exact (hζ _).symm
      rw [ite_eq_left hc, ite_eq_right (by tauto)]
      push_cast; rw [hc.1]; ring
    · rw [ite_eq_right hc, ite_eq_left (Or.inr ⟨by omega, List.getLast?_concat⟩)]
      push_cast; ring
  · rw [push_of_not_last hl]
    unfold busemann
    rw [rayPre_concat]
    simp only [List.length_append, List.length_singleton]
    by_cases hc : rayPre ζ u = u.length ∧ a = ζ u.length
    · rw [ite_eq_left hc, ite_eq_left (Or.inl hc)]
      push_cast; rw [hc.1]; ring
    · rw [ite_eq_right hc, ite_eq_right (by tauto)]
      push_cast; ring

/-- Summed over the next letter: `Σ_a 𝔟(push u a) = d 𝔟(u) + d - 2`. -/
theorem sum_busemann_push (ζ : ℕ → Fin d) (hζ : ∀ i, ζ (i + 1) ≠ ζ i) (u : List (Fin d)) :
    ∑ a, (busemann ζ (push u a) : ℝ) = d * busemann ζ u + (d - 2) := by
  obtain ⟨c, hc⟩ : ∃ c : Fin d, ∀ a, ((rayPre ζ u = u.length ∧ a = ζ u.length) ∨
      (rayPre ζ u ≠ u.length ∧ u.getLast? = some a)) ↔ a = c := by
    by_cases hp : rayPre ζ u = u.length
    · exact ⟨ζ u.length, fun a => by simp [hp]⟩
    · obtain ⟨c, hc⟩ : ∃ c, u.getLast? = some c := by
        cases h : u.getLast? with
        | none => rw [List.getLast?_eq_none_iff] at h; subst h; simp [rayPre] at hp
        | some c => exact ⟨c, rfl⟩
      refine ⟨c, fun a => ?_⟩
      simp only [hp, false_and, false_or, ne_eq, not_false_eq_true, true_and, hc,
        Option.some.injEq]
      exact eq_comm
  have e : ∀ a, (busemann ζ (push u a) : ℝ) = busemann ζ u + 1 + (if a = c then -2 else 0) := by
    intro a
    rw [busemann_push ζ hζ u a]
    by_cases ha : a = c
    · rw [ite_eq_left ((hc a).2 ha), ite_eq_left ha]; push_cast; ring
    · rw [ite_eq_right (fun h => ha ((hc a).1 h)), ite_eq_right ha]; push_cast; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ite_eq_left (Finset.mem_univ c)]
  ring

/-- **The mean of the Busemann function along the walk**: `E 𝔟(x_l) = v l` under the uniform law
(the increments are `±1` with mean `v`). -/
theorem avg_busemann (hd : 0 < d) (ζ : ℕ → Fin d) (hζ : ∀ i, ζ (i + 1) ≠ ζ i) {l : ℕ}
    (hl : l ≤ L) : avg (fun w : Config d L => (busemann ζ (stk w l) : ℝ)) = vel d * l := by
  induction l with
  | zero =>
    simp only [stk_zero, busemann, List.length_nil, rayPre, CharP.cast_eq_zero, mul_zero,
      sub_self, Int.cast_zero]
    exact avg_const hd 0
  | succ l ih =>
    have h : l < L := by omega
    rw [avg_update hd ⟨l, h⟩]
    have e : ∀ w : Config d L,
        (∑ a, (busemann ζ (stk (Function.update w ⟨l, h⟩ a) (l + 1)) : ℝ)) / d =
          (busemann ζ (stk w l) : ℝ) + (1 - 2 / d) := by
      intro w
      simp_rw [stk_update_succ w h]
      rw [sum_busemann_push ζ hζ]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    simp only [e]
    rw [avg_add, avg_const hd, ih (by omega), vel]
    push_cast
    ring

/-! ### lem:overlap for `B = 𝔟(x_j)` -/

/-- The diagonal operator `𝔟(x_m)` on the chain. -/
def busOp (ζ : ℕ → Fin d) (m : ℕ) : Op d L :=
  diagonal fun w => ((busemann ζ (stk w m) : ℝ) : ℂ)

theorem sum_eq_pow_mul_avg (G : Config d L → ℝ) (hd : 0 < d) :
    ∑ w, G w = (d : ℝ) ^ L * avg G := by
  unfold avg
  have : (d : ℝ) ^ L ≠ 0 := by positivity
  field_simp

section Values

variable (hd : 0 < d) (ζ : ℕ → Fin d) (hζ : ∀ i, ζ (i + 1) ≠ ζ i)
include hd hζ

/-- `τ(𝔟(x_{k+2}) e_{k+1}) = v (k+2)/d`. -/
theorem trace_busOp_bond {k : ℕ} (h : k + 2 < L) :
    trace ((busOp ζ (k + 2) : Op d L) * bond (k + 1)) =
      (((d : ℝ) ^ L * (vel d * (k + 2 : ℕ) / d) : ℝ) : ℂ) := by
  unfold busOp
  rw [trace_diagonal_mul]
  have e : ∀ w : Config d L, ((busemann ζ (stk w (k + 2)) : ℝ) : ℂ) * (bond (k + 1) : Op d L) w w
      = (((busemann ζ (stk w (k + 2)) : ℝ) *
          (if w ⟨k + 1, by omega⟩ = w ⟨k + 2, h⟩ then 1 else 0) : ℝ) : ℂ) := by
    intro w
    rw [bond_apply_self h]
    split_ifs <;> simp
  simp_rw [e]
  rw [← Complex.ofReal_sum, sum_eq_pow_mul_avg _ hd,
    avg_mul_eq_last hd h (fun w => (busemann ζ (stk w (k + 2)) : ℝ))
      (fun w a => by rw [stk_update_of_le w (le_refl _)]),
    avg_busemann hd ζ hζ (by omega)]

/-- `τ(𝔟(x_{k+2}) e_k e_{k+1}) = τ(𝔟(x_{k+2}) e_{k+1} e_k) = v k/d²`: on `{w_k = w_{k+1}}` the
walk backtracks, `x_{k+2} = x_k`. -/
theorem trace_busOp_pair_left {k : ℕ} (h : k + 2 < L) :
    trace ((busOp ζ (k + 2) : Op d L) * ((bond k : Op d L) * bond (k + 1))) =
        (((d : ℝ) ^ L * (vel d * k / d / d) : ℝ) : ℂ) ∧
      trace ((busOp ζ (k + 2) : Op d L) * ((bond (k + 1) : Op d L) * bond k)) =
        (((d : ℝ) ^ L * (vel d * k / d / d) : ℝ) : ℂ) := by
  have hb : ∀ w : Config d L, w ⟨k, by omega⟩ = w ⟨k + 1, by omega⟩ →
      busemann ζ (stk w (k + 2)) = busemann ζ (stk w k) := by
    intro w hw
    rw [stk_succ w (show k + 1 < L by omega), stk_succ w (show k < L by omega), ← hw,
      push_push (reduced_stk w k)]
  set I1 : Config d L → ℝ := fun w => if w ⟨k, by omega⟩ = w ⟨k + 1, by omega⟩ then 1 else 0
  have e : ∀ w : Config d L, (busemann ζ (stk w (k + 2)) : ℝ) *
      (if w ⟨k, by omega⟩ = w ⟨k + 1, by omega⟩ ∧ w ⟨k + 1, by omega⟩ = w ⟨k + 2, h⟩ then 1 else 0)
      = ((busemann ζ (stk w k) : ℝ) * I1 w) *
          (if w ⟨k + 1, by omega⟩ = w ⟨k + 2, h⟩ then 1 else 0) := by
    intro w
    simp only [I1]
    by_cases h1 : w ⟨k, by omega⟩ = w ⟨k + 1, by omega⟩
    · rw [hb w h1]; split_ifs <;> simp_all
    · split_ifs <;> simp_all
  have hval : ∑ w : Config d L, (busemann ζ (stk w (k + 2)) : ℝ) *
      (if w ⟨k, by omega⟩ = w ⟨k + 1, by omega⟩ ∧ w ⟨k + 1, by omega⟩ = w ⟨k + 2, h⟩ then 1 else 0)
      = (d : ℝ) ^ L * (vel d * k / d / d) := by
    simp_rw [e]
    rw [sum_eq_pow_mul_avg _ hd,
      avg_mul_eq_last hd h (fun w => (busemann ζ (stk w k) : ℝ) * I1 w) (fun w a => by
        simp only [I1]
        rw [stk_update_of_le w (by simp only; omega),
          Function.update_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega),
          Function.update_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)]),
      avg_mul_eq_last hd (show k + 1 < L by omega) (fun w => (busemann ζ (stk w k) : ℝ))
        (fun w a => by rw [stk_update_of_le w (by simp only; omega)]),
      avg_busemann hd ζ hζ (by omega)]
  have conv : ∀ X : Op d L, (∀ w, X w w =
      if w ⟨k, by omega⟩ = w ⟨k + 1, by omega⟩ ∧ w ⟨k + 1, by omega⟩ = w ⟨k + 2, h⟩
      then 1 else 0) →
      trace ((busOp ζ (k + 2) : Op d L) * X) = (((d : ℝ) ^ L * (vel d * k / d / d) : ℝ) : ℂ) := by
    intro X hX
    unfold busOp
    rw [trace_diagonal_mul, ← hval, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hX w]
    split_ifs <;> simp
  exact ⟨conv _ (bond_mul_succ_apply_self h), conv _ (bond_succ_mul_apply_self h)⟩

/-- `τ(𝔟(x_{k+2}) e_{k+1} e_{k+2}) = τ(𝔟(x_{k+2}) e_{k+2} e_{k+1}) = v (k+2)/d²`. -/
theorem trace_busOp_pair_right {k : ℕ} (h : k + 3 < L) :
    trace ((busOp ζ (k + 2) : Op d L) * ((bond (k + 1) : Op d L) * bond (k + 2))) =
        (((d : ℝ) ^ L * (vel d * (k + 2 : ℕ) / d / d) : ℝ) : ℂ) ∧
      trace ((busOp ζ (k + 2) : Op d L) * ((bond (k + 2) : Op d L) * bond (k + 1))) =
        (((d : ℝ) ^ L * (vel d * (k + 2 : ℕ) / d / d) : ℝ) : ℂ) := by
  set I1 : Config d L → ℝ := fun w => if w ⟨k + 1, by omega⟩ = w ⟨k + 2, by omega⟩ then 1 else 0
  have e : ∀ w : Config d L, (busemann ζ (stk w (k + 2)) : ℝ) *
      (if w ⟨k + 1, by omega⟩ = w ⟨k + 1 + 1, by omega⟩ ∧
        w ⟨k + 1 + 1, by omega⟩ = w ⟨k + 1 + 2, h⟩ then 1 else 0)
      = ((busemann ζ (stk w (k + 2)) : ℝ) * I1 w) *
          (if w ⟨k + 2, by omega⟩ = w ⟨k + 2 + 1, h⟩ then 1 else 0) := by
    intro w
    simp only [I1]
    split_ifs <;> simp_all
  have hval : ∑ w : Config d L, (busemann ζ (stk w (k + 2)) : ℝ) *
      (if w ⟨k + 1, by omega⟩ = w ⟨k + 1 + 1, by omega⟩ ∧
        w ⟨k + 1 + 1, by omega⟩ = w ⟨k + 1 + 2, h⟩ then 1 else 0)
      = (d : ℝ) ^ L * (vel d * (k + 2 : ℕ) / d / d) := by
    simp_rw [e]
    rw [sum_eq_pow_mul_avg _ hd,
      avg_mul_eq_last hd h (fun w => (busemann ζ (stk w (k + 2)) : ℝ) * I1 w) (fun w a => by
        simp only [I1]
        rw [stk_update_of_le w (by simp only; omega),
          Function.update_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega),
          Function.update_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)]),
      avg_mul_eq_last hd (show k + 1 + 1 < L by omega) (fun w => (busemann ζ (stk w (k + 2)) : ℝ))
        (fun w a => by rw [stk_update_of_le w (le_refl _)]),
      avg_busemann hd ζ hζ (by omega)]
  have conv : ∀ X : Op d L, (∀ w, X w w =
      if w ⟨k + 1, by omega⟩ = w ⟨k + 1 + 1, by omega⟩ ∧
        w ⟨k + 1 + 1, by omega⟩ = w ⟨k + 1 + 2, h⟩ then 1 else 0) →
      trace ((busOp ζ (k + 2) : Op d L) * X) =
        (((d : ℝ) ^ L * (vel d * (k + 2 : ℕ) / d / d) : ℝ) : ℂ) := by
    intro X hX
    unfold busOp
    rw [trace_diagonal_mul, ← hval, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hX w]
    split_ifs <;> simp
  exact ⟨conv _ (bond_mul_succ_apply_self (l := k + 1) h),
    conv _ (bond_succ_mul_apply_self (l := k + 1) h)⟩

/-- **lem:overlap, first value**: for `B = 𝔟(x_j)` with `j = k + 2 ≤ L - 2`,
`τ(J_B 𝓔_{j-1}) = 4v/d`. -/
theorem overlap_busemann_left {k : ℕ} (h : k + 3 < L) :
    trace ((Complex.I • ⁅(bond (k + 1) : Op d L), (busOp ζ (k + 2) : Op d L)⁆) *
        (Complex.I • (cm k : Op d L))) = (((d : ℝ) ^ L * (4 * vel d / d) : ℝ) : ℂ) := by
  obtain ⟨p1, p2⟩ := trace_busOp_pair_left hd ζ hζ (show k + 2 < L by omega)
  rw [overlap_left (by omega), Matrix.mul_add, trace_add, p1, p2,
    trace_busOp_bond hd ζ hζ (show k + 2 < L by omega)]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

/-- **lem:overlap, second value**: for `B = 𝔟(x_j)` with `j = k + 2 ≤ L - 2`,
`τ(J_B 𝓔_j) = 0`. -/
theorem overlap_busemann_right {k : ℕ} (h : k + 3 < L) :
    trace ((Complex.I • ⁅(bond (k + 1) : Op d L), (busOp ζ (k + 2) : Op d L)⁆) *
        (Complex.I • (cm (k + 1) : Op d L))) = 0 := by
  obtain ⟨p1, p2⟩ := trace_busOp_pair_right hd ζ hζ h
  rw [overlap_right (by omega), Matrix.mul_add, trace_add, p1, p2,
    trace_busOp_bond hd ζ hζ (show k + 2 < L by omega)]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

/-- **lem:overlap, total**: for `B = 𝔟(x_j)` with `j = k + 2 ≤ L - 2` and the energy current
`𝓔 = Σ_{l=1}^{L-2} 𝓔_l` of the open chain (`cur (L - 2)` in the indexing from `0`),
`τ(J_B 𝓔) = 4v/d`. -/
theorem overlap_busemann_cur {k : ℕ} (h : k + 3 < L) :
    trace ((Complex.I • ⁅(bond (k + 1) : Op d L), (busOp ζ (k + 2) : Op d L)⁆) *
        (Complex.I • (cur (L - 2) : Op d L))) = (((d : ℝ) ^ L * (4 * vel d / d) : ℝ) : ℂ) := by
  have hz : ∀ l ∈ Finset.range (L - 2), l ≠ k ∧ l ≠ k + 1 →
      trace ((Complex.I • ⁅(bond (k + 1) : Op d L), (busOp ζ (k + 2) : Op d L)⁆) *
        (Complex.I • (cm l : Op d L))) = 0 := by
    intro l _ hl
    unfold busOp
    exact overlap_eq_zero (j := k + 1) hl.2 (fun e => hl.1 (by omega)) _
  unfold cur
  rw [Finset.smul_sum, Finset.mul_sum, trace_sum, Finset.sum_eq_add k (k + 1) (by omega) hz
    (fun hk => absurd (Finset.mem_range.2 (by omega)) hk)
    (fun hk => absurd (Finset.mem_range.2 (by omega)) hk),
    overlap_busemann_left hd ζ hζ h, overlap_busemann_right hd ζ hζ h, add_zero]

end Values

end Kpz.Singlet
