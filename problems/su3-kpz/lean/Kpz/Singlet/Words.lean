import Mathlib

/-! Reduced words: the vertices of the tree `𝕋_d` in path coordinates (sec:tree).

A vertex of the `d`-regular tree is a reduced word, a list of colours without two equal
consecutive letters. The walk determined by a word appends each letter to the current reduced
word, or deletes the last letter if it is equal (`push`). This file contains the combinatorics of
reduced words used later: the alternating sum `F` of sec:tree (`altSum`), the action of the
tree automorphisms that recolour the edges below a level (`recStack`), and the length of the
common prefix of two reduced words (`cpl`). -/

namespace Kpz.Singlet

variable {d : ℕ}

/-- One step of the walk on the tree in path coordinates (sec:tree): the letter `a` is appended
to the reduced word `s`, unless it equals the last letter of `s`, which is then deleted. -/
def push (s : List (Fin d)) (a : Fin d) : List (Fin d) :=
  if s.getLast? = some a then s.dropLast else s ++ [a]

theorem push_of_last {s : List (Fin d)} {a : Fin d} (h : s.getLast? = some a) :
    push s a = s.dropLast := ite_eq_left h

theorem push_of_not_last {s : List (Fin d)} {a : Fin d} (h : s.getLast? ≠ some a) :
    push s a = s ++ [a] := ite_eq_right h

@[simp] theorem push_nil (a : Fin d) : push [] a = [a] := by simp [push]

@[simp] theorem push_concat_self (s : List (Fin d)) (a : Fin d) : push (s ++ [a]) a = s := by
  simp [push]

/-- A reduced word: no two consecutive letters are equal. -/
abbrev Reduced (s : List (Fin d)) : Prop := s.IsChain (· ≠ ·)

theorem Reduced.push {s : List (Fin d)} (hs : Reduced s) (a : Fin d) : Reduced (push s a) := by
  by_cases h : s.getLast? = some a
  · rw [push_of_last h]; exact hs.dropLast
  · rw [push_of_not_last h]
    refine List.IsChain.append hs (List.isChain_singleton _) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rintro rfl
    exact h hx

/-- Stepping twice with the same letter returns to the same vertex. -/
theorem push_push {s : List (Fin d)} (hs : Reduced s) (a : Fin d) : push (push s a) a = s := by
  by_cases h : s.getLast? = some a
  · obtain ⟨s', rfl⟩ := List.getLast?_eq_some_iff.1 h
    rw [push_concat_self]
    have h' : s'.getLast? ≠ some a := by
      intro h'
      exact (List.isChain_append.1 hs).2.2 a h' a (by simp) rfl
    rw [push_of_not_last h']
  · rw [push_of_not_last h, push_concat_self]

theorem length_push_of_last {s : List (Fin d)} {a : Fin d} (h : s.getLast? = some a) :
    (push s a).length + 1 = s.length := by
  obtain ⟨s', rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp

theorem length_push_of_not_last {s : List (Fin d)} {a : Fin d} (h : s.getLast? ≠ some a) :
    (push s a).length = s.length + 1 := by
  rw [push_of_not_last h]; simp

theorem length_push_cases (s : List (Fin d)) (a : Fin d) :
    (push s a).length + 1 = s.length ∨ (push s a).length = s.length + 1 := by
  by_cases h : s.getLast? = some a
  · exact Or.inl (length_push_of_last h)
  · exact Or.inr (length_push_of_not_last h)

theorem length_push_le (s : List (Fin d)) (a : Fin d) : (push s a).length ≤ s.length + 1 := by
  rcases length_push_cases s a with h | h <;> omega

theorem length_le_push (s : List (Fin d)) (a : Fin d) : s.length ≤ (push s a).length + 1 := by
  rcases length_push_cases s a with h | h <;> omega

/-- A step does not change the part of the word below both its initial and final depth. -/
theorem take_push {s : List (Fin d)} {a : Fin d} {m : ℕ} (h1 : m ≤ s.length)
    (h2 : m ≤ (push s a).length) : (push s a).take m = s.take m := by
  by_cases h : s.getLast? = some a
  · have h3 := length_push_of_last h
    rw [push_of_last h, List.dropLast_eq_take, List.take_take]
    congr 1
    omega
  · rw [push_of_not_last h, List.take_append_of_le_length h1]

/-- The reduced word of a word: the endpoint of its walk from the root (sec:tree). -/
def red (v : List (Fin d)) : List (Fin d) := v.foldl push []

@[simp] theorem red_nil : red ([] : List (Fin d)) = [] := rfl

theorem red_concat (v : List (Fin d)) (a : Fin d) : red (v ++ [a]) = push (red v) a := by
  simp [red]

theorem reduced_red (v : List (Fin d)) : Reduced (red v) := by
  induction v using List.reverseRecOn with
  | nil => exact List.isChain_nil
  | append_singleton v a ih => rw [red_concat]; exact ih.push a

/-! ### Letter values and the alternating sum -/

/-- The value of `f` at the letter of `v` in position `i`, and `0` beyond the end of `v`. -/
def lv (f : Fin d → ℝ) (v : List (Fin d)) (i : ℕ) : ℝ := (v[i]?).elim 0 f

theorem lv_of_lt {f : Fin d → ℝ} {v : List (Fin d)} {i : ℕ} (h : i < v.length) :
    lv f v i = f v[i] := by simp [lv, h]

theorem lv_of_le {f : Fin d → ℝ} {v : List (Fin d)} {i : ℕ} (h : v.length ≤ i) :
    lv f v i = 0 := by simp [lv, h]

theorem lv_take {f : Fin d → ℝ} {v : List (Fin d)} {m i : ℕ} (h : i < m) :
    lv f (v.take m) i = lv f v i := by simp [lv, h]

theorem lv_append_left {f : Fin d → ℝ} {v u : List (Fin d)} {i : ℕ} (h : i < v.length) :
    lv f (v ++ u) i = lv f v i := by simp [lv, List.getElem?_append_left h]

theorem lv_concat_length (f : Fin d → ℝ) (v : List (Fin d)) (a : Fin d) :
    lv f (v ++ [a]) v.length = f a := by simp [lv]

theorem lv_eq_of_take_eq {f : Fin d → ℝ} {v v' : List (Fin d)} {m i : ℕ} (h : v.take m = v'.take m)
    (hi : i < m) : lv f v i = lv f v' i := by
  rw [← lv_take (v := v) hi, ← lv_take (v := v') hi, h]

/-- The alternating sum of charges along a reduced word, `F` of sec:tree (with positions counted
from `0`, so the letter at depth `s+1` carries the sign `(-1)^s`). -/
def altSum (q : Fin d → ℝ) (v : List (Fin d)) : ℝ :=
  ∑ i ∈ Finset.range v.length, (-1 : ℝ) ^ i * lv q v i

@[simp] theorem altSum_nil (q : Fin d → ℝ) : altSum q [] = 0 := by simp [altSum]

theorem altSum_concat (q : Fin d → ℝ) (v : List (Fin d)) (a : Fin d) :
    altSum q (v ++ [a]) = altSum q v + (-1 : ℝ) ^ v.length * q a := by
  unfold altSum
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, lv_concat_length]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [lv_append_left (Finset.mem_range.1 hi)]

/-- lem:staggered, one step: a letter `a` read at depth `|s|` changes `F` by
`(-1)^{|s|} q_a`, whether it is appended or cancels the last letter. -/
theorem altSum_push (q : Fin d → ℝ) (s : List (Fin d)) (a : Fin d) :
    altSum q (push s a) = altSum q s + (-1 : ℝ) ^ s.length * q a := by
  by_cases h : s.getLast? = some a
  · obtain ⟨s', rfl⟩ := List.getLast?_eq_some_iff.1 h
    rw [push_concat_self, altSum_concat, List.length_append, List.length_singleton, pow_succ]
    ring
  · rw [push_of_not_last h, altSum_concat]

theorem altSum_take (q : Fin d → ℝ) (v : List (Fin d)) {m : ℕ} (h : m ≤ v.length) :
    altSum q (v.take m) = ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * lv q v i := by
  unfold altSum
  rw [List.length_take, min_eq_left h]
  exact Finset.sum_congr rfl fun i hi => by rw [lv_take (Finset.mem_range.1 hi)]

theorem altSum_eq_range (q : Fin d → ℝ) (v : List (Fin d)) :
    altSum q v = ∑ i ∈ Finset.range v.length, (-1 : ℝ) ^ i * lv q v i := rfl

theorem altSum_take_sub (q : Fin d → ℝ) (v : List (Fin d)) {m m' : ℕ} (h : m ≤ m')
    (h' : m' ≤ v.length) :
    altSum q (v.take m') - altSum q (v.take m) = ∑ i ∈ Finset.Ico m m', (-1 : ℝ) ^ i * lv q v i := by
  rw [altSum_take q v h', altSum_take q v (h.trans h'), Finset.sum_Ico_eq_sub _ h]

theorem altSum_sub_take (q : Fin d → ℝ) (v : List (Fin d)) {m : ℕ} (h : m ≤ v.length) :
    altSum q v - altSum q (v.take m) = ∑ i ∈ Finset.Ico m v.length, (-1 : ℝ) ^ i * lv q v i := by
  have := altSum_take_sub q v h le_rfl
  rwa [List.take_length] at this

/-! ### Recolouring below a level

The automorphism of the tree that applies the permutation `π` to the colours of all edges below
the vertices at depth `lev` selected by the predicate `C` (lem:path-action (ii)). -/

section Recolour

variable (lev : ℕ) (C : List (Fin d) → Prop) [DecidablePred C] (π : Equiv.Perm (Fin d))

/-- The vertex `v` lies at or below a selected vertex of depth `lev`. -/
def InReg (v : List (Fin d)) : Prop := lev ≤ v.length ∧ C (v.take lev)

instance : DecidablePred (InReg lev C) := fun v => by unfold InReg; infer_instance

/-- The image of the vertex `v` under the recolouring automorphism. -/
def recStack (v : List (Fin d)) : List (Fin d) :=
  if InReg lev C v then v.take lev ++ (v.drop lev).map π else v

/-- The colour of the image of the edge from `v` in direction `a`. -/
def recLetter (v : List (Fin d)) (a : Fin d) : Fin d :=
  if InReg lev C v ∧ InReg lev C (push v a) then π a else a

theorem push_append_of_ne_nil (c : List (Fin d)) {t : List (Fin d)} (ht : t ≠ []) (a : Fin d) :
    push (c ++ t) a = c ++ push t a := by
  unfold push
  rw [List.getLast?_append_of_ne_nil _ ht, List.dropLast_append_of_ne_nil ht]
  split_ifs <;> simp

theorem push_map (t : List (Fin d)) (a : Fin d) :
    push (t.map π) (π a) = (push t a).map π := by
  unfold push
  have : (t.map π).getLast? = some (π a) ↔ t.getLast? = some a := by
    rw [List.getLast?_map]
    constructor
    · intro h
      cases h' : t.getLast? with
      | none => simp [h'] at h
      | some x => simp [h'] at h; simp [h]
    · intro h; simp [h]
  by_cases h : t.getLast? = some a
  · rw [ite_eq_left (this.2 h), ite_eq_left h, List.map_dropLast]
  · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h, List.map_append, List.map_singleton]

theorem length_recStack (v : List (Fin d)) : (recStack lev C π v).length = v.length := by
  unfold recStack
  split_ifs with h
  · rw [List.length_append, List.length_map, ← List.length_append, List.take_append_drop]
  · rfl

theorem take_recStack (v : List (Fin d)) : (recStack lev C π v).take lev = v.take lev := by
  unfold recStack
  split_ifs with h
  · have : (v.take lev).length = lev := by rw [List.length_take, min_eq_left h.1]
    rw [List.take_append_of_le_length (le_of_eq this.symm), List.take_of_length_le (le_of_eq this)]
  · rfl

theorem inReg_recStack (v : List (Fin d)) : InReg lev C (recStack lev C π v) ↔ InReg lev C v := by
  unfold InReg
  rw [length_recStack, take_recStack]

theorem recStack_of_inReg {v : List (Fin d)} (h : InReg lev C v) :
    recStack lev C π v = v.take lev ++ (v.drop lev).map π := ite_eq_left h

theorem recStack_of_not_inReg {v : List (Fin d)} (h : ¬ InReg lev C v) :
    recStack lev C π v = v := ite_eq_right h

/-- Letters of the image: the letters at depth `> lev` of a vertex in the region are permuted. -/
theorem getElem?_recStack (v : List (Fin d)) (i : ℕ) :
    (recStack lev C π v)[i]? = if InReg lev C v ∧ lev ≤ i then (v[i]?).map π else v[i]? := by
  by_cases h : InReg lev C v
  · rw [recStack_of_inReg lev C π h]
    have hl : (v.take lev).length = lev := by rw [List.length_take, min_eq_left h.1]
    by_cases hi : lev ≤ i
    · rw [ite_eq_left ⟨h, hi⟩, List.getElem?_append_right (by omega), hl, List.getElem?_map,
        List.getElem?_drop]
      congr 2; omega
    · rw [ite_eq_right (fun h' => hi h'.2), List.getElem?_append_left (by omega), List.getElem?_take,
        ite_eq_left (by omega)]
  · rw [recStack_of_not_inReg lev C π h, ite_eq_right (fun h' => h h'.1)]

/-- The recolouring is a graph automorphism: it commutes with the steps of the walk, with the
colour of each step changed by `recLetter`. -/
theorem recStack_push (hC : ∀ c, C c → ∀ x, c.getLast? = some x → π x = x)
    (v : List (Fin d)) (a : Fin d) :
    recStack lev C π (push v a) = push (recStack lev C π v) (recLetter lev C π v a) := by
  by_cases hv : InReg lev C v
  · obtain ⟨h1, h2⟩ := hv
    have hvct : v.take lev ++ v.drop lev = v := List.take_append_drop lev v
    have hc : (v.take lev).length = lev := by rw [List.length_take, min_eq_left h1]
    have hrv : recStack lev C π v = v.take lev ++ (v.drop lev).map π :=
      recStack_of_inReg lev C π ⟨h1, h2⟩
    by_cases ht : v.drop lev = []
    · -- `v` is itself a selected vertex of depth `lev`
      have hvl : v.length = lev := by
        have := List.drop_eq_nil_iff.1 ht; omega
      have hvc : v.take lev = v := List.take_of_length_le (le_of_eq hvl)
      rw [hrv, ht, List.map_nil, List.append_nil, hvc]
      by_cases hl : v.getLast? = some a
      · have hnot : ¬ InReg lev C (push v a) := by
          rintro ⟨h, -⟩
          have := length_push_of_last hl
          omega
        rw [recStack_of_not_inReg lev C π hnot, recLetter, ite_eq_right (fun h => hnot h.2)]
      · have hin : InReg lev C (push v a) := by
          refine ⟨by rw [length_push_of_not_last hl]; omega, ?_⟩
          rw [take_push h1 (by rw [length_push_of_not_last hl]; omega)]
          exact h2
        rw [recLetter, ite_eq_left ⟨⟨h1, h2⟩, hin⟩, recStack_of_inReg lev C π hin,
          take_push h1 hin.1, hvc, push_of_not_last hl, List.drop_append_of_le_length h1, ht,
          List.nil_append, List.map_singleton]
        have hl' : v.getLast? ≠ some (π a) := by
          intro h
          have h3 : π (π a) = π a := hC _ (hvc ▸ h2) _ (hvc.symm ▸ h)
          have h4 : π a = a := π.injective h3
          exact hl (h4 ▸ h)
        rw [push_of_not_last hl']
    · -- `v` is strictly below a selected vertex
      have hpush : push v a = v.take lev ++ push (v.drop lev) a := by
        conv_lhs => rw [← hvct]
        exact push_append_of_ne_nil _ ht a
      have hin : InReg lev C (push v a) := by
        have hlen : lev ≤ (push v a).length := by
          rw [hpush, List.length_append, hc]; omega
        exact ⟨hlen, by rw [take_push h1 hlen]; exact h2⟩
      rw [recLetter, ite_eq_left ⟨⟨h1, h2⟩, hin⟩, recStack_of_inReg lev C π hin, take_push h1 hin.1, hrv]
      have hdrop : (push v a).drop lev = push (v.drop lev) a := by
        rw [hpush, List.drop_append_of_le_length (le_of_eq hc.symm),
          List.drop_of_length_le (le_of_eq hc), List.nil_append]
      rw [hdrop, ← push_map, push_append_of_ne_nil _ (by simpa using ht)]
  · have hrl : recLetter lev C π v a = a := by
      rw [recLetter, ite_eq_right (fun h => hv h.1)]
    rw [hrl, recStack_of_not_inReg lev C π hv]
    by_cases hin : InReg lev C (push v a)
    · -- then `push v a` is a selected vertex of depth exactly `lev`
      have hlt : v.length < lev := by
        by_contra hge
        push Not at hge
        exact hv ⟨hge, by rw [← take_push hge hin.1]; exact hin.2⟩
      have hlen : (push v a).length = lev := by
        have := length_push_le v a
        have := hin.1
        omega
      rw [recStack_of_inReg lev C π hin, List.drop_of_length_le (le_of_eq hlen), List.map_nil,
        List.append_nil, List.take_of_length_le (le_of_eq hlen)]
    · rw [recStack_of_not_inReg lev C π hin]

end Recolour

/-- Recolouring by `π` and then by `π⁻¹` is the identity. -/
theorem recStack_symm (lev : ℕ) (C : List (Fin d) → Prop) [DecidablePred C]
    (π : Equiv.Perm (Fin d)) (v : List (Fin d)) :
    recStack lev C π.symm (recStack lev C π v) = v := by
  by_cases h : InReg lev C v
  · have h' := (inReg_recStack lev C π v).2 h
    have hc : (v.take lev).length = lev := by rw [List.length_take, min_eq_left h.1]
    rw [recStack_of_inReg lev C π.symm h', take_recStack, recStack_of_inReg lev C π h,
      List.drop_append_of_le_length (le_of_eq hc.symm), List.drop_of_length_le (le_of_eq hc),
      List.nil_append, List.map_map]
    simp
  · rw [recStack_of_not_inReg lev C π h, recStack_of_not_inReg lev C π.symm h]

/-! ### Common prefix -/

/-- The length of the longest common prefix of two words: the depth of the confluent of the two
vertices. -/
def cpl : List (Fin d) → List (Fin d) → ℕ
  | a :: u, b :: v => if a = b then cpl u v + 1 else 0
  | [], _ => 0
  | _ :: _, [] => 0

theorem cpl_le_left : ∀ u v : List (Fin d), cpl u v ≤ u.length
  | a :: u, b :: v => by
    unfold cpl; split_ifs
    · simpa using cpl_le_left u v
    · simp
  | [], _ => by simp [cpl]
  | _ :: _, [] => by simp [cpl]

theorem cpl_le_right : ∀ u v : List (Fin d), cpl u v ≤ v.length
  | a :: u, b :: v => by
    unfold cpl; split_ifs
    · simpa using cpl_le_right u v
    · simp
  | [], _ => by simp [cpl]
  | _ :: _, [] => by simp [cpl]

theorem take_cpl : ∀ u v : List (Fin d), u.take (cpl u v) = v.take (cpl u v)
  | a :: u, b :: v => by
    unfold cpl; split_ifs with h
    · subst h; simpa using take_cpl u v
    · simp
  | [], _ => by simp [cpl]
  | _ :: _, [] => by simp [cpl]

theorem le_cpl : ∀ {m : ℕ} {u v : List (Fin d)}, m ≤ u.length → m ≤ v.length →
    u.take m = v.take m → m ≤ cpl u v
  | 0, _, _, _, _, _ => Nat.zero_le _
  | m + 1, a :: u, b :: v, h1, h2, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h1 h2
    have := le_cpl h1 h2 h
    simp [cpl, this]
  | m + 1, [], _, h1, _, _ => by simp at h1
  | m + 1, _ :: _, [], _, h2, _ => by simp at h2

/-- The common prefix with `u` only depends on the letters of the other word up to one position
beyond it. -/
theorem cpl_congr_right : ∀ {m : ℕ} {u v v' : List (Fin d)}, cpl u v < m →
    v'.take m = v.take m → cpl u v' = cpl u v
  | _, [], _, _, _, _ => by simp [cpl]
  | 0, _ :: _, _, _, h, _ => by simp at h
  | m + 1, a :: u, [], v', _, h' => by
    cases v' with
    | nil => rfl
    | cons b v' => simp at h'
  | m + 1, a :: u, b :: v, [], _, h' => by simp at h'
  | m + 1, a :: u, b :: v, b' :: v', h, h' => by
    simp only [List.take_succ_cons, List.cons.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    unfold cpl
    split_ifs with hab
    · have : cpl u v < m := by
        unfold cpl at h; rw [ite_eq_left hab] at h; omega
      rw [cpl_congr_right this h']
    · rfl

theorem cpl_map (π : Equiv.Perm (Fin d)) : ∀ u v : List (Fin d),
    cpl (u.map π) (v.map π) = cpl u v
  | a :: u, b :: v => by
    simp only [List.map_cons, cpl, π.injective.eq_iff, cpl_map π u v]
  | [], _ => by simp [cpl]
  | _ :: _, [] => by simp [cpl]

/-- The difference of the alternating sums of two vertices only involves the letters beyond their
common prefix, that is, the colours along the geodesic between them. -/
theorem altSum_sub_altSum (q : Fin d → ℝ) (u v : List (Fin d)) :
    altSum q v - altSum q u =
      ∑ i ∈ Finset.Ico (cpl u v) v.length, (-1 : ℝ) ^ i * lv q v i -
        ∑ i ∈ Finset.Ico (cpl u v) u.length, (-1 : ℝ) ^ i * lv q u i := by
  rw [← altSum_sub_take q v (cpl_le_right u v), ← altSum_sub_take q u (cpl_le_left u v), take_cpl]
  ring

end Kpz.Singlet
