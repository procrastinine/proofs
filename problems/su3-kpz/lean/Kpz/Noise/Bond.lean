import Kpz.Noise.Tensor

/-! Two-site operators on the bonds of the ring (thm:noise-class).

`bondOp j m` places a two-site operator `m` on the bond `(j, j+1)`. This file proves that
`m ↦ bondOp j m` is linear and injective, maps the identity and the two-site permutation to the
identity and to `P_{j,j+1}`, and intertwines the commutator with a total charge:
`[bondOp j m, Q_A] = bondOp j [m, A ⊗ 1 + 1 ⊗ A]`. It also computes the off-diagonal matrix
elements of a translation-invariant sum `Σ_j bondOp j c`: two configurations that differ at the
site `x` are connected only by the two bonds that contain `x`. -/

noncomputable section
open Matrix Finset

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### The neighbour map -/

theorem next_val (j : Fin L) : (next j).val = if j.val + 1 < L then j.val + 1 else 0 := by
  have hj := j.isLt
  unfold next
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : j.val + 1 = L := by omega
    simp [this]

theorem next_ne_self (hL : 2 ≤ L) (j : Fin L) : next j ≠ j := by
  intro h
  have h1 := congrArg Fin.val h
  have hj := j.isLt
  simp only [next_val] at h1
  split_ifs at h1 <;> omega

theorem next_next_ne_self (hL : 3 ≤ L) (j : Fin L) : next (next j) ≠ j := by
  intro h
  have h1 := congrArg Fin.val h
  have hj := j.isLt
  simp only [next_val] at h1
  split_ifs at h1 <;> omega

theorem next_injective : Function.Injective (next : Fin L → Fin L) := by
  intro i j h
  have h1 := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  simp only [next_val] at h1
  apply Fin.ext
  split_ifs at h1 <;> omega

theorem exists_next_eq (x : Fin L) : ∃ y : Fin L, next y = x := by
  have hx := x.isLt
  refine ⟨⟨if x.val = 0 then L - 1 else x.val - 1, by split_ifs <;> omega⟩, ?_⟩
  apply Fin.ext
  rw [next_val]
  simp only []
  split_ifs <;> omega

/-! ### Configurations of two sites -/

theorem vec2_eq_iff {a b a' b' : Fin d} : (![a, b] : Config d 2) = ![a', b'] ↔ a = a' ∧ b = b' :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem vec2_eta (v : Config d 2) : v = ![v 0, v 1] := by
  funext i
  fin_cases i <;> rfl

theorem update_vec2_zero (a b e : Fin d) :
    Function.update (![a, b] : Config d 2) 0 e = ![e, b] := by
  funext i
  fin_cases i <;> simp

theorem update_vec2_one (a b e : Fin d) :
    Function.update (![a, b] : Config d 2) 1 e = ![a, e] := by
  funext i
  fin_cases i <;> simp

theorem vec2_comp_swap (a b : Fin d) : (![a, b] : Config d 2) ∘ Equiv.swap 0 1 = ![b, a] := by
  funext i
  fin_cases i <;> simp

/-! ### One-site operators -/

theorem siteOp_add (x : Fin L) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp x (A + B) : Op d L) = siteOp x A + siteOp x B := by
  ext w w'
  rw [Matrix.add_apply, siteOp_apply, siteOp_apply, siteOp_apply]
  split_ifs <;> simp

theorem siteOp_smul (x : Fin L) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp x (c • A) : Op d L) = c • siteOp x A := by
  ext w w'
  rw [Matrix.smul_apply, siteOp_apply, siteOp_apply]
  split_ifs <;> simp

theorem siteOp_one (x : Fin L) : (siteOp x (1 : Matrix (Fin d) (Fin d) ℂ) : Op d L) = 1 := by
  ext w w'
  rw [siteOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : w = w'
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso
      apply h
      rw [h1, ← h2]
      simp
    · rfl
    · rfl

/-- The matrix unit `|p⟩⟨q|`. -/
def unit (p q : Fin d) : Matrix (Fin d) (Fin d) ℂ := fun a b => if a = p ∧ b = q then 1 else 0

theorem unit_apply (p q a b : Fin d) : unit p q a b = if a = p ∧ b = q then 1 else 0 := rfl

theorem mul_siteOp_unit (x : Fin L) (p q : Fin d) (X : Op d L) (w w' : Config d L) :
    (X * siteOp x (unit p q) : Op d L) w w'
      = if w' x = q then X w (Function.update w' x p) else 0 := by
  rw [mul_siteOp_apply, Finset.sum_eq_single p]
  · rw [unit_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.2 h2
    · exact absurd ⟨rfl, h2⟩ h1
    · simp
  · intro b _ hb
    rw [unit_apply, ite_eq_right (fun h => hb h.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p) h

theorem siteOp_unit_mul (x : Fin L) (p q : Fin d) (X : Op d L) (w w' : Config d L) :
    (siteOp x (unit p q) * X : Op d L) w w'
      = if w x = p then X (Function.update w x q) w' else 0 := by
  rw [siteOp_mul_apply, Finset.sum_eq_single q]
  · rw [unit_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, rfl⟩ h1
    · simp
  · intro b _ hb
    rw [unit_apply, ite_eq_right (fun h => hb h.2), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-! ### Total charges -/

theorem charge_add (A B : Matrix (Fin d) (Fin d) ℂ) :
    (charge L (A + B) : Op d L) = charge L A + charge L B := by
  unfold charge
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => siteOp_add x A B

theorem charge_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (charge L (c • A) : Op d L) = c • charge L A := by
  unfold charge
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => siteOp_smul x c A

theorem charge_one : (charge L (1 : Matrix (Fin d) (Fin d) ℂ) : Op d L) = (L : ℂ) • 1 := by
  unfold charge
  simp only [siteOp_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

/-- The commutator of a two-site operator with the matrix unit charge, entry by entry. -/
theorem comm_charge_unit_apply (m : Op d 2) (p q a b a' b' : Fin d) :
    (m * charge 2 (unit p q) - charge 2 (unit p q) * m : Op d 2) ![a, b] ![a', b']
      = (if a' = q then m ![a, b] ![p, b'] else 0) + (if b' = q then m ![a, b] ![a', p] else 0)
        - (if a = p then m ![q, b] ![a', b'] else 0)
        - (if b = p then m ![a, q] ![a', b'] else 0) := by
  unfold charge
  rw [Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.add_apply, mul_siteOp_unit, mul_siteOp_unit, siteOp_unit_mul, siteOp_unit_mul,
    update_vec2_zero, update_vec2_one, update_vec2_zero, update_vec2_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (sub_sub _ _ _).symm

/-! ### Operators on a bond -/

theorem bondOp_apply (j : Fin L) (m : Op d 2) (w w' : Config d L) :
    bondOp j m w w' = if ∀ x, x ≠ j → x ≠ next j → w x = w' x
      then m ![w j, w (next j)] ![w' j, w' (next j)] else 0 := rfl

theorem bondOp_add (j : Fin L) (m m' : Op d 2) :
    (bondOp j (m + m') : Op d L) = bondOp j m + bondOp j m' := by
  ext w w'
  rw [Matrix.add_apply, bondOp_apply, bondOp_apply, bondOp_apply]
  split_ifs <;> simp

theorem bondOp_sub (j : Fin L) (m m' : Op d 2) :
    (bondOp j (m - m') : Op d L) = bondOp j m - bondOp j m' := by
  ext w w'
  rw [Matrix.sub_apply, bondOp_apply, bondOp_apply, bondOp_apply]
  split_ifs <;> simp

theorem bondOp_smul (j : Fin L) (c : ℂ) (m : Op d 2) :
    (bondOp j (c • m) : Op d L) = c • bondOp j m := by
  ext w w'
  rw [Matrix.smul_apply, bondOp_apply, bondOp_apply]
  split_ifs <;> simp

theorem bondOp_one (j : Fin L) : (bondOp j (1 : Op d 2) : Op d L) = 1 := by
  ext w w'
  rw [bondOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : w = w'
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso
      apply h
      funext x
      obtain ⟨h3, h4⟩ := vec2_eq_iff.1 h2
      by_cases hx : x = j
      · rw [hx]; exact h3
      by_cases hx' : x = next j
      · rw [hx']; exact h4
      exact h1 x hx hx'
    · rfl
    · rfl

theorem bondOp_swap (j : Fin L) : (bondOp j (swapOp 0 1 : Op d 2) : Op d L) = bondSwap j := by
  ext w w'
  unfold bondSwap
  rw [bondOp_apply, swapOp_apply, swapOp_apply, vec2_comp_swap]
  by_cases h : w' = w ∘ Equiv.swap j (next j)
  · rw [ite_eq_left h, ite_eq_left, ite_eq_left]
    · rw [h]
      simp
    · intro x hx hx'
      rw [h]
      simp [Equiv.swap_apply_of_ne_of_ne hx hx']
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso
      apply h
      obtain ⟨h3, h4⟩ := vec2_eq_iff.1 h2
      funext x
      by_cases hx : x = j
      · rw [hx]; simpa using h3
      by_cases hx' : x = next j
      · rw [hx']; simpa using h4
      simp [Equiv.swap_apply_of_ne_of_ne hx hx', h1 x hx hx']
    · rfl
    · rfl

theorem bondOp_eq_zero (hL : 2 ≤ L) (j : Fin L) {m : Op d 2} (h : (bondOp j m : Op d L) = 0) :
    m = 0 := by
  ext v v'
  have hne := next_ne_self hL j
  have h1 := congrFun (congrFun h fun x => if x = j then v 0 else if x = next j then v 1 else v 0)
    fun x => if x = j then v' 0 else if x = next j then v' 1 else v 0
  rw [bondOp_apply, ite_eq_left] at h1
  · simp only [ite_true, ite_eq_right hne] at h1
    rw [← vec2_eta, ← vec2_eta] at h1
    exact h1
  · intro x hx hx'
    simp [hx, hx']

/-! ### Products with one-site operators -/

theorem bondOp_mul_siteOp_far (j x : Fin L) (hx : x ≠ j) (hx' : x ≠ next j) (m : Op d 2)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (bondOp j m * siteOp x A : Op d L) = siteOp x A * bondOp j m := by
  ext w w'
  rw [mul_siteOp_apply, siteOp_mul_apply, Finset.sum_eq_single (w x), Finset.sum_eq_single (w' x)]
  · have hcond : (∀ y, y ≠ j → y ≠ next j → w y = Function.update w' x (w x) y) ↔
        (∀ y, y ≠ j → y ≠ next j → Function.update w x (w' x) y = w' y) := by
      constructor
      · intro h y hy hy'
        by_cases hyx : y = x
        · rw [hyx]; simp
        · have := h y hy hy'
          rw [Function.update_of_ne hyx] at this ⊢
          exact this
      · intro h y hy hy'
        by_cases hyx : y = x
        · rw [hyx]; simp
        · have := h y hy hy'
          rw [Function.update_of_ne hyx] at this ⊢
          exact this
    rw [bondOp_apply, bondOp_apply, Function.update_of_ne (Ne.symm hx),
      Function.update_of_ne (Ne.symm hx'), Function.update_of_ne (Ne.symm hx),
      Function.update_of_ne (Ne.symm hx')]
    simp only [hcond]
    rw [mul_comm]
  · intro a _ ha
    rw [bondOp_apply, ite_eq_right, mul_zero]
    intro h
    have := h x hx hx'
    rw [Function.update_self] at this
    exact ha this
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [bondOp_apply, ite_eq_right, zero_mul]
    intro h
    have := h x hx hx'
    rw [Function.update_self] at this
    exact ha this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem agree_update_right (j x : Fin L) (hx : x = j ∨ x = next j) (w w' : Config d L)
    (a : Fin d) :
    (∀ y, y ≠ j → y ≠ next j → w y = Function.update w' x a y) ↔
      (∀ y, y ≠ j → y ≠ next j → w y = w' y) := by
  have key : ∀ y, y ≠ j → y ≠ next j → Function.update w' x a y = w' y := by
    intro y hy hy'
    apply Function.update_of_ne
    rintro rfl
    rcases hx with h | h
    · exact hy h
    · exact hy' h
  constructor
  · intro h y hy hy'
    rw [← key y hy hy']
    exact h y hy hy'
  · intro h y hy hy'
    rw [key y hy hy']
    exact h y hy hy'

theorem agree_update_left (j x : Fin L) (hx : x = j ∨ x = next j) (w w' : Config d L)
    (a : Fin d) :
    (∀ y, y ≠ j → y ≠ next j → Function.update w x a y = w' y) ↔
      (∀ y, y ≠ j → y ≠ next j → w y = w' y) := by
  have key : ∀ y, y ≠ j → y ≠ next j → Function.update w x a y = w y := by
    intro y hy hy'
    apply Function.update_of_ne
    rintro rfl
    rcases hx with h | h
    · exact hy h
    · exact hy' h
  constructor
  · intro h y hy hy'
    rw [← key y hy hy']
    exact h y hy hy'
  · intro h y hy hy'
    rw [key y hy hy']
    exact h y hy hy'

theorem bondOp_mul_siteOp_left (hL : 2 ≤ L) (j : Fin L) (m : Op d 2)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (bondOp j m * siteOp j A : Op d L) = bondOp j (m * siteOp 0 A) := by
  have hne := next_ne_self hL j
  ext w w'
  rw [mul_siteOp_apply, bondOp_apply, mul_siteOp_apply]
  simp only [bondOp_apply, agree_update_right j j (Or.inl rfl), Function.update_self,
    Function.update_of_ne hne, update_vec2_zero, Matrix.cons_val_zero]
  split_ifs <;> simp

theorem bondOp_mul_siteOp_right (hL : 2 ≤ L) (j : Fin L) (m : Op d 2)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (bondOp j m * siteOp (next j) A : Op d L) = bondOp j (m * siteOp 1 A) := by
  have hne := next_ne_self hL j
  ext w w'
  rw [mul_siteOp_apply, bondOp_apply, mul_siteOp_apply]
  simp only [bondOp_apply, agree_update_right j (next j) (Or.inr rfl), Function.update_self,
    Function.update_of_ne hne.symm, update_vec2_one, Matrix.cons_val_one]
  split_ifs <;> simp

theorem siteOp_mul_bondOp_left (hL : 2 ≤ L) (j : Fin L) (m : Op d 2)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp j A * bondOp j m : Op d L) = bondOp j (siteOp 0 A * m) := by
  have hne := next_ne_self hL j
  ext w w'
  rw [siteOp_mul_apply, bondOp_apply, siteOp_mul_apply]
  simp only [bondOp_apply, agree_update_left j j (Or.inl rfl), Function.update_self,
    Function.update_of_ne hne, update_vec2_zero, Matrix.cons_val_zero]
  split_ifs <;> simp

theorem siteOp_mul_bondOp_right (hL : 2 ≤ L) (j : Fin L) (m : Op d 2)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp (next j) A * bondOp j m : Op d L) = bondOp j (siteOp 1 A * m) := by
  have hne := next_ne_self hL j
  ext w w'
  rw [siteOp_mul_apply, bondOp_apply, siteOp_mul_apply]
  simp only [bondOp_apply, agree_update_left j (next j) (Or.inr rfl), Function.update_self,
    Function.update_of_ne hne.symm, update_vec2_one, Matrix.cons_val_one]
  split_ifs <;> simp

/-- The commutator of an operator on a bond with a total charge is the operator on that bond
given by the two-site commutator: `[𝖲^j m, Q_A] = 𝖲^j [m, A ⊗ 1 + 1 ⊗ A]`. -/
theorem bondOp_comm_charge (hL : 2 ≤ L) (j : Fin L) (m : Op d 2)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (bondOp j m * charge L A - charge L A * bondOp j m : Op d L)
      = bondOp j (m * charge 2 A - charge 2 A * m) := by
  have hne := next_ne_self hL j
  unfold charge
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add j (next j) hne.symm, Fin.sum_univ_two, bondOp_mul_siteOp_left hL,
    bondOp_mul_siteOp_right hL, siteOp_mul_bondOp_left hL, siteOp_mul_bondOp_right hL,
    Matrix.mul_add, Matrix.add_mul, ← bondOp_sub, ← bondOp_sub, ← bondOp_add]
  · congr 1
    abel
  · rintro x ⟨hx, hx'⟩
    rw [bondOp_mul_siteOp_far j x hx hx', sub_self]

/-! ### Translation-invariant sums of bond operators -/

/-- Two configurations that differ at the site `y + 1` are connected by the sum
`Σ_j 𝖲^j c` only through the bonds `(y, y+1)` and `(y+1, y+2)`. -/
theorem sum_bondOp_apply (hL : 2 ≤ L) (c : Op d 2) (y : Fin L) (w w' : Config d L)
    (h : w (next y) ≠ w' (next y)) :
    (∑ j : Fin L, bondOp j c : Op d L) w w' = bondOp y c w w' + bondOp (next y) c w w' := by
  rw [Matrix.sum_apply]
  refine Fintype.sum_eq_add y (next y) (next_ne_self hL y).symm ?_
  rintro j ⟨hj, hj'⟩
  rw [bondOp_apply, ite_eq_right]
  intro hag
  exact h (hag (next y) (Ne.symm hj') fun e => hj (next_injective e).symm)

theorem sum_bondOp_zero_both (hL : 3 ≤ L) (c : Op d 2)
    (hc : (∑ j : Fin L, bondOp j c : Op d L) = 0) {a b a' b' : Fin d} (ha : a ≠ a')
    (hb : b ≠ b') : c ![a, b] ![a', b'] = 0 := by
  let y : Fin L := ⟨0, by omega⟩
  have h1 := next_ne_self (by omega) y
  have h2 := next_ne_self (by omega) (next y)
  have h3 := next_next_ne_self hL y
  set w : Config d L := fun z => if z = next y then a else if z = next (next y) then b else a
    with hw
  set w' : Config d L := fun z => if z = next y then a' else if z = next (next y) then b' else a
    with hw'
  have hx : w (next y) ≠ w' (next y) := by simp [hw, hw', ha]
  have key := sum_bondOp_apply (by omega) c y w w' hx
  rw [hc, Matrix.zero_apply, bondOp_apply, ite_eq_right, zero_add, bondOp_apply, ite_eq_left] at key
  · simpa [hw, hw', h2] using key.symm
  · intro x hx1 hx2
    simp [hw, hw', hx1, hx2]
  · intro hag
    have := hag (next (next y)) h3 h2
    simp [hw, hw', h2, hb] at this

theorem sum_bondOp_zero_one (hL : 3 ≤ L) (c : Op d 2)
    (hc : (∑ j : Fin L, bondOp j c : Op d L) = 0) (a e : Fin d) {b b' : Fin d} (hb : b ≠ b') :
    c ![a, b] ![a, b'] + c ![b, e] ![b', e] = 0 := by
  let y : Fin L := ⟨0, by omega⟩
  have h1 := next_ne_self (by omega) y
  have h2 := next_ne_self (by omega) (next y)
  have h3 := next_next_ne_self hL y
  set w : Config d L := fun z => if z = next y then b else if z = next (next y) then e else a
    with hw
  set w' : Config d L := fun z => if z = next y then b' else if z = next (next y) then e else a
    with hw'
  have hx : w (next y) ≠ w' (next y) := by simp [hw, hw', hb]
  have key := sum_bondOp_apply (by omega) c y w w' hx
  rw [hc, Matrix.zero_apply, bondOp_apply, ite_eq_left, bondOp_apply, ite_eq_left] at key
  · simpa [hw, hw', h1.symm, h2, h3.symm] using key.symm
  · intro x hx1 hx2
    simp [hw, hw', hx1, hx2]
  · intro x hx1 hx2
    simp [hw, hw', hx2]

/-- A translation-invariant sum of bond operators is diagonal when the two-site operator has
no matrix element changing both colours and its matrix elements changing one colour cancel
between the two bonds that contain the site. -/
theorem sum_bondOp_apply_eq_zero (hL : 3 ≤ L) (c : Op d 2)
    (h1 : ∀ a b a' b' : Fin d, a ≠ a' → b ≠ b' → c ![a, b] ![a', b'] = 0)
    (h2 : ∀ a b b' e : Fin d, b ≠ b' → c ![a, b] ![a, b'] + c ![b, e] ![b', e] = 0)
    (w w' : Config d L) (hne : w ≠ w') : (∑ j : Fin L, bondOp j c : Op d L) w w' = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  obtain ⟨y, rfl⟩ := exists_next_eq x
  have n1 := next_ne_self (by omega) y
  have n2 := next_ne_self (by omega) (next y)
  have n3 := next_next_ne_self hL y
  rw [sum_bondOp_apply (by omega) c y w w' hx, bondOp_apply, bondOp_apply]
  by_cases hy : w y = w' y
  · by_cases hz : w (next (next y)) = w' (next (next y))
    · have hiff : (∀ x, x ≠ y → x ≠ next y → w x = w' x) ↔
          (∀ x, x ≠ next y → x ≠ next (next y) → w x = w' x) := by
        constructor
        · intro h x hx1 _
          by_cases hxy : x = y
          · rw [hxy]; exact hy
          · exact h x hxy hx1
        · intro h x _ hx2
          by_cases hxz : x = next (next y)
          · rw [hxz]; exact hz
          · exact h x hx2 hxz
      by_cases hag : ∀ x, x ≠ y → x ≠ next y → w x = w' x
      · rw [ite_eq_left hag, ite_eq_left (hiff.1 hag), hy, hz]
        exact h2 _ _ _ _ hx
      · rw [ite_eq_right hag, ite_eq_right fun h => hag (hiff.2 h), add_zero]
    · rw [ite_eq_right fun h => hz (h _ n3 n2), zero_add]
      split_ifs
      · exact h1 _ _ _ _ hx hz
      · rfl
  · have hnag : ¬ ∀ x, x ≠ next y → x ≠ next (next y) → w x = w' x :=
      fun h => hy (h _ n1.symm n3.symm)
    rw [ite_eq_right hnag, add_zero]
    split_ifs
    · exact h1 _ _ _ _ hy hx
    · rfl

end Kpz.Noise
