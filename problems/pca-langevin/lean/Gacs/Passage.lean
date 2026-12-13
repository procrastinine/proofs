import Gacs.FlipDynamics

/-!
# A finite classical calculation on the transient configurations

If the active updates decrease a rank and a function with unit negative
drift is bounded by `T`, the classical equation has a diagonal corrector
of mass at most `2T`. The construction is a recursion that waits for the
next active clock and averages over its possible positions.
-/

open Finset

noncomputable section

namespace Gacs.Readout.Model

variable {X I R : Type*} [Fintype X] [Fintype I] [Fintype R]
  [DecidableEq X] [DecidableEq I]

/-- A vector supported on diagonal matrix elements. -/
def Diag (v : State X I) := ∀ a, v a ≠ 0 → a.1 = ∅

def size (v : State X I) := mass (fun _ => 1) v

omit [Fintype X] [Fintype I] in
theorem diag_plain (x : X) : Diag (I := I) (plain x) := by
  intro a ha
  by_contra he
  have h : a ≠ (∅,x) := fun h => he (congrArg Prod.fst h)
  exact ha (Pi.single_eq_of_ne h _)

omit [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] in
theorem Diag.sub {v u : State X I} (hv : Diag v) (hu : Diag u) : Diag (v - u) := by
  intro a ha
  by_contra he
  have h₁ : v a = 0 := by by_contra hn; exact he (hv a hn)
  have h₂ : u a = 0 := by by_contra hn; exact he (hu a hn)
  exact ha (by simp [h₁,h₂])

omit [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] in
theorem Diag.add {v u : State X I} (hv : Diag v) (hu : Diag u) : Diag (v + u) := by
  intro a ha
  by_contra he
  have h₁ : v a = 0 := by by_contra hn; exact he (hv a hn)
  have h₂ : u a = 0 := by by_contra hn; exact he (hu a hn)
  exact ha (by simp [h₁,h₂])

omit [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] in
theorem Diag.smul {v : State X I} (hv : Diag v) (c : ℝ) : Diag (c • v) := by
  intro a ha
  exact hv a (fun he => ha (by simp [he]))

omit [Fintype X] [Fintype I] [Fintype R] [DecidableEq X] [DecidableEq I] in
theorem diag_sum {s : Finset R} {v : R → State X I} (h : ∀ j ∈ s, Diag (v j)) :
    Diag (∑ j ∈ s, v j) := by
  intro a ha
  by_contra he
  rw [Finset.sum_apply] at ha
  exact ha (sum_eq_zero fun j hj => by by_contra hh; exact he (h j hj a hh))

theorem size_plain (x : X) : size (I := I) (plain x) = 1 := mass_atom _ _

omit [DecidableEq X] in
theorem Diag.mass_eq {v : State X I} (hv : Diag v) (h r : ℝ) :
    massW h r v = size v := by
  unfold massW size mass
  apply sum_congr rfl
  intro a _
  by_cases ha : v a = 0
  · simp [ha]
  · simp [cost,hv a ha]

variable (m : Model X I R) {h r : ℝ}

/-- The field costs order `h²` on a diagonal input in the weighted norm. -/
theorem field_diag (hh : 0 ≤ h) (hr : m.Reads r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1)
    {v : State X I} (hv : Diag v) :
    massW h r (h • m.field v) ≤ 4 * rate (Fintype.card I) h r * size v := by
  conv => lhs; rw [← atom_decomp v, map_sum, Finset.smul_sum]
  apply (mass_sum (cost_nonneg hh hr.positive) ..).trans
  rw [size, mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : v a = 0
  · simp [ha]
  · rw [map_smul, smul_comm h, mass_scale, one_mul]
    have h₁ : a = (∅,a.2) := Prod.ext (hv a ha) rfl
    have he : massW h r (h • m.field (atom a)) ≤ 4 * rate (Fintype.card I) h r := by
      rw [h₁]
      exact m.field_plain_bound hh hr hs a.2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

/-- A classical Poisson equation for evolution from `x` to `y`. -/
def Passage (x y : X) (T : ℝ) : Prop := ∃ v : State X I,
  Diag v ∧ size v ≤ 2*T ∧ m.ideal v = plain y - plain x

theorem passage_self (x : X) {T : ℝ} (h : 0 ≤ T) : m.Passage x x T := by
  exact ⟨0, fun _ ha => False.elim (ha rfl), by simp [size,h], by simp⟩

theorem Passage.mono {m : Model X I R} {x y : X} {S T : ℝ}
    (h : m.Passage x y S) (hs : S ≤ T) : m.Passage x y T := by
  obtain ⟨u,hu,hb,he⟩ := h
  exact ⟨u,hu,by linarith,he⟩


def active (x : X) : Finset R :=
  univ.filter fun j => m.write j x ≠ x

theorem ideal_plain (x : X) :
    m.ideal (plain x) = ∑ j ∈ m.active x, (plain (m.write j x) - plain x) := by
  unfold plain
  rw [ideal_atom]
  have he : (∑ j : R, (atom (∅,m.write j x) - atom (∅,x) : State X I)) =
      ∑ j ∈ m.active x, (atom (∅,m.write j x) - atom (∅,x) : State X I) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [active,mem_filter,mem_univ,true_and,not_not] at hi
    rw [hi,sub_self]
  rw [← he, sum_sub_distrib, jump, m.all, sum_const, card_univ, Nat.cast_smul_eq_nsmul]

theorem passage_step {x y : X} {T : X → ℝ}
    (hy : ∀ j, m.write j y = y)
    (hd : 1 + ∑ j ∈ m.active x, T (m.write j x) ≤ (m.active x).card * T x)
    (hr : ∀ j ∈ m.active x, m.Passage (m.write j x) y (T (m.write j x))) :
    m.Passage x y (T x) := by
  have hs : (m.active x).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hd
    norm_num at hd
  let s := m.active x
  let k : ℝ := s.card
  have hk : 0 < k := by unfold k s; exact_mod_cast card_pos.mpr hs
  have H : ∀ j : R, ∃ v : State X I, j ∈ s → Diag v ∧ size v ≤ 2*T (m.write j x) ∧
      m.ideal v = plain y - plain (m.write j x) := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨v,hv⟩ := hr j hj
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => False.elim (hj h)⟩
  choose v hv using H
  let u : State X I := plain x - plain y + ∑ j ∈ s, v j
  refine ⟨k⁻¹ • u, ((diag_plain x).sub (diag_plain y) |>.add
    (diag_sum (fun j hj => (hv j hj).1))).smul _, ?_, ?_⟩
  · have h₁ : size (plain (I := I) x - plain y) ≤ 2 :=
      (mass_sub (fun _ => zero_le_one) ..).trans (by
        change size (plain (I := I) x) + size (plain (I := I) y) ≤ 2
        rw [size_plain,size_plain]
        norm_num)
    have h₂ : size (∑ j ∈ s, v j) ≤ 2 * ∑ j ∈ s, T (m.write j x) := by
      apply (mass_sum (fun _ => zero_le_one) ..).trans
      rw [Finset.mul_sum]
      exact sum_le_sum fun j hj => (hv j hj).2.1
    have h₃ : size u ≤ size (plain (I := I) x - plain y) + size (∑ j ∈ s, v j) :=
      mass_add (fun _ => zero_le_one) ..
    change 1 + ∑ j ∈ s, T (m.write j x) ≤ k * T x at hd
    rw [size, mass_smul _ _ (inv_nonneg.mpr hk.le), inv_mul_le_iff₀ hk]
    change size u ≤ _
    linarith
  · have he : m.ideal u = k • (plain y - plain x) := by
      unfold u
      rw [map_add, map_sub, m.ideal_still hy, sub_zero, m.ideal_plain, map_sum]
      change (∑ j ∈ s, _) + (∑ j ∈ s, _) = _
      rw [← sum_add_distrib]
      calc
        _ = ∑ _j ∈ s, (plain y - plain x : State X I) := by
          refine sum_congr rfl fun j hj => ?_
          rw [(hv j hj).2.2]
          abel
        _ = _ := by rw [sum_const]; exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
    rw [LinearMap.map_smul_of_tower, he, inv_smul_smul₀ hk.ne']

/-- A rank establishes the recursion. Only the drift, not the largest
possible rank, determines the bound on the passage time. -/
theorem passage {y : X} (hy : ∀ j, m.write j y = y)
    (P : X → Prop) (rank : X → ℕ) (T : X → ℝ)
    (ht : 0 ≤ T y)
    (hd : ∀ x, P x → x ≠ y →
      1 + ∑ j ∈ m.active x, T (m.write j x) ≤ (m.active x).card * T x)
    (hn : ∀ x, P x → x ≠ y → ∀ j ∈ m.active x,
      P (m.write j x) ∧ rank (m.write j x) < rank x)
    (x : X) (hx : P x) : m.Passage x y (T x) := by
  induction x using (measure rank).wf.induction with
  | h x ih =>
    by_cases he : x = y
    · subst x
      exact m.passage_self _ ht
    apply m.passage_step hy (hd x hx he)
    intro j hj
    have hh := hn x hx he j hj
    exact ih _ hh.2 hh.1

end Gacs.Readout.Model
