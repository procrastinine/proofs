import Kpz.Profile.ScatterPairContent

/-!
# Integer weights and the degree of a creation word

The number of transfers equals the occupation outside the first
block of colors. Each such occupation is at most the width. This
bounds the degree needed to express the action of an intertwiner
on the whole rectangular module from its action on one vector.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

lemma level_integral (a s : ℕ) (i : Fin d) : ∃ n : ℤ, level a s i = (n:ℝ) := by
  by_cases hi : i.val < a
  · exact ⟨s, by simp [level, hi]⟩
  · exact ⟨0, by simp [level, hi]⟩

lemma create_integral (i : Fin d) (L : List (Transfer d a)) :
    ∃ n : ℤ, R.X i i *ᵥ R.create L = ((n:ℝ):ℂ) • R.create L := by
  induction L with
  | nil =>
    obtain ⟨n,hn⟩ := level_integral a s i
    exact ⟨n, by rw [R.create_nil, ← hn]; exact R.toPrimitive.highest.diag i⟩
  | cons p L ih =>
    obtain ⟨n,hn⟩ := ih
    have he : ∃ m : ℤ, change p i = m := by
      refine ⟨(if i = p.dst then 1 else 0) - (if i = p.src then 1 else 0), ?_⟩
      simp [change, apply_ite (Int.cast : ℤ → ℝ)]
    obtain ⟨m,hm⟩ := he
    exact ⟨n+m, by rw [R.create_cons, Int.cast_add, ← hm]; exact R.step_eigen p i hn⟩

def arrivals (i : Fin d) : List (Transfer d a) → ℕ
  | [] => 0
  | p :: L => (if i = p.dst then 1 else 0) + arrivals i L

lemma sum_arrivals (L : List (Transfer d a)) :
    ∑ i, arrivals i L = L.length := by
  induction L with
  | nil => simp [arrivals]
  | cons p L ih => simp [arrivals, sum_add_distrib, ih, add_comm]

lemma arrivals_inside (i : Fin d) (hi : i.val < a) (M : List (Transfer d a)) :
    arrivals i M = 0 := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    have h : i ≠ p.dst := fun e => hi.not_ge (e.symm ▸ p.outside)
    simp [arrivals, h, ih]

lemma arrivals_diagonal (i : Fin d) (hi : a ≤ i.val) (M : List (Transfer d a)) :
    R.X i i *ᵥ R.create M = ((arrivals i M:ℝ):ℂ) • R.create M := by
  induction M with
  | nil => simp [arrivals, R.create_nil, R.hw.outside i hi]
  | cons p M ih =>
    have h : i ≠ p.src := fun e => hi.not_gt (e.symm ▸ p.inside)
    rw [R.create_cons, R.step_eigen p i ih, arrivals, Nat.cast_add, add_comm]
    simp [change, h, apply_ite (Nat.cast : ℕ → ℝ)]

lemma arrivals_bound (ha : a ≤ d) (i : Fin d)
    (L : List (Transfer d a)) (hv : R.create L ≠ 0) : arrivals i L ≤ s := by
  rcases lt_or_ge i.val a with hi | hi
  · rw [arrivals_inside i hi L]
    exact Nat.zero_le _
  exact_mod_cast R.occupation_upper ha i hv (R.arrivals_diagonal i hi L)

lemma length_bound (ha : a ≤ d) {L : List (Transfer d a)} (hv : R.create L ≠ 0) :
    L.length ≤ d*s := by
  rw [← sum_arrivals]
  simpa using sum_le_sum (s := univ) fun i _ => R.arrivals_bound ha i L hv

lemma Leading.integral {R : RectangleModule ι d a s} {F : (ι → ℂ) →ₗ[ℂ] ℂ}
    {w : Fin d → ℝ} (h : Leading R F w) (i : Fin d) : ∃ n : ℤ, w i = n := by
  obtain ⟨L,hL⟩ := R.creation_test h.nonzero
  obtain ⟨n,hn⟩ := R.create_integral i L
  obtain ⟨m,hm⟩ := level_integral a s i
  exact ⟨m+n, by rw [h.weight i _ _ hL hn, hm, Int.cast_add]⟩

end Kpz.Profile.Scatter.RectangleModule
