import Kpz.Profile.ScatterWeightQuadratic
import Kpz.Profile.ScatterTwoEigenvalues

/-!
# Two levels of the highest weight

Before the first change every diagonal eigenvalue equals the
positive radius. At and beyond that change the quadratic equation
has only one root compatible with dominance. These are exactly the
two levels of a centered rectangular highest weight.
-/

noncomputable section

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {d : ℕ}

def centeredWeight (n a : ℕ) (i : Fin d) : ℂ :=
  if i.val < a then (n:ℂ)/2 else (a:ℂ) - (n:ℂ)/2

namespace WeightEquation

variable {w : Fin d → ℂ} {r : ℂ} (h : WeightEquation w r)

include h in
lemma two_levels [NeZero d] (hr : 0 ≤ r.re)
    (hd : ∀ i j, i < j → (w j).re ≤ (w i).re) {p : Fin d} (hp : w p ≠ r)
    (hmin : ∀ j < p, w j = r) (i : Fin d) :
    w i = if i < p then r else (p.val:ℂ) - r := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i < p
    · rw [ite_eq_left hi, hmin i hi]
    rw [ite_eq_right hi]
    rcases h.next (le_of_not_gt hi) ih with he | he
    · exact he
    rcases (le_of_not_gt hi).eq_or_lt with hij | hij
    · subst i
      exact (hp (by simpa using he)).elim
    have ht : (p.val:ℝ) < i.val := by exact_mod_cast (show p.val < i.val from hij)
    have hw := h.upper hr hd i
    rw [he, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_re] at hw
    linarith

lemma shape [NeZero d] {n : ℕ} (h : WeightEquation w ((n:ℂ)/2))
    (hd : ∀ i j, i < j → (w j).re ≤ (w i).re) :
    ∃ a, a ≤ d ∧ a ≤ n ∧ w = centeredWeight n a := by
  let r := (n:ℂ)/2
  have hr : 0 ≤ r.re := by simp [r]; positivity
  by_cases he : ∃ p, w p ≠ r
  · let L := univ.filter (fun p => w p ≠ r)
    have hl : L.Nonempty := he.imp fun p hp => mem_filter.mpr ⟨mem_univ p, hp⟩
    let p := L.min' hl
    have hp : w p ≠ r := (mem_filter.mp (L.min'_mem hl)).2
    have hmin (j : Fin d) (hj : j < p) : w j = r := by
      by_contra hn
      exact hj.not_ge (L.min'_le _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
    have hc := h.two_levels hr hd hp hmin
    have hb := h.upper hr hd p
    rw [hc p, ite_eq_right (lt_irrefl _)] at hb
    have hpn : (p.val:ℝ) ≤ n := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re] at hb
      linarith
    refine ⟨p.val, p.isLt.le, by exact_mod_cast hpn, ?_⟩
    funext i
    exact hc i
  push Not at he
  refine ⟨min d n, min_le_left _ _, min_le_right _ _, ?_⟩
  funext i
  rw [he i, centeredWeight]
  by_cases hi : i.val < min d n
  · rw [ite_eq_left hi]
  rw [ite_eq_right hi, min_eq_right (show n ≤ d by omega)]
  unfold r
  ring

end WeightEquation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [NeZero d] {a s n : ℕ}
  {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)} {v : ι → ℂ} {w : Fin d → ℂ}

lemma Extremal.rectangular (h : Extremal X v w) (hx : Brackets X X) (hh : Xᴴ = X)
    (hv : v ≠ 0) (hq : X * X = (((n:ℂ)/2)^2) • 1) :
    ∃ a, a ≤ d ∧ a ≤ n ∧ Extremal X v (centeredWeight n a) := by
  obtain ⟨a,ha,hb,rfl⟩ := (h.weight_equation hx hv hq).shape (fun _ _ => h.dominant hx hh hv)
  exact ⟨a,ha,hb,h⟩

omit [NeZero d] in
lemma centeredWeight_rect (a s : ℕ) (i : Fin d) :
    centeredWeight (s+a) a i = ((level a s i - ((s:ℝ) - a)/2 : ℝ) : ℂ) := by
  rw [centeredWeight, level]
  split_ifs <;> push_cast <;> ring

end Kpz.Profile.Scatter
