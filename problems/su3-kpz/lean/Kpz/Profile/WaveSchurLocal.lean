module

public import Kpz.Profile.WaveSchurZoom

/-!
# Uniform control near a point from convergence along moving sites
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Zoom

variable {ι : Type*} {A : Zoom ι} {x y : ℝ}
  {n m : ι → ℕ} {f g : ι → ℕ → ℝ} {F G : ℝ → ℝ}


/-- If a condition holds along all moving sites converging to x, then on
a fixed neighborhood of x it holds simultaneously at every grid point.
We select the nearest failing site on each mesh to prove this. -/
theorem local_of_track (P : ι → ℕ → Prop)
    (h : ∀ n, A.Track x n → ∀ᶠ i in A.U, P i (n i)) :
    ∃ r > 0, ∀ᶠ i in A.U, ∀ j, |(A.grid i).s j - x| < r → P i j := by
  classical
  have sel (i : ι) : ∃ j, ∀ k, ¬ P i k →
      ¬ P i j ∧ |(A.grid i).s j - x| ≤ |(A.grid i).s k - x| := by
    by_cases ht : {k | ¬ P i k}.Nonempty
    · have hu : Tendsto (fun k => |(A.grid i).s k - x|) cofinite atTop := by
        rw [Nat.cofinite_eq_atTop]
        apply tendsto_atTop.2
        intro b
        filter_upwards [(A.grid i).goes_right.eventually (eventually_ge_atTop (b+x))] with k hk
        exact (le_sub_iff_add_le.mpr hk).trans (le_abs_self _)
      obtain ⟨j,hj,hm⟩ := Tendsto.exists_within_forall_le ht hu
      exact ⟨j,fun k hk => ⟨hj,hm k hk⟩⟩
    exact ⟨0,fun k hk => (ht ⟨k,hk⟩).elim⟩
  choose j hj using sel
  by_contra! h₀
  have hb (r : ℝ) (hr : 0 < r) :
      ∀ᶠ i in A.U, ¬ P i (j i) ∧ |(A.grid i).s (j i)-x| < r := by
    have ha := h₀ r hr
    filter_upwards [ha] with i hi
    obtain ⟨k,hk,hp⟩ := hi
    exact ⟨(hj i k hp).1,(hj i k hp).2.trans_lt hk⟩
  have hn : A.Track x j := Metric.tendsto_nhds.mpr fun r hr =>
    (hb r hr).mono (fun i hi => by rw [Real.dist_eq]; exact hi.2)
  obtain ⟨i,hi,hw⟩ := ((h j hn).and (hb 1 zero_lt_one)).exists
  exact hw.1 hi

/-- A bound on the discrete derivative gives a bound between any two
sites, allowing a linear function to be subtracted first. -/
private lemma forward (M : Mesh) (f : ℕ → ℝ) (c d x r : ℝ) {i k : ℕ}
    (hi : |M.s i - x| < r) (hk : |M.s (i+k) - x| < r)
    (h : ∀ j, |M.s j - x| < r → |(f (j+1)-f j)/M.h - d| ≤ c) :
    |f (i+k) - f i - d*(M.s (i+k)-M.s i)| ≤ c*(M.s (i+k)-M.s i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : |M.s (i+k) - x| < r := by
      have ha := M.increases.monotone (Nat.le_add_right i k)
      have hb := M.increases (show i+k < i+k.succ by omega)
      rw [abs_lt] at hi hk ⊢
      constructor <;> linarith only [hi,hk,ha,hb]
    have he := h _ hp
    rw [div_sub' M.pos.ne',abs_div,abs_of_pos M.pos,div_le_iff₀ M.pos] at he
    have hu := ih hp
    rw [Nat.add_succ,M.step,abs_le]
    rw [abs_le] at he hu
    constructor <;> linarith only [he,hu]

lemma telescope {r c d : ℝ} {i j : ℕ} {B : Mesh} {a : ℕ → ℝ}
    (hi : |B.s i - x| < r) (hj : |B.s j - x| < r)
    (h : ∀ k, |B.s k - x| < r → |(a (k+1)-a k)/B.h - d| ≤ c) :
    |a j - a i - d*(B.s j-B.s i)| ≤ c*|B.s j-B.s i| := by
  rcases le_total i j with h'|h'
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [abs_of_nonneg (sub_nonneg.mpr (B.increases.monotone (Nat.le_add_right i k)))]
    exact forward B a c d x r hi hj h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [abs_sub_comm (B.s j),abs_of_nonneg
      (sub_nonneg.mpr (B.increases.monotone (Nat.le_add_right j k))),← abs_neg]
    convert forward B a c d x r hj hi h using 2
    ring

end Zoom

end Kpz.Profile.Schur

