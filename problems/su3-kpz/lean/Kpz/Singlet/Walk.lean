import Kpz.Singlet.Chain
import Kpz.Singlet.Branch

/-! The walk on the tree under the uniform measure on configurations (lem:walk).

Under the normalized trace the letters of a configuration are independent and uniform, and the
walk `stk w l` is the simple random walk on the tree started at the root. Its depth increases by
one with probability `(d-1)/d` and decreases with probability `1/d` away from the root. This file
proves the moment bounds for the depth around `v l`, `v = (d-2)/d`, and the geometric tail of the
depth of the lowest vertex visited after a given time, by one-step computations. -/

noncomputable section
open Finset

namespace Kpz.Singlet

open Branch (rr rr_nonneg rr_le_half geom_le_two)

variable {d L : ℕ}

/-- The average over the configurations of the chain: the normalized trace of a diagonal
operator. -/
def avg (G : Config d L → ℝ) : ℝ := (∑ w, G w) / (d : ℝ) ^ L

theorem avg_add (G G' : Config d L → ℝ) : avg (fun w => G w + G' w) = avg G + avg G' := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

theorem avg_sub (G G' : Config d L → ℝ) : avg (fun w => G w - G' w) = avg G - avg G' := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem avg_mul_left (c : ℝ) (G : Config d L → ℝ) : avg (fun w => c * G w) = c * avg G := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_sum {ι : Type*} (s : Finset ι) (G : ι → Config d L → ℝ) :
    avg (fun w => ∑ j ∈ s, G j w) = ∑ j ∈ s, avg (G j) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

theorem avg_mono {G G' : Config d L → ℝ} (h : ∀ w, G w ≤ G' w) : avg G ≤ avg G' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

theorem avg_nonneg {G : Config d L → ℝ} (h : ∀ w, 0 ≤ G w) : 0 ≤ avg G :=
  div_nonneg (Finset.sum_nonneg fun w _ => h w) (by positivity)

theorem avg_const (hd : 0 < d) (c : ℝ) : avg (fun _ : Config d L => c) = c := by
  unfold avg
  have hd' : (d : ℝ) ^ L ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  exact mul_div_cancel_left₀ c hd'

/-- Resampling one letter does not change the average. -/
theorem avg_update (hd : 0 < d) (i : Fin L) (G : Config d L → ℝ) :
    avg G = avg (fun w => (∑ a, G (Function.update w i a)) / d) := by
  have key : ∑ w : Config d L, ∑ a, G (Function.update w i a) =
      ∑ w : Config d L, ∑ _a : Fin d, G w := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let Φ : Config d L × Fin d → Config d L × Fin d :=
      fun p => (Function.update p.1 i p.2, p.1 i)
    have hΦ : Function.Involutive Φ := fun p => by
      simp only [Φ, Function.update_idem, Function.update_self, Function.update_eq_self]
    exact Fintype.sum_equiv hΦ.toPerm _ _ (fun p => rfl)
  have hd' : (d : ℝ) ≠ 0 := by positivity
  unfold avg
  rw [← Finset.sum_div, key]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hd']

/-! ### One step of the walk -/

theorem stk_update_of_le (w : Config d L) {i : Fin L} {m : ℕ} (h : m ≤ i.val) (a : Fin d) :
    stk (Function.update w i a) m = stk w m :=
  stk_congr_lt fun k hk => Function.update_of_ne (show k ≠ i by fin_omega) a w

theorem stk_update_succ (w : Config d L) {l : ℕ} (h : l < L) (a : Fin d) :
    stk (Function.update w ⟨l, h⟩ a) (l + 1) = push (stk w l) a := by
  rw [stk_succ _ h, stk_update_of_le w (le_refl _), Function.update_self]

/-- The depths reached by one step from the vertex `s`: from the root all `d` steps go down the
tree, from another vertex one step goes back and `d - 1` go further. -/
theorem sum_push_length (ψ : ℕ → ℝ) (s : List (Fin d)) :
    ∑ a, ψ (push s a).length =
      if s = [] then (d : ℝ) * ψ 1 else ψ (s.length - 1) + ((d : ℝ) - 1) * ψ (s.length + 1) := by
  classical
  by_cases hs : s = []
  · subst hs; simp
  rw [ite_eq_right hs]
  cases h : s.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) hs
  | some c =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    have h1 : (push s c).length = s.length - 1 := by
      have := length_push_of_last h; omega
    have h2 : ∀ a ∈ Finset.univ.erase c, ψ (push s a).length = ψ (s.length + 1) := by
      intro a ha
      have hne : s.getLast? ≠ some a := by
        rw [h]; intro e; exact Finset.ne_of_mem_erase ha (Option.some.inj e).symm
      rw [length_push_of_not_last hne]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos c), Nat.cast_one]

/-- The depth of the walk at time `l`. -/
def dep (w : Config d L) (l : ℕ) : ℕ := (stk w l).length

theorem dep_le (w : Config d L) (l : ℕ) : dep w l ≤ l := length_stk_le w l

theorem dep_update_of_le (w : Config d L) {i : Fin L} {m : ℕ} (h : m ≤ i.val) (a : Fin d) :
    dep (Function.update w i a) m = dep w m := by
  unfold dep; rw [stk_update_of_le w h]

/-- One step of the walk for functions of the depth. -/
theorem avg_dep_succ (hd : 0 < d) {l : ℕ} (h : l < L) (ψ : ℕ → ℝ) :
    avg (fun w : Config d L => ψ (dep w (l + 1))) =
      avg (fun w : Config d L => (if stk w l = [] then (d : ℝ) * ψ 1
        else ψ (dep w l - 1) + ((d : ℝ) - 1) * ψ (dep w l + 1)) / d) := by
  rw [avg_update hd ⟨l, h⟩]
  congr 1
  funext w
  congr 1
  refine Eq.trans ?_ (sum_push_length ψ (stk w l))
  exact Finset.sum_congr rfl fun a _ => by rw [dep, stk_update_succ]

/-! ### Moments of the depth -/

/-- The speed of the walk, `v = (d-2)/d`. -/
def vel (d : ℕ) : ℝ := 1 - 2 / d

theorem two_point (hd : 2 ≤ d) (A B : ℝ) :
    (A + ((d : ℝ) - 1) * B) / d = (1 / d : ℝ) * A + (1 - 1 / d) * B := by
  have : (d : ℝ) ≠ 0 := by positivity
  field_simp

theorem inv_d_bounds (hd : 2 ≤ d) : 0 ≤ (1 / d : ℝ) ∧ (1 / d : ℝ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem vel_eq (d : ℕ) : vel d = 1 - 2 * (1 / d : ℝ) := by unfold vel; ring

theorem vel_nonneg (hd : 2 ≤ d) : 0 ≤ vel d := by
  rw [vel_eq]; have := (inv_d_bounds hd).2; linarith

theorem vel_le_one (hd : 2 ≤ d) : vel d ≤ 1 := by
  rw [vel_eq]; have := (inv_d_bounds hd).1; linarith

/-- The second moment of the depth around `v l` (lem:walk (i), `p = 2`). -/
theorem avg_dep_sq (hd : 2 ≤ d) {l : ℕ} (h : l ≤ L) :
    avg (fun w : Config d L => ((dep w l : ℝ) - vel d * l) ^ 2) ≤ 4 * l := by
  induction l with
  | zero =>
    have : (fun w : Config d L => ((dep w 0 : ℝ) - vel d * (0 : ℕ)) ^ 2) = fun _ => 0 := by
      funext w; simp [dep]
    rw [this, avg_const (by omega)]; simp
  | succ l ih =>
    have ih := ih (by omega)
    obtain ⟨hp0, hp1⟩ := inv_d_bounds hd
    have hv := vel_eq d
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [avg_dep_succ (by omega) (by omega) (fun m => ((m : ℝ) - vel d * (l + 1 : ℕ)) ^ 2)]
    refine le_trans (avg_mono (G' := fun w => ((dep w l : ℝ) - vel d * l) ^ 2 + 4) fun w => ?_) ?_
    · by_cases hs : stk w l = []
      · have h0 : (dep w l : ℝ) = 0 := by simp [dep, hs]
        rw [ite_eq_left hs, mul_div_cancel_left₀ _ hd0, h0]
        push_cast
        have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        have h1 := vel_nonneg hd
        have h2 := vel_le_one hd
        nlinarith [mul_nonneg (mul_nonneg h1 hl) (sub_nonneg.2 h2)]
      · have h1 : 1 ≤ dep w l := List.length_pos_iff.2 hs
        rw [ite_eq_right hs, two_point hd]
        push_cast [Nat.cast_sub h1]
        rw [hv]
        generalize (dep w l : ℝ) = D
        generalize (1 / d : ℝ) = p at hp0 hp1 ⊢
        nlinarith [mul_nonneg hp0 (sub_nonneg.2 (show p ≤ 1 by linarith)), sq_nonneg (2 * p - 1)]
    · rw [avg_add, avg_const (by omega)]
      push_cast
      linarith

theorem two_point_four {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    p * (x - 2 + 2 * p) ^ 4 + (1 - p) * (x + 2 * p) ^ 4 ≤ x ^ 4 + 40 * x ^ 2 + 32 := by
  have hc0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hc4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
  have key : p * (x - 2 + 2 * p) ^ 4 + (1 - p) * (x + 2 * p) ^ 4 =
      x ^ 4 + 24 * (p * (1 - p)) * x ^ 2 + 32 * (p * (1 - p)) * ((2 * p - 1) * x) +
        16 * (p * (1 - p)) * ((1 - p) ^ 3 + p ^ 3) := by ring
  have t1 : 24 * (p * (1 - p)) * x ^ 2 ≤ 6 * x ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  have t2 : 2 * ((2 * p - 1) * x) ≤ x ^ 2 + 1 := by
    nlinarith [sq_nonneg (x - (2 * p - 1)), sq_nonneg (2 * p - 1), mul_nonneg hp0 (show 0 ≤ 1 - p by linarith)]
  have t3 : 32 * (p * (1 - p)) * ((2 * p - 1) * x) ≤ 4 * (x ^ 2 + 1) := by
    have h1 : 32 * (p * (1 - p)) * ((2 * p - 1) * x) ≤ 16 * (p * (1 - p)) * (x ^ 2 + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left t2 hc0]
    have h2 : 16 * (p * (1 - p)) * (x ^ 2 + 1) ≤ 4 * (x ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have t4 : 16 * (p * (1 - p)) * ((1 - p) ^ 3 + p ^ 3) ≤ 4 := by
    have h1 : (1 - p) ^ 3 + p ^ 3 ≤ 1 := by nlinarith
    have h0 : 0 ≤ (1 - p) ^ 3 + p ^ 3 := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    nlinarith [mul_le_mul hc4 h1 h0 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [key]
  nlinarith [sq_nonneg x]

/-- The fourth moment of the depth around `v l` (lem:walk (i), `p = 4`). -/
theorem avg_dep_four (hd : 2 ≤ d) {l : ℕ} (h : l ≤ L) :
    avg (fun w : Config d L => ((dep w l : ℝ) - vel d * l) ^ 4) ≤ 80 * (l : ℝ) ^ 2 + 32 * l := by
  induction l with
  | zero =>
    have : (fun w : Config d L => ((dep w 0 : ℝ) - vel d * (0 : ℕ)) ^ 4) = fun _ => 0 := by
      funext w; simp [dep]
    rw [this, avg_const (by omega)]; simp
  | succ l ih =>
    have ih := ih (by omega)
    have h2 := avg_dep_sq hd (show l ≤ L by omega)
    obtain ⟨hp0, hp1⟩ := inv_d_bounds hd
    have hv := vel_eq d
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [avg_dep_succ (by omega) (by omega) (fun m => ((m : ℝ) - vel d * (l + 1 : ℕ)) ^ 4)]
    refine le_trans (avg_mono (G' := fun w => ((dep w l : ℝ) - vel d * l) ^ 4 +
      (40 * ((dep w l : ℝ) - vel d * l) ^ 2 + 32)) fun w => ?_) ?_
    · by_cases hs : stk w l = []
      · have h0 : (dep w l : ℝ) = 0 := by simp [dep, hs]
        rw [ite_eq_left hs, mul_div_cancel_left₀ _ hd0, h0]
        push_cast
        have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        have h1 := vel_nonneg hd
        have h2 := vel_le_one hd
        have hx : 0 ≤ vel d * l := mul_nonneg h1 hl
        rw [show vel d * ((l : ℝ) + 1) = vel d * l + vel d by ring]
        generalize vel d * (l : ℝ) = x at hx
        generalize vel d = v at h1 h2
        have e : (1 - (x + v)) = (-x) + (1 - v) := by ring
        have hξ0 : 0 ≤ 1 - v := by linarith
        have hξ1 : 1 - v ≤ 1 := by linarith
        have a1 : 0 ≤ x ^ 3 * (1 - v) := by positivity
        have a2 : 0 ≤ x * (1 - v) ^ 3 := by positivity
        have a3 : x ^ 2 * (1 - v) ^ 2 ≤ x ^ 2 := by
          have : (1 - v) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg x]
        have a4 : (1 - v) ^ 4 ≤ 1 := pow_le_one₀ hξ0 hξ1
        nlinarith [a1, a2, a3, a4, sq_nonneg x]
      · have h1 : 1 ≤ dep w l := List.length_pos_iff.2 hs
        rw [ite_eq_right hs, two_point hd]
        push_cast [Nat.cast_sub h1]
        rw [hv]
        generalize (dep w l : ℝ) = D
        generalize (1 / d : ℝ) = p at hp0 hp1 ⊢
        have := two_point_four (x := D - (1 - 2 * p) * l) hp0 hp1
        have e1 : D - 1 - (1 - 2 * p) * (↑l + 1) = D - (1 - 2 * p) * ↑l - 2 + 2 * p := by ring
        have e2 : D + 1 - (1 - 2 * p) * (↑l + 1) = D - (1 - 2 * p) * ↑l + 2 * p := by ring
        rw [e1, e2]
        linarith
    · rw [avg_add, avg_add, avg_mul_left, avg_const (by omega)]
      push_cast
      nlinarith

/-- The mean depth increases at least at the speed `v` (lem:walk (i)). -/
theorem avg_dep_succ_ge (hd : 2 ≤ d) {l : ℕ} (h : l < L) :
    avg (fun w : Config d L => (dep w l : ℝ)) + vel d ≤
      avg (fun w : Config d L => (dep w (l + 1) : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [avg_dep_succ (show 0 < d by omega) h (fun m => (m : ℝ)),
    ← avg_const (L := L) (show 0 < d by omega) (vel d),
    ← avg_add]
  refine avg_mono fun w => ?_
  by_cases hs : stk w l = []
  · have h0 : (dep w l : ℝ) = 0 := by simp [dep, hs]
    rw [ite_eq_left hs, mul_div_cancel_left₀ _ hd0, h0]
    have := vel_le_one hd
    push_cast; linarith
  · have h1 : 1 ≤ dep w l := List.length_pos_iff.2 hs
    rw [ite_eq_right hs, two_point hd, vel_eq]
    push_cast [Nat.cast_sub h1]
    apply le_of_eq; ring

/-! ### The lowest vertex visited after a given time -/

/-- The smallest depth of the walk at the times `n, …, n + k`. -/
def minDepth (w : Config d L) (n : ℕ) : ℕ → ℕ
  | 0 => dep w n
  | k + 1 => min (minDepth w n k) (dep w (n + k + 1))

theorem minDepth_le (w : Config d L) (n : ℕ) {k i : ℕ} (h : i ≤ k) :
    minDepth w n k ≤ dep w (n + i) := by
  induction k with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · exact (min_le_left _ _).trans (ih (by omega))
    · obtain rfl : i = k + 1 := by omega
      exact min_le_right _ _

theorem minDepth_le_dep (w : Config d L) (n k : ℕ) : minDepth w n k ≤ dep w n :=
  minDepth_le w n (Nat.zero_le k)

theorem minDepth_update (w : Config d L) {i : Fin L} {n k : ℕ} (h : n + k ≤ i.val) (a : Fin d) :
    minDepth (Function.update w i a) n k = minDepth w n k := by
  induction k with
  | zero => exact dep_update_of_le w h a
  | succ k ih =>
    show min _ _ = min _ _
    rw [ih (by omega), dep_update_of_le w (by omega) a]

/-- The stopped supermartingale `(d-1)^{-depth}` relative to the level `dep w n - j`. -/
def dipZ (j n k : ℕ) (w : Config d L) : ℝ :=
  if minDepth w n k + j ≤ dep w n then 1 else rr d ^ (dep w (n + k) + j - dep w n)

theorem avg_dipZ_succ (hd : 3 ≤ d) (j : ℕ) {n k : ℕ} (h : n + k + 1 ≤ L) :
    avg (dipZ j n (k + 1) : Config d L → ℝ) ≤ avg (dipZ j n k : Config d L → ℝ) := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 : rr d ≤ 1 := (rr_le_half hd).trans (by norm_num)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hdr : ((d : ℝ) - 1) * rr d = 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_inv_cancel₀ (by linarith)
  rw [avg_update (by omega) ⟨n + k, by omega⟩ (dipZ j n (k + 1))]
  refine avg_mono fun w => ?_
  have hup : ∀ a, dipZ j n (k + 1) (Function.update w ⟨n + k, by omega⟩ a) =
      if minDepth w n k + j ≤ dep w n then 1
        else rr d ^ ((push (stk w (n + k)) a).length + j - dep w n) := by
    intro a
    have e1 : minDepth (Function.update w ⟨n + k, by omega⟩ a) n (k + 1) =
        min (minDepth w n k) (push (stk w (n + k)) a).length := by
      show min _ _ = _
      rw [minDepth_update w (le_refl _), dep, stk_update_succ]
    have e2 : dep (Function.update w ⟨n + k, by omega⟩ a) n = dep w n :=
      dep_update_of_le w (by simp) a
    have e3 : dep (Function.update w ⟨n + k, by omega⟩ a) (n + (k + 1)) =
        (push (stk w (n + k)) a).length := by
      rw [dep, ← add_assoc, stk_update_succ]
    rw [dipZ, e1, e2, e3]
    by_cases hB : minDepth w n k + j ≤ dep w n
    · rw [ite_eq_left hB, ite_eq_left]
      exact le_trans (Nat.add_le_add_right (min_le_left _ _) j) hB
    · rw [ite_eq_right hB]
      by_cases hp : (push (stk w (n + k)) a).length + j ≤ dep w n
      · rw [ite_eq_left (le_trans (Nat.add_le_add_right (min_le_right _ _) j) hp),
          Nat.sub_eq_zero_of_le hp, pow_zero]
      · rw [ite_eq_right]
        intro h'
        rcases min_choice (minDepth w n k) (push (stk w (n + k)) a).length with e | e <;>
          rw [e] at h' <;> omega
  rw [Finset.sum_congr rfl fun a _ => hup a]
  by_cases hB : minDepth w n k + j ≤ dep w n
  · simp only [ite_eq_left hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, dipZ]
    rw [div_self hd0]
  · simp only [ite_eq_right hB, dipZ]
    rw [sum_push_length (fun m => rr d ^ (m + j - dep w n))]
    by_cases hs : stk w (n + k) = []
    · have h0 : dep w (n + k) = 0 := by simp [dep, hs]
      rw [ite_eq_left hs, mul_div_cancel_left₀ _ hd0, h0]
      exact pow_le_pow_of_le_one hr0 hr1 (by omega)
    · have h1 : 1 ≤ dep w (n + k) := List.length_pos_iff.2 hs
      have h2 : minDepth w n k ≤ dep w (n + k) := minDepth_le w n (le_refl k)
      obtain ⟨e, he⟩ : ∃ e, dep w (n + k) + j - dep w n = e + 1 := ⟨dep w (n + k) + j - dep w n - 1, by omega⟩
      rw [ite_eq_right hs, he]
      change (rr d ^ (dep w (n + k) - 1 + j - dep w n) +
        ((d : ℝ) - 1) * rr d ^ (dep w (n + k) + 1 + j - dep w n)) / d ≤ rr d ^ (e + 1)
      rw [show dep w (n + k) - 1 + j - dep w n = e by omega,
        show dep w (n + k) + 1 + j - dep w n = e + 2 by omega]
      apply le_of_eq
      rw [div_eq_iff hd0]
      have : (d : ℝ) = ((d : ℝ) - 1) + 1 := by ring
      calc rr d ^ e + ((d : ℝ) - 1) * rr d ^ (e + 2)
          = rr d ^ e + (((d : ℝ) - 1) * rr d) * rr d ^ (e + 1) := by ring
        _ = rr d ^ (e + 1) * ((((d : ℝ) - 1) * rr d) + rr d * 1) - rr d ^ (e + 1) * (rr d * 1) +
            rr d ^ (e + 1) * 1 + (rr d ^ e - rr d ^ (e + 1) * (((d : ℝ) - 1) * rr d)) + 0 := by
            rw [hdr]; ring
        _ = rr d ^ (e + 1) * d := by
            rw [hdr]
            have : rr d ^ (e + 1) * (d : ℝ) = rr d ^ e * (((d : ℝ) - 1) * rr d) + rr d ^ (e + 1) := by
              ring
            rw [this, hdr]; ring

/-- The probability that the walk comes back `j` levels above its position at time `n` is at
most `(d-1)^{-j}` (lem:walk (ii)). -/
theorem avg_dip_tail (hd : 3 ≤ d) {n k : ℕ} (h : n + k ≤ L) {j : ℕ} (hj : 1 ≤ j) :
    avg (fun w : Config d L => if minDepth w n k + j ≤ dep w n then (1 : ℝ) else 0) ≤ rr d ^ j := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have h1 : avg (dipZ j n k : Config d L → ℝ) ≤ rr d ^ j := by
    induction k with
    | zero =>
      have : (dipZ j n 0 : Config d L → ℝ) = fun _ => rr d ^ j := by
        funext w
        unfold dipZ
        rw [ite_eq_right (by show ¬ (dep w n + j ≤ dep w n); omega), add_zero,
          show dep w n + j - dep w n = j by omega]
      rw [this, avg_const (by omega)]
    | succ k ih => exact (avg_dipZ_succ hd j (by omega)).trans (ih (by omega))
  refine le_trans (avg_mono fun w => ?_) h1
  unfold dipZ
  split_ifs
  · exact le_rfl
  · exact pow_nonneg hr0 _

/-- The mean depth of the dip of the walk after time `n` is at most `1`. -/
theorem avg_dip (hd : 3 ≤ d) {n k : ℕ} (h : n + k ≤ L) :
    avg (fun w : Config d L => ((dep w n - minDepth w n k : ℕ) : ℝ)) ≤ 1 := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 := rr_le_half hd
  have hpt : ∀ w : Config d L, ((dep w n - minDepth w n k : ℕ) : ℝ) ≤
      ∑ j ∈ Ico 1 (n + 1), if minDepth w n k + j ≤ dep w n then (1 : ℝ) else 0 := by
    intro w
    rw [Finset.sum_boole]
    have hsub : Ico 1 (dep w n - minDepth w n k + 1) ⊆
        (Ico 1 (n + 1)).filter fun j => minDepth w n k + j ≤ dep w n := by
      intro j hj
      have := dep_le w n
      simp only [mem_filter, mem_Ico] at hj ⊢
      omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico, Nat.add_sub_cancel] at this
    exact_mod_cast this
  refine le_trans (avg_mono hpt) ?_
  rw [avg_sum]
  refine le_trans (Finset.sum_le_sum fun j hj => avg_dip_tail hd h (Finset.mem_Ico.1 hj).1) ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have e : ∑ i ∈ range n, rr d ^ (1 + i) = rr d * ∑ i ∈ range n, rr d ^ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_add, pow_one]
  rw [e]
  have := geom_le_two hr0 hr1 n
  have hs : 0 ≤ ∑ i ∈ range n, rr d ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hr0 i
  nlinarith

end Kpz.Singlet
