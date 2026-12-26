import Kpz.Singlet.Gauss.DepthLaw
import Kpz.Singlet.Gauss.Geodesic
import Kpz.Singlet.Gauss.HeightRate

/-!
# The height function and the depth difference

For the singlet-projector chain with a Noether charge, the height function `h_t(r) = Σ_x |r - x| c_t(x)`
agrees with the mean of `|r - 𝔑/v|` under the two-measurement law up to an error of order `1 + √|r|`,
where `𝔑 = |x'_n| - |x_n|` is the depth difference at the middle of an open chain of `2n` sites
(lem:profile-comparison (i), `exists_height_compare`).

The steps are: `χ h_t(r)` is the variance of the charge transferred between two cuts, up to an
exponentially small error (`abs_sqrt_height_sub_le`); this variance is `χ E g(dist(x_j, x'_n))`
(`pairAvg_cut_sq_eq`) with `g(M) = M/v + O(1)`; the distance is `||x_j| - |x'_n||` up to an error with
bounded mean, because both walks end at the same vertex; and `|x_j| - |x_n|` is close to `v (j - n)`
(`avg_abs_dep_sub_le`).
-/

noncomputable section

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.TraceState
open Matrix
open scoped InnerProductSpace ComplexConjugate Matrix

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d L : ℕ} [NeZero d]

/-! ### The depth at two cuts -/

lemma stripe_eq_sub {n m : ℤ} (hn : 0 ≤ n) (hm : -n ≤ m) (b : Hs d) :
    ∑ l ∈ Finset.Ioc (-n) m, Sh l b - ∑ l ∈ Finset.Ioc (-n) 0, Sh l b = stripe m b := by
  unfold stripe
  rcases le_total 0 m with h | h
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty, sub_zero, sub_eq_iff_eq_add,
      ← Finset.sum_union (by
        rw [Finset.disjoint_left]; intro x hx hx'; rw [Finset.mem_Ioc] at hx hx'; omega)]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty, zero_sub, sub_eq_iff_eq_add, ← sub_eq_neg_add,
      eq_sub_iff_add_eq, ← Finset.sum_union (by
        rw [Finset.disjoint_left]; intro x hx hx'; rw [Finset.mem_Ioc] at hx hx'; omega)]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_union, Finset.mem_Ioc]; omega

lemma norm_stripe (m : ℤ) (b : Kf d) : ‖stripe m (b : Hs d)‖ = √|(m : ℝ)| * ‖b‖ := by
  have h0 : ∀ s : Finset ℤ, ‖∑ l ∈ s, Sh l (b : Hs d)‖ = √(s.card : ℝ) * ‖b‖ := fun s => by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_sq_sum_Sh, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold stripe
  rcases le_total 0 m with h | h
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty, sub_zero, h0, Int.card_Ioc]
    congr 2
    rw [abs_of_nonneg (by exact_mod_cast h)]
    have : ((m - 0).toNat : ℤ) = m := by omega
    exact_mod_cast this
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty, zero_sub, norm_neg, h0, Int.card_Ioc]
    congr 2
    rw [abs_of_nonpos (by exact_mod_cast h)]
    have : ((0 - m).toNat : ℤ) = -m := by omega
    exact_mod_cast this

omit [NeZero d] in
/-- The mean of `|f|` is at most the Hilbert–Schmidt norm of the diagonal operator of `f`. -/
lemma avg_abs_le_n2 (hd0 : 0 < d) (f : Config d L → ℝ) : avg (fun w => |f w|) ≤ n2 (dg f) := by
  have h1 := pairAvg_abs_sq_le hd0 0 (fun w _ : Config d L => f w)
  rw [pairAvg_fst 0 fun w => |f w|, pairAvg_fst 0 fun w => f w ^ 2] at h1
  have h2 : n2 (dg f) = √(avg fun w => f w ^ 2) := by
    rw [n2, dg, hs_diagonal_real]; rfl
  rw [h2]
  exact Real.le_sqrt_of_sq_le h1

/-- **The depths at two cuts**: `E ||x_j| - |x_n| - v (j - n)| ≤ C + ‖a‖ √|j - n|`. -/
theorem avg_abs_dep_sub_le (hd : 3 ≤ d) {j n : ℕ} (hj : j ≤ L) (hn : n ≤ L) :
    avg (fun w : Config d L => |(dep w j : ℝ) - dep w n - vel d * ((j : ℝ) - n)|) ≤
      2 * depthK + ‖aK hd‖ * √|(j : ℝ) - n| := by
  refine (avg_abs_le_n2 (by omega) _).trans ?_
  have h1 := norm_depthV_sub_le (d := d) hd hn
  have h2 := norm_depthV_sub_le (d := d) hd hj
  -- the frame of the cut `n`
  have h3 : ‖Setting.emb (1 - (n : ℤ)) L (depO (d := d) j) - ((vel d * j : ℝ) : ℂ) • (Setting.one : Hs d) -
      ∑ m ∈ Finset.Ioc (-(n : ℤ)) ((j : ℤ) - n), Sh m (aHid (d := d))‖ ≤ depthK := by
    rw [← LinearIsometryEquiv.norm_map (Sh (d := d) ((j : ℤ) - n))] at h2
    refine le_trans (le_of_eq (congrArg norm ?_)) h2
    rw [map_sub, map_sub, map_smul, Sh_emb, Sh_one, map_sum, show 1 - (j : ℤ) + ((j : ℤ) - n) = 1 - n by ring]
    congr 1
    refine Finset.sum_bij (fun m _ => m - ((j : ℤ) - n)) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
    · intro a _ b _ hab; exact sub_left_injective hab
    · intro m hm; rw [Finset.mem_Ioc] at hm; exact ⟨m + ((j : ℤ) - n), by rw [Finset.mem_Ioc]; omega, by ring⟩
    · intro m _
      rw [Sh_add]; congr 1; ring
  have hs := stripe_eq_sub (d := d) (n := n) (m := (j : ℤ) - n) (by omega) (by omega) (aHid (d := d))
  have hnorm := norm_stripe (d := d) ((j : ℤ) - n) (aK hd)
  rw [← norm_emb_eq_n2 (1 - (n : ℤ))]
  have e1 : dg (fun w : Config d L => (dep w j : ℝ) - dep w n - vel d * ((j : ℝ) - n)) =
      depO j - depO n - ((vel d * ((j : ℝ) - n) : ℝ) : ℂ) • (1 : Op d L) := by
    unfold depO dg
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.diagonal_sub]
    congr 1; funext w; simp
  rw [e1, Setting.emb_sub, Setting.emb_sub, Setting.emb_smul, setting_emb_one]
  obtain ⟨x, hx⟩ : ∃ x, x = Setting.emb (1 - (n : ℤ)) L (depO (d := d) j) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Setting.emb (1 - (n : ℤ)) L (depO (d := d) n) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ m ∈ Finset.Ioc (-(n : ℤ)) ((j : ℤ) - n), Sh m (aHid (d := d)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ m ∈ Finset.Ioc (-(n : ℤ)) 0, Sh m (aHid (d := d)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = stripe ((j : ℤ) - n) (aHid (d := d)) := ⟨_, rfl⟩
  rw [← hx, ← hA] at h3
  rw [← hy, ← hB] at h1
  rw [← hA, ← hB, ← hS] at hs
  rw [← hx, ← hy]
  have hnS : ‖S‖ = √|(j : ℝ) - n| * ‖aK hd‖ := by
    rw [hS]; refine Eq.trans hnorm ?_; push_cast; rfl
  have e2 : x - y - ((vel d * ((j : ℝ) - n) : ℝ) : ℂ) • (Setting.one : Hs d) =
      (x - ((vel d * j : ℝ) : ℂ) • (Setting.one : Hs d) - A) -
        (y - ((vel d * n : ℝ) : ℂ) • (Setting.one : Hs d) - B) + S := by
    rw [← hs]
    push_cast
    module
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [hnS, mul_comm (√_)]
  linarith

/-! ### The profile at a cut -/

/-- The number of sites on each side of the cut, per unit of `1 + |t|`, for the comparison. -/
def profRate (d : ℕ) : ℝ := 80 * d

lemma cube_le_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul (Nat.mul_le_mul hn hn) (le_refl n)]

omit [NeZero d] in
/-- The Lieb–Robinson error is much smaller than `1/n`. -/
lemma height_error_le (hd : 3 ≤ d) {t : ℝ} {n : ℕ} (hn : profRate d * (1 + |t|) ≤ n) :
    64 / 3 * d * Real.exp (40 * d * |t|) * |t| / 4 ^ n * n ≤ 22 := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht := abs_nonneg t
  unfold profRate at hn
  have hdn : (d : ℝ) ≤ n := by nlinarith
  have htn : |t| ≤ n := by nlinarith
  have h40 : 40 * d * |t| ≤ (n : ℝ) / 2 := by nlinarith
  have hn10 : 10 ≤ n := by
    have : (10 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hE : Real.exp (40 * d * |t|) ≤ 2 ^ n := by
    refine (Real.exp_le_exp.2 h40).trans ?_
    have e : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hc : ((n : ℝ)) ^ 3 ≤ 2 ^ n := by exact_mod_cast cube_le_two_pow hn10
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), h4]
  calc 64 / 3 * d * Real.exp (40 * d * |t|) * |t| * n ≤ 64 / 3 * n * 2 ^ n * n * n := by gcongr
    _ = 64 / 3 * (n ^ 3 * 2 ^ n) := by ring
    _ ≤ 64 / 3 * (2 ^ n * 2 ^ n) := by gcongr
    _ ≤ 22 * (2 ^ n * 2 ^ n) := by
        have : (0 : ℝ) < 2 ^ n * 2 ^ n := by positivity
        linarith

omit [NeZero d] in
/-- The mean distance from the endpoint geodesic, as a mean over pairs. -/
lemma pairAvg_projB_le (hd : 3 ≤ d) {i : ℕ} (hi : i ≤ L) (t : ℝ) :
    pairAvg (d := d) (L := L) t (fun w _ => ((projB (stk w L) (stk w i) : ℕ) : ℝ)) ≤ powGeom 1 ∧
      pairAvg (d := d) (L := L) t (fun _ w' => ((projB (stk w' L) (stk w' i) : ℕ) : ℝ)) ≤ powGeom 1 := by
  have h := avg_projB_pow_le (d := d) (L := L) hd hi le_rfl 1
  simp only [pow_one] at h
  exact ⟨by rw [pairAvg_fst t fun w => ((projB (stk w L) (stk w i) : ℕ) : ℝ)]; exact h,
    by rw [pairAvg_snd t fun w => ((projB (stk w L) (stk w i) : ℕ) : ℝ)]; exact h⟩

omit [NeZero d] in
/-- Both walks of a pair end at the same vertex, so inequalities between means need only be checked for such
pairs. -/
lemma pairAvg_mono_of_end (t : ℝ) {f g : Config d L → Config d L → ℝ}
    (h : ∀ w w', stk w L = stk w' L → f w w' ≤ g w w') : pairAvg t f ≤ pairAvg t g := by
  unfold pairAvg
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => ?_) (by positivity)
  by_cases he : stk w L = stk w' L
  · exact mul_le_mul_of_nonneg_left (h w w' he) (tw_nonneg _ _ _ _)
  · have hz : tw (tlH d L) t w w' = 0 :=
      tw_eq_zero_of_commute (D := fun w => if stk w L = stk w' L then (1 : ℂ) else 0)
        (tlH_commute_diagonal_last (fun v => if v = stk w' L then (1 : ℂ) else 0) le_rfl) t
        (by simp [he])
    rw [hz, zero_mul, zero_mul]

omit [NeZero d] in
/-- The distance of the two positions and the depth difference, for walks with the same end. -/
lemma abs_tdist_sub_dep_le {w w' : Config d L} (he : stk w L = stk w' L) (j n : ℕ) :
    |(tdist (stk w j) (stk w' n) : ℝ) - (|vel d * ((j : ℝ) - n) - ((dep w' n : ℝ) - dep w n)|)| ≤
      2 * ((projB (stk w L) (stk w j) : ℕ) : ℝ) + 2 * ((projB (stk w' L) (stk w' n) : ℕ) : ℝ) +
        |(dep w j : ℝ) - dep w n - vel d * ((j : ℝ) - n)| := by
  have h1 := abs_tdist_sub_le (stk w L) (stk w j) (stk w' n)
  have h1' : |(tdist (stk w j) (stk w' n) : ℝ) - (|(dep w j : ℝ) - dep w' n|)| ≤
      2 * (((projB (stk w L) (stk w j) : ℕ) : ℝ) + ((projB (stk w' L) (stk w' n) : ℕ) : ℝ)) := by
    rw [← he]; exact_mod_cast h1
  have h2 := abs_abs_sub_abs_le ((dep w j : ℝ) - dep w' n)
    (vel d * ((j : ℝ) - n) - ((dep w' n : ℝ) - dep w n))
  rw [show (dep w j : ℝ) - dep w' n - (vel d * ((j : ℝ) - n) - ((dep w' n : ℝ) - dep w n)) =
    (dep w j : ℝ) - dep w n - vel d * ((j : ℝ) - n) by ring] at h2
  have h3 := abs_sub_le (tdist (stk w j) (stk w' n) : ℝ) |(dep w j : ℝ) - dep w' n|
    |vel d * ((j : ℝ) - n) - ((dep w' n : ℝ) - dep w n)|
  linarith

/-- **The distance of the two positions**, up to an error with a mean of order `1 + √|j - n|`. -/
theorem pairAvg_abs_tdist_sub_le (hd : 3 ≤ d) {j n : ℕ} (hj : j ≤ L) (hn : n ≤ L) (t : ℝ) :
    pairAvg (d := d) (L := L) t (fun w w' => |(tdist (stk w j) (stk w' n) : ℝ) -
        (|vel d * ((j : ℝ) - n) - ((dep w' n : ℝ) - dep w n)|)|) ≤
      4 * powGeom 1 + 2 * depthK + ‖aK hd‖ * √|(j : ℝ) - n| := by
  obtain ⟨p1, _⟩ := pairAvg_projB_le (d := d) (L := L) hd hj t
  obtain ⟨_, p2⟩ := pairAvg_projB_le (d := d) (L := L) hd hn t
  have p3 := avg_abs_dep_sub_le (d := d) (L := L) hd hj hn
  rw [← pairAvg_fst t fun w : Config d L => |(dep w j : ℝ) - dep w n - vel d * ((j : ℝ) - n)|] at p3
  refine (pairAvg_mono_of_end t fun w w' he => abs_tdist_sub_dep_le he j n).trans ?_
  rw [pairAvg_add, pairAvg_add, pairAvg_mul_left, pairAvg_mul_left]
  linarith

omit [NeZero d] in
lemma abs_pairAvg_sub_le (t : ℝ) (f g : Config d L → Config d L → ℝ) :
    |pairAvg t f - pairAvg t g| ≤ pairAvg t (fun w w' => |f w w' - g w w'|) := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← pairAvg_add]
    exact pairAvg_mono t fun w w' => by linarith [le_abs_self (f w w' - g w w')]
  · rw [sub_le_iff_le_add', ← pairAvg_add]
    exact pairAvg_mono t fun w w' => by linarith [neg_abs_le (f w w' - g w w')]

private lemma abs_sub_div_eq {v : ℝ} (hv : 0 < v) (r x : ℝ) : |r - x / v| = v⁻¹ * |v * r - x| := by
  rw [show r - x / v = v⁻¹ * (v * r - x) by field_simp, abs_mul, abs_of_pos (inv_pos.2 hv)]

/-- Two numbers whose square roots are close. -/
lemma abs_sub_le_of_sqrt' {h P ε S : ℝ} (hh : 0 ≤ h) (hP : 0 ≤ P) (hε : |√h - √P| ≤ ε) (hS : √P ≤ S) :
    |h - P| ≤ ε * (ε + 2 * S) := by
  have h3 : h - P = (√h - √P) * (√h - √P + 2 * √P) := by
    nlinarith [Real.sq_sqrt hh, Real.sq_sqrt hP]
  have hP0 := Real.sqrt_nonneg P
  rw [h3, abs_mul]
  refine mul_le_mul hε ((abs_add_le _ _).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans hε)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * √P)]
  linarith

/-- The exponentially small error in the variance. -/
private lemma abs_sub_le_of_sqrt {χ h P ε N : ℝ} (hχ : 0 < χ) (hh : 0 ≤ χ * h) (hP : 0 ≤ P) (hN : 1 ≤ N)
    (hε : 0 ≤ ε) (hεN : ε * N ≤ 22) (hP9 : P ≤ 9 * N) (h1 : |√(χ * h) - √(χ * P)| ≤ √χ * ε) : |h - P| ≤ 616 := by
  have hε1 : ε ≤ 22 := by nlinarith
  have hsqn : √P ≤ 3 * N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 < √χ := Real.sqrt_pos.2 hχ
  rw [Real.sqrt_mul hχ.le, Real.sqrt_mul hχ.le, ← mul_sub, abs_mul, abs_of_pos hs0] at h1
  refine (abs_sub_le_of_sqrt' (nonneg_of_mul_nonneg_right hh hχ) hP (le_of_mul_le_mul_left h1 hs0) hsqn).trans ?_
  nlinarith

/-- **Profile and depth difference** (lem:profile-comparison (i)). There is a constant `C`, the same for all
charges, such that for `n ≥ 80 d (1 + |t|)` and `|r| < n`

  `|h_t(r) - E_{p_t}|r - 𝔑/v|| ≤ C (1 + √|r|)`,  `𝔑 = |x'_n| - |x_n|`,

where `p_t` is the two-measurement law of the open chain of `2n` sites. -/
theorem exists_height_compare (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, J ∈ unitaryGroup (Fin d) ℂ → Xᴴ = X → X ≠ 0 → Xᵀ * J = -(J * X) →
      ∀ (t : ℝ) {n : ℕ} {r : ℤ}, profRate d * (1 + |t|) ≤ n → r.natAbs + 1 ≤ n →
        |height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
          (fun w w' => |(r : ℝ) - ((dep w' n : ℝ) - dep w n) / vel d|)| ≤ C * (1 + √|(r : ℝ)|) := by
  have hv3 := vel_ge_third hd
  have hv : 0 < vel d := by linarith
  have hK : 0 ≤ depthK := by
    have := norm_depthV_sub_le (d := d) (L := 0) hd (n := 0) le_rfl
    exact (norm_nonneg _).trans this
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * powGeom 1 + 2 * depthK + ‖aK hd‖ := ⟨_, rfl⟩
  have hP := powGeom_nonneg 1
  have hG0 : 0 ≤ G := by rw [hG]; have := norm_nonneg (aK hd); positivity
  refine ⟨616 + 4 + 3 * G, by positivity, ?_⟩
  intro J X hJ hXh hX0 hX t n r hn hr
  obtain ⟨W, q, hW1, hD, hq, hχq'⟩ := exists_charge_spectrum hJ hXh hX
  have hχq := hχq'.symm
  have htr := trace_eq_zero_of_skew hJ hX
  have hχ : 0 < susceptibility X := Kpz.CurrentBound.chi_pos hXh hX0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨j, hj⟩ : ∃ j, j = ((n : ℤ) + r).toNat := ⟨_, rfl⟩
  have hjr : (j : ℝ) - n = r := by
    have : (j : ℤ) = n + r := by omega
    have h' : (j : ℝ) = n + r := by exact_mod_cast this
    rw [h']; ring
  have hjL : j ≤ 2 * n := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = height (sBond J) X t r := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = pairAvg (d := d) (L := 2 * n) t
    (fun w w' => Colour.gl d (tdist (stk w j) (stk w' n))) := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = pairAvg (d := d) (L := 2 * n) t (fun w w' => (tdist (stk w j) (stk w' n) : ℝ)) :=
    ⟨_, rfl⟩
  -- the variance between the two cuts
  have h1 := abs_sqrt_height_sub_le hJ hW1 hXh hX0 hX hD t hr
  rw [← hj, pairAvg_cut_sq_eq (by omega) hq hjL n t, ← hPd, hχq, ← hh] at h1
  have hh0 : 0 ≤ chi q * h := by
    rw [← hχq, hh, ← singlet_norm_Nt_add_cutCharge_sq hJ hXh hX0 hX t r]; positivity
  have hP0 : 0 ≤ P := by
    rw [hPd]; exact pairAvg_nonneg (by omega) t fun w w' => Colour.gl_nonneg (by omega) _
  have hDn : D ≤ 3 * n := by
    rw [hDd, ← pairAvg_const (d := d) (L := 2 * n) (by omega) t (3 * n : ℝ)]
    refine pairAvg_mono t fun w w' => ?_
    have e1 := length_stk_le w j
    have e2 := length_stk_le w' n
    have : tdist (stk w j) (stk w' n) ≤ 3 * n := by unfold tdist; omega
    exact_mod_cast this
  -- `g(M) = M/v + O(1)`
  have hPD : |P - D / vel d| ≤ 4 := by
    have u1 : P ≤ D / vel d := by
      rw [hPd, hDd, div_eq_inv_mul, ← pairAvg_mul_left]
      exact pairAvg_mono t fun w w' => by rw [← div_eq_inv_mul]; exact Colour.gl_le hd _
    have u2 : D / vel d - 4 ≤ P := by
      have e : D / vel d - 4 = pairAvg (d := d) (L := 2 * n) t
          (fun w w' => (vel d)⁻¹ * (tdist (stk w j) (stk w' n) : ℝ) + (-4)) := by
        rw [pairAvg_add, pairAvg_mul_left, pairAvg_const (by omega), ← hDd]; ring
      rw [e, hPd]
      refine pairAvg_mono t fun w w' => ?_
      have := Colour.gl_ge hd (tdist (stk w j) (stk w' n))
      rw [div_eq_inv_mul] at this; linarith
    rw [abs_le]; constructor <;> linarith
  have hP9 : P ≤ 9 * n := by
    have e1 : D / vel d ≤ 3 * n * 3 := by
      rw [div_le_iff₀ hv]
      have : (0 : ℝ) ≤ 3 * n := by positivity
      nlinarith
    have u1 : P ≤ D / vel d := by
      rw [hPd, hDd, div_eq_inv_mul, ← pairAvg_mul_left]
      exact pairAvg_mono t fun w w' => by rw [← div_eq_inv_mul]; exact Colour.gl_le hd _
    linarith
  -- the exponentially small error
  have hhP : |h - P| ≤ 616 := by
    have hχq0 : 0 < chi q := by rw [← hχq]; exact hχ
    refine abs_sub_le_of_sqrt hχq0 hh0 hP0 hn1
      (ε := 64 / 3 * d * Real.exp (40 * d * |t|) * |t| / 4 ^ n) (by positivity) (height_error_le hd hn) hP9 ?_
    exact h1.trans (le_of_eq (by ring))
  -- the distance and the depth difference
  have h5 := (abs_pairAvg_sub_le _ _ _).trans
    (pairAvg_abs_tdist_sub_le (d := d) (L := 2 * n) hd hjL (by omega : n ≤ 2 * n) t)
  rw [hjr, ← hDd] at h5
  obtain ⟨E, hE⟩ : ∃ E, E = pairAvg (d := d) (L := 2 * n) t
    (fun w w' => |vel d * (r : ℝ) - ((dep w' n : ℝ) - dep w n)|) := ⟨_, rfl⟩
  rw [← hE] at h5
  have hEE : pairAvg (d := d) (L := 2 * n) t (fun w w' => |(r : ℝ) - ((dep w' n : ℝ) - dep w n) / vel d|) =
      E / vel d := by
    rw [hE, div_eq_inv_mul, ← pairAvg_mul_left]
    refine congrArg (pairAvg t) (funext fun w => funext fun w' => ?_)
    exact abs_sub_div_eq hv _ _
  rw [hEE, ← hh]
  have hr0 : 0 ≤ √|(r : ℝ)| := Real.sqrt_nonneg _
  have h6 : |D / vel d - E / vel d| ≤ 3 * (G * (1 + √|(r : ℝ)|)) := by
    rw [← sub_div, abs_div, abs_of_pos hv, div_le_iff₀ hv]
    have h7 : |D - E| ≤ G * (1 + √|(r : ℝ)|) := by
      refine h5.trans ?_
      rw [hG]
      have := norm_nonneg (aK hd)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * powGeom 1 + 2 * depthK) hr0]
    have h8 : 0 ≤ G * (1 + √|(r : ℝ)|) := by positivity
    nlinarith
  have h9 : h - E / vel d = (h - P) + (P - D / vel d) + (D / vel d - E / vel d) := by ring
  rw [h9]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hhP hPD)) h6).trans ?_)
  nlinarith

omit [NeZero d] in
/-- Moments of the distance of the two positions at the middle cut. -/
theorem exists_tdist_pow_le (hd : 3 ≤ d) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ),
    pairAvg (d := d) (L := 2 * n) t (fun w w' => ((tdist (stk w n) (stk w' n) : ℝ) + 1) ^ k) ≤
      C * ((n : ℝ) + 1) ^ ((k : ℝ) / 2) := by
  have hd0 : 0 < d := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun n t => ?_⟩
    simp only [pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    rw [pairAvg_const hd0]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C1, hC1, h1⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) hk0
  have hG := powGeom_nonneg k
  refine ⟨4 ^ k * (1 + C1 + 2 * 2 ^ k * powGeom k), by positivity, fun n t => ?_⟩
  have h3 : pairAvg t (fun w w' : Config d (2 * n) => ((tdist (stk w n) (stk w' n) : ℝ) + 1) ^ k) ≤
      pairAvg t (fun w w' : Config d (2 * n) => 4 ^ k * (1 + |(dep w' n : ℝ) - dep w n| ^ (k : ℝ) +
        (2 ^ k * ((projB (stk w (2 * n)) (stk w n) : ℕ) : ℝ) ^ k +
          2 ^ k * ((projB (stk w' (2 * n)) (stk w' n) : ℕ) : ℝ) ^ k))) := by
    refine pairAvg_mono_of_end t fun w w' he => ?_
    have h4 := abs_tdist_sub_dep_le he n n
    simp only [sub_self, mul_zero, zero_sub, abs_neg, abs_zero, add_zero] at h4
    have h5 := (abs_le.1 h4).2
    obtain ⟨a, ha⟩ : ∃ a, a = |(dep w' n : ℝ) - dep w n| := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = 2 * ((projB (stk w (2 * n)) (stk w n) : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', b' = 2 * ((projB (stk w' (2 * n)) (stk w' n) : ℕ) : ℝ) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have hb0' : 0 ≤ b' := by rw [hb']; positivity
    rw [Real.rpow_natCast, ← mul_pow, ← mul_pow, ← ha, ← hb, ← hb']
    rw [← ha, ← hb, ← hb'] at h5
    obtain ⟨z, hz⟩ : ∃ z, z = max (max 1 a) (max b b') := ⟨_, rfl⟩
    have z1 : 1 ≤ z := by rw [hz]; exact (le_max_left _ _).trans (le_max_left _ _)
    have z2 : a ≤ z := by rw [hz]; exact (le_max_right _ _).trans (le_max_left _ _)
    have z3 : b ≤ z := by rw [hz]; exact (le_max_left _ _).trans (le_max_right _ _)
    have z4 : b' ≤ z := by rw [hz]; exact (le_max_right _ _).trans (le_max_right _ _)
    have h6 : ((tdist (stk w n) (stk w' n) : ℝ) + 1) ^ k ≤ (4 * z) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    refine h6.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have p1 : 0 ≤ a ^ k := by positivity
    have p2 : 0 ≤ b ^ k := by positivity
    have p3 : 0 ≤ b' ^ k := by positivity
    rcases max_choice (max 1 a) (max b b') with h | h
    · rcases max_choice 1 a with h' | h' <;> rw [hz, h, h']
      · rw [one_pow]; linarith
      · linarith
    · rcases max_choice b b' with h' | h' <;> rw [hz, h, h'] <;> linarith
  refine h3.trans ?_
  rw [pairAvg_mul_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pairAvg_add, pairAvg_add, pairAvg_add, pairAvg_const hd0, pairAvg_mul_left, pairAvg_mul_left,
    pairAvg_fst t fun w : Config d (2 * n) => ((projB (stk w (2 * n)) (stk w n) : ℕ) : ℝ) ^ k,
    pairAvg_snd t fun w : Config d (2 * n) => ((projB (stk w (2 * n)) (stk w n) : ℕ) : ℝ) ^ k]
  have p1 := avg_projB_pow_le (d := d) (L := 2 * n) hd (by omega : n ≤ 2 * n) le_rfl k
  have p2 := h1 (2 * n) t n (by omega)
  have p3 : 1 ≤ ((n : ℝ) + 1) ^ ((k : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have p4 : (2 : ℝ) ^ k * avg (fun w : Config d (2 * n) => ((projB (stk w (2 * n)) (stk w n) : ℕ) : ℝ) ^ k) ≤
      2 ^ k * powGeom k := mul_le_mul_of_nonneg_left p1 (by positivity)
  have p5 : 2 * 2 ^ k * powGeom k ≤ 2 * 2 ^ k * powGeom k * ((n : ℝ) + 1) ^ ((k : ℝ) / 2) :=
    le_mul_of_one_le_right (by positivity) p3
  nlinarith

end Kpz.Singlet
