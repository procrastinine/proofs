import Kpz.Singlet.Upper
import Kpz.Singlet.Energy

/-! The lower bound of thm:singlet-bond on the finite chain.

By the two-measurement law (eq:singlet-twomeas) the variance of the transferred charge
is the mean of `(F(x_n(w')) - F(x_n(w)))²` over pairs of configurations `(w, w')` with the weight
`|⟨w|e^{itH}|w'⟩|² / d^L`. This weight is invariant under the recolourings of the tree applied to
both configurations. Recolouring the subtree below a vertex of the branch of `x_n(w')` beyond the
confluent of `x_n(w)` and `x_n(w')` does not move `x_n(w)`, so the colours along the geodesic
from the confluent to `x_n(w')` are a colour chain given `x_n(w)`, and the variance is at least
`χ` times the mean length of this geodesic minus a constant. The length of the geodesic is at
least the change of the depth, which is controlled by the energy current
(`Kpz.Singlet.depth_spread`). -/

noncomputable section
open Matrix Finset

namespace Kpz.Singlet

open Branch (rr chi chi_nonneg)

variable {d L : ℕ}

/-! ### Recolouring below one vertex -/

/-- The single vertex `c₀`, if its last edge has a colour different from `a` and `b`. -/
def Cat (c₀ : List (Fin d)) (a b : Fin d) (c : List (Fin d)) : Prop := c = c₀ ∧ Cab a b c

instance (c₀ : List (Fin d)) (a b : Fin d) : DecidablePred (Cat c₀ a b) := fun c => by
  unfold Cat; infer_instance

theorem hCat (c₀ : List (Fin d)) (a b : Fin d) :
    ∀ c, Cat c₀ a b c → ∀ x, c.getLast? = some x → Equiv.swap a b x = x :=
  fun c hc x hx => hCab a b c hc.2 x hx

/-- Exchange of the colours `a`, `b` below the vertex `c₀` of depth `s + 1`, applied to both
configurations of a pair. -/
def pairRec (s : ℕ) (a b : Fin d) (c₀ : List (Fin d)) (ω : Config d L × Config d L) :
    Config d L × Config d L :=
  (recol (s + 1) (Cat c₀ a b) (Equiv.swap a b) ω.1, recol (s + 1) (Cat c₀ a b) (Equiv.swap a b) ω.2)

theorem pairRec_pairRec (s : ℕ) (a b : Fin d) (c₀ : List (Fin d)) (ω : Config d L × Config d L) :
    pairRec s a b c₀ (pairRec s a b c₀ ω) = ω := by
  have h1 := recol_symm (s + 1) (hCat c₀ a b) ω.1
  have h2 := recol_symm (s + 1) (hCat c₀ a b) ω.2
  rw [Equiv.symm_swap] at h1 h2
  exact Prod.ext h1 h2

theorem stk_pairRec_fst (s : ℕ) (a b : Fin d) (c₀ : List (Fin d)) (ω : Config d L × Config d L)
    (l : ℕ) : stk (pairRec s a b c₀ ω).1 l =
      recStack (s + 1) (Cat c₀ a b) (Equiv.swap a b) (stk ω.1 l) :=
  stk_recol (s + 1) (hCat c₀ a b) ω.1 l

theorem stk_pairRec_snd (s : ℕ) (a b : Fin d) (c₀ : List (Fin d)) (ω : Config d L × Config d L)
    (l : ℕ) : stk (pairRec s a b c₀ ω).2 l =
      recStack (s + 1) (Cat c₀ a b) (Equiv.swap a b) (stk ω.2 l) :=
  stk_recol (s + 1) (hCat c₀ a b) ω.2 l

theorem tw_pairRec (s : ℕ) (a b : Fin d) (c₀ : List (Fin d)) (t : ℝ)
    (ω : Config d L × Config d L) :
    tw (tlH d L) t (pairRec s a b c₀ ω).1 (pairRec s a b c₀ ω).2 = tw (tlH d L) t ω.1 ω.2 :=
  tw_recol (s + 1) (hCat c₀ a b) t ω.1 ω.2

/-! ### The local recolourings of a pair -/

/-- The depth `s` lies on the geodesic from the confluent of `x_n(w)` and `x_n(w')` to
`x_n(w')`, and is not its last vertex. -/
def pairOk (n s : ℕ) (ω : Config d L × Config d L) : Prop :=
  cpl (stk ω.1 n) (stk ω.2 n) ≤ s ∧ s + 1 < (stk ω.2 n).length

instance (n s : ℕ) : DecidablePred (pairOk (d := d) (L := L) n s) := fun ω => by
  unfold pairOk; infer_instance

/-- The local recolouring of a pair: exchange of `a`, `b` below the vertex of depth `s + 1` of the
branch of `x_n(w')`, when this vertex is beyond the confluent. -/
def pairLocFun (n s : ℕ) (a b : Fin d) (ω : Config d L × Config d L) : Config d L × Config d L :=
  if pairOk n s ω then pairRec s a b ((stk ω.2 n).take (s + 1)) ω else ω

section PairLoc

variable (n s : ℕ) (a b : Fin d) (ω : Config d L × Config d L)

theorem pairLocFun_of_ok (h : pairOk n s ω) :
    pairLocFun n s a b ω = pairRec s a b ((stk ω.2 n).take (s + 1)) ω := ite_eq_left h

theorem pairLocFun_of_not_ok (h : ¬ pairOk n s ω) : pairLocFun n s a b ω = ω := ite_eq_right h

/-- The position `x_n(w)` of the first walk is not moved. -/
theorem stk_pairLocFun_fst : stk (pairLocFun n s a b ω).1 n = stk ω.1 n := by
  by_cases h : pairOk n s ω
  · rw [pairLocFun_of_ok n s a b ω h, stk_pairRec_fst]
    refine recStack_of_not_inReg _ _ _ fun hin => ?_
    have := le_cpl hin.1 (by have := h.2; omega) hin.2.1
    have := h.1
    omega
  · rw [pairLocFun_of_not_ok n s a b ω h]

theorem take_stk_pairLocFun_snd :
    (stk (pairLocFun n s a b ω).2 n).take (s + 1) = (stk ω.2 n).take (s + 1) := by
  by_cases h : pairOk n s ω
  · rw [pairLocFun_of_ok n s a b ω h, stk_pairRec_snd, take_recStack]
  · rw [pairLocFun_of_not_ok n s a b ω h]

theorem length_stk_pairLocFun_snd :
    (stk (pairLocFun n s a b ω).2 n).length = (stk ω.2 n).length := by
  by_cases h : pairOk n s ω
  · rw [pairLocFun_of_ok n s a b ω h, stk_pairRec_snd, length_recStack]
  · rw [pairLocFun_of_not_ok n s a b ω h]

theorem cpl_pairLocFun :
    cpl (stk (pairLocFun n s a b ω).1 n) (stk (pairLocFun n s a b ω).2 n) =
      cpl (stk ω.1 n) (stk ω.2 n) := by
  rw [stk_pairLocFun_fst]
  by_cases h : pairOk n s ω
  · exact cpl_congr_right (m := s + 1) (by have := h.1; omega) (take_stk_pairLocFun_snd n s a b ω)
  · rw [pairLocFun_of_not_ok n s a b ω h]

theorem pairOk_pairLocFun : pairOk n s (pairLocFun n s a b ω) ↔ pairOk n s ω := by
  unfold pairOk
  rw [cpl_pairLocFun, length_stk_pairLocFun_snd]

theorem pairLocFun_pairLocFun : pairLocFun n s a b (pairLocFun n s a b ω) = ω := by
  by_cases h : pairOk n s ω
  · rw [pairLocFun_of_ok n s a b _ ((pairOk_pairLocFun n s a b ω).2 h), take_stk_pairLocFun_snd,
      pairLocFun_of_ok n s a b ω h, pairRec_pairRec]
  · rw [pairLocFun_of_not_ok n s a b ω h, pairLocFun_of_not_ok n s a b ω h]

theorem tw_pairLocFun (t : ℝ) :
    tw (tlH d L) t (pairLocFun n s a b ω).1 (pairLocFun n s a b ω).2 = tw (tlH d L) t ω.1 ω.2 := by
  by_cases h : pairOk n s ω
  · rw [pairLocFun_of_ok n s a b ω h, tw_pairRec]
  · rw [pairLocFun_of_not_ok n s a b ω h]

theorem getElem?_stk_pairLocFun_snd (h : pairOk n s ω) (ha : (stk ω.2 n)[s]? ≠ some a)
    (hb : (stk ω.2 n)[s]? ≠ some b) :
    (stk (pairLocFun n s a b ω).2 n)[s + 1]? = ((stk ω.2 n)[s + 1]?).map (Equiv.swap a b) := by
  rw [pairLocFun_of_ok n s a b ω h, stk_pairRec_snd, getElem?_recStack, ite_eq_left]
  refine ⟨⟨by have := h.2; omega, rfl, ?_⟩, le_rfl⟩
  unfold Cab
  rw [getLast?_take_succ (by have := h.2; omega)]
  exact ⟨ha, hb⟩

end PairLoc

/-- The local recolouring of a pair as a bijection. -/
def pairLoc (n s : ℕ) (a b : Fin d) : Equiv.Perm (Config d L × Config d L) :=
  Function.Involutive.toPerm (pairLocFun n s a b) (pairLocFun_pairLocFun n s a b)

/-- The global recolouring of a pair. -/
def pairGlob (π : Equiv.Perm (Fin d)) : Equiv.Perm (Config d L × Config d L) :=
  Equiv.prodCongr (globRecol π) (globRecol π)

/-- The pairs of configurations with the two-measurement weight of the Temperley--Lieb dynamics,
the branch of `x_n(w')` beyond the confluent with `x_n(w)`, and the recolourings which fix
`x_n(w)`. -/
def pairBranch (d L n : ℕ) (t : ℝ) : Branch d (Config d L × Config d L) where
  P := fun ω => tw (tlH d L) t ω.1 ω.2 / (d : ℝ) ^ L
  y := fun ω => stk ω.2 n
  kk := fun ω => cpl (stk ω.1 n) (stk ω.2 n)
  ll := fun ω => (stk ω.2 n).length
  loc := fun s a b => pairLoc n s a b
  glob := fun π => pairGlob π
  P_nonneg := fun ω => div_nonneg (tw_nonneg _ _ _ _) (by positivity)
  reduced := fun ω => reduced_stk ω.2 n
  ll_le := fun _ => le_rfl
  loc_P := fun s a b ω => by
    show tw (tlH d L) t (pairLocFun n s a b ω).1 (pairLocFun n s a b ω).2 / (d : ℝ) ^ L = _
    rw [tw_pairLocFun]
  loc_kk := fun s a b ω => cpl_pairLocFun n s a b ω
  loc_ll := fun s a b ω => length_stk_pairLocFun_snd n s a b ω
  loc_take := fun s a b ω => take_stk_pairLocFun_snd n s a b ω
  loc_get := fun s a b ω h1 h2 ha hb => getElem?_stk_pairLocFun_snd n s a b ω ⟨h1, h2⟩ ha hb
  glob_P := fun π ω => by
    show tw (tlH d L) t (globRecol π ω.1) (globRecol π ω.2) / (d : ℝ) ^ L = _
    rw [tw_globRecol]
  glob_kk := fun π ω => by
    show cpl (stk (globRecol π ω.1) n) (stk (globRecol π ω.2) n) = _
    rw [stk_globRecol, stk_globRecol, cpl_map]
  glob_ll := fun π ω => length_stk_globRecol π ω.2 n
  glob_y := fun π ω => stk_globRecol π ω.2 n

/-! ### Sums over pairs with the two-measurement weight -/

/-- The mean of `f(w, w')` over pairs with the two-measurement weight. -/
def pairAvg (t : ℝ) (f : Config d L → Config d L → ℝ) : ℝ :=
  (∑ w, ∑ w', tw (tlH d L) t w w' * f w w') / (d : ℝ) ^ L

theorem pairBranch_sum (n : ℕ) (t : ℝ) (f : Config d L × Config d L → ℝ) :
    ∑ ω, (pairBranch d L n t).P ω * f ω = pairAvg t fun w w' => f (w, w') := by
  unfold pairAvg
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w' _ => ?_
  show tw (tlH d L) t w w' / (d : ℝ) ^ L * f (w, w') = _
  ring

theorem pairAvg_mono (t : ℝ) {f g : Config d L → Config d L → ℝ} (h : ∀ w w', f w w' ≤ g w w') :
    pairAvg t f ≤ pairAvg t g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ =>
    mul_le_mul_of_nonneg_left (h w w') (tw_nonneg _ _ _ _)) (by positivity)

theorem pairAvg_add (t : ℝ) (f g : Config d L → Config d L → ℝ) :
    pairAvg t (fun w w' => f w w' + g w w') = pairAvg t f + pairAvg t g := by
  unfold pairAvg
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w' _ => by ring

theorem pairAvg_mul_left (t : ℝ) (c : ℝ) (f : Config d L → Config d L → ℝ) :
    pairAvg t (fun w w' => c * f w w') = c * pairAvg t f := by
  unfold pairAvg
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w' _ => by ring

/-- The first configuration of a pair is uniform. -/
theorem pairAvg_fst (t : ℝ) (f : Config d L → ℝ) : pairAvg t (fun w _ => f w) = avg f := by
  unfold pairAvg avg
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_mul, sum_tw_right tlH_conjTranspose, one_mul]

/-- The second configuration of a pair is uniform. -/
theorem pairAvg_snd (t : ℝ) (f : Config d L → ℝ) : pairAvg t (fun _ w' => f w') = avg f := by
  unfold pairAvg avg
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [← Finset.sum_mul, sum_tw_left tlH_conjTranspose, one_mul]

/-- eq:singlet-twomeas as a mean over pairs. -/
theorem pairAvg_sq_sub (t : ℝ) (g : Config d L → ℝ) :
    pairAvg t (fun w w' => (g w' - g w) ^ 2) =
      hs (evo (tlH d L) t (diagonal fun w => (g w : ℂ)) - diagonal fun w => (g w : ℂ)) /
        (d : ℝ) ^ L := by
  unfold pairAvg
  rw [hs_evo_diagonal_sub tlH_conjTranspose]

/-! ### The variance is at least the mean distance of the two positions -/

/-- The variance of the transferred charge is at least `χ` times half the mean change of the
depth of the walk at the cut, minus a constant. -/
theorem tlVar_ge_depth (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) {n : ℕ} (hn : n ≤ L)
    (t : ℝ) :
    chi q * (pairAvg (d := d) (L := L) t (fun w w' => |(dep w' n : ℝ) - dep w n|) / 2 - 9) ≤
      hs (evo (tlH d L) t (stagCharge q n) - stagCharge q n) / (d : ℝ) ^ L := by
  have hd0 : 0 < d := by omega
  set B := pairBranch d L n t with hB
  set A₀ : Config d L × Config d L → ℝ := fun ω =>
    ∑ i ∈ Ico (cpl (stk ω.1 n) (stk ω.2 n)) (stk ω.1 n).length, (-1 : ℝ) ^ i * lv q (stk ω.1 n) i
    with hA₀
  have hA : B.Rich A₀ := fun s a b ω => by
    show A₀ (pairLocFun n s a b ω) = A₀ ω
    simp only [hA₀]
    rw [cpl_pairLocFun, stk_pairLocFun_fst]
  have hll : ∀ ω, B.ll ω ≤ n := fun ω => length_stk_le ω.2 n
  have h := B.seg_sub_sq_ge hd hq (fun ω => cpl_le_right _ _) hll hA
  -- the right-hand side is the variance
  have hseg : ∀ ω : Config d L × Config d L, B.seg B.kk B.ll n q ω - A₀ ω =
      altSum q (stk ω.2 n) - altSum q (stk ω.1 n) := by
    intro ω
    rw [B.seg_eq_Ico B.kk B.ll q (ω := ω) (hll ω)]
    exact (altSum_sub_altSum q (stk ω.1 n) (stk ω.2 n)).symm
  have hrhs : ∑ ω, B.P ω * (B.seg B.kk B.ll n q ω - A₀ ω) ^ 2 =
      hs (evo (tlH d L) t (stagCharge q n) - stagCharge q n) / (d : ℝ) ^ L := by
    rw [stagCharge_eq_diagonal q hn, ← pairAvg_sq_sub]
    exact Eq.trans (Finset.sum_congr rfl fun ω _ => by rw [hseg])
      (pairBranch_sum n t (fun ω => (altSum q (stk ω.2 n) - altSum q (stk ω.1 n)) ^ 2))
  -- the total mass
  have hmass : ∑ ω, B.P ω = 1 := by
    have := pairBranch_sum (d := d) (L := L) n t (fun _ => 1)
    simp only [mul_one] at this
    rw [this, pairAvg_fst, avg_const hd0]
  -- the length of the geodesic
  have hlen : pairAvg (d := d) (L := L) t (fun w w' => |(dep w' n : ℝ) - dep w n|) / 2 ≤
      ∑ ω, B.P ω * Branch.len B.kk B.ll n ω := by
    rw [pairBranch_sum n]
    have hzero : pairAvg (d := d) (L := L) t (fun w w' => (dep w' n : ℝ) + (-1) * (dep w n : ℝ)) = 0 := by
      rw [pairAvg_add, pairAvg_mul_left, pairAvg_fst, pairAvg_snd]; ring
    have hhalf : pairAvg (d := d) (L := L) t (fun w w' => |(dep w' n : ℝ) - dep w n|) / 2 =
        pairAvg (d := d) (L := L) t (fun w w' => 1 / 2 * |(dep w' n : ℝ) - dep w n| +
          1 / 2 * ((dep w' n : ℝ) + (-1) * (dep w n : ℝ))) := by
      rw [pairAvg_add, pairAvg_mul_left, pairAvg_mul_left, hzero]; ring
    rw [hhalf]
    refine pairAvg_mono t fun w w' => ?_
    rw [Branch.len_eq B.kk B.ll (ω := (w, w')) (hll (w, w'))]
    have h1 : cpl (stk w n) (stk w' n) ≤ (stk w' n).length := cpl_le_right _ _
    have h2 : cpl (stk w n) (stk w' n) ≤ (stk w n).length := cpl_le_left _ _
    show _ ≤ (((stk w' n).length - cpl (stk w n) (stk w' n) : ℕ) : ℝ)
    rw [Nat.cast_sub h1]
    have h2' : (cpl (stk w n) (stk w' n) : ℝ) ≤ dep w n := by exact_mod_cast h2
    have h1' : (cpl (stk w n) (stk w' n) : ℝ) ≤ dep w' n := by exact_mod_cast h1
    show _ ≤ (dep w' n : ℝ) - cpl (stk w n) (stk w' n)
    rcases abs_cases ((dep w' n : ℝ) - dep w n) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  rw [hrhs, hmass, mul_one] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (chi_nonneg q)) h
  linarith

/-! ### From the second and fourth moments to the first -/

theorem abs_ge_sq_sub_four {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    x ^ 2 / lam - x ^ 4 / lam ^ 3 ≤ |x| := by
  have hy := abs_nonneg x
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : x ^ 4 = |x| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [h2, h4]
  generalize |x| = y at hy
  have key : 0 ≤ lam ^ 3 - lam ^ 2 * y + y ^ 3 := by
    rcases le_total y lam with h | h
    · nlinarith [mul_nonneg (sq_nonneg lam) (sub_nonneg.2 h), pow_nonneg hy 3]
    · nlinarith [mul_nonneg hy (mul_nonneg (sub_nonneg.2 h) (add_nonneg hy hlam.le)), sq_nonneg lam,
        sq_nonneg y]
  have h3 : 0 < lam ^ 3 := by positivity
  have e : y - (y ^ 2 / lam - y ^ 4 / lam ^ 3) = y * (lam ^ 3 - lam ^ 2 * y + y ^ 3) / lam ^ 3 := by
    field_simp
    ring
  have := div_nonneg (mul_nonneg hy key) h3.le
  linarith

theorem sub_pow_four_le (x y : ℝ) : (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
  have h2 : (x - y) ^ 4 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- The fourth moment of the change of the depth. -/
theorem pairAvg_dep_four (hd : 2 ≤ d) {n : ℕ} (hn : n ≤ L) (t : ℝ) :
    pairAvg (d := d) (L := L) t (fun w w' => ((dep w' n : ℝ) - dep w n) ^ 4) ≤
      16 * (80 * (n : ℝ) ^ 2 + 32 * n) := by
  have h1 : pairAvg (d := d) (L := L) t (fun w w' => ((dep w' n : ℝ) - dep w n) ^ 4) ≤
      pairAvg (d := d) (L := L) t (fun w w' => 8 * ((dep w' n : ℝ) - vel d * n) ^ 4 +
        8 * ((dep w n : ℝ) - vel d * n) ^ 4) := by
    refine pairAvg_mono t fun w w' => ?_
    have := sub_pow_four_le ((dep w' n : ℝ) - vel d * n) ((dep w n : ℝ) - vel d * n)
    rw [show (dep w' n : ℝ) - vel d * n - ((dep w n : ℝ) - vel d * n) = (dep w' n : ℝ) - dep w n by
      ring] at this
    linarith
  rw [pairAvg_add, pairAvg_mul_left, pairAvg_mul_left, pairAvg_fst, pairAvg_snd] at h1
  have h2 := avg_dep_four (d := d) (L := L) hd hn
  linarith

/-- The mean change of the depth in terms of its second and fourth moments. -/
theorem pairAvg_abs_ge (t : ℝ) (g : Config d L → Config d L → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    pairAvg t (fun w w' => g w w' ^ 2) / lam - pairAvg t (fun w w' => g w w' ^ 4) / lam ^ 3 ≤
      pairAvg t (fun w w' => |g w w'|) := by
  have h : pairAvg t (fun w w' => 1 / lam * g w w' ^ 2 + (-(1 / lam ^ 3)) * g w w' ^ 4) ≤
      pairAvg t (fun w w' => |g w w'|) := by
    refine pairAvg_mono t fun w w' => ?_
    have := abs_ge_sq_sub_four hlam (g w w')
    have e : 1 / lam * g w w' ^ 2 + (-(1 / lam ^ 3)) * g w w' ^ 4 =
        g w w' ^ 2 / lam - g w w' ^ 4 / lam ^ 3 := by ring
    rw [e]; exact this
  rw [pairAvg_add, pairAvg_mul_left, pairAvg_mul_left] at h
  have e : pairAvg t (fun w w' => g w w' ^ 2) / lam - pairAvg t (fun w w' => g w w' ^ 4) / lam ^ 3 =
      1 / lam * pairAvg t (fun w w' => g w w' ^ 2) +
        (-(1 / lam ^ 3)) * pairAvg t (fun w w' => g w w' ^ 4) := by ring
  rw [e]; exact h

/-- The lower bound of thm:singlet-bond on the chain of `2n` sites, when the ends of
the chain are outside the light cone of the cut; `lam` is a free parameter. -/
theorem tlVar_ge (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) {n r : ℕ} (hn : n = r + 3)
    (t : ℝ) (hε : (n : ℝ) * d * Real.exp (40 * d * |t|) / 4 ^ (r + 1) ≤ vel d / (2 * d))
    {lam : ℝ} (hlam : 0 < lam) :
    chi q * ((vel d ^ 2 * t ^ 2 / (6 * (d : ℝ) ^ 5 * n) / lam -
      16 * (80 * (n : ℝ) ^ 2 + 32 * n) / lam ^ 3) / 2 - 9) ≤ tlVar q n t := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  have h1 := tlVar_ge_depth (L := 2 * n) hd hq (n := n) (by omega) t
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (chi_nonneg q)) h1
  have h2 := pairAvg_abs_ge (d := d) (L := 2 * n) t (fun w w' => (dep w' n : ℝ) - dep w n) hlam
  have h4 := pairAvg_dep_four (d := d) (L := 2 * n) (by omega) (n := n) (by omega) t
  have h3 := depth_spread (d := d) (L := 2 * n) (by omega) (n := n) (r := r) (by omega) (by omega) t hε
  have e2 : pairAvg (d := d) (L := 2 * n) t (fun w w' => ((dep w' n : ℝ) - dep w n) ^ 2) =
      hs (evo (tlH d (2 * n)) t (depOp n) - depOp n) / (d : ℝ) ^ (2 * n) :=
    pairAvg_sq_sub (d := d) (L := 2 * n) t fun w => (dep w n : ℝ)
  rw [← e2] at h3
  have h5 : vel d ^ 2 * t ^ 2 / (6 * (d : ℝ) ^ 5 * n) ≤
      pairAvg (d := d) (L := 2 * n) t (fun w w' => ((dep w' n : ℝ) - dep w n) ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at h3
    linarith
  have h6 : vel d ^ 2 * t ^ 2 / (6 * (d : ℝ) ^ 5 * n) / lam ≤
      pairAvg (d := d) (L := 2 * n) t (fun w w' => ((dep w' n : ℝ) - dep w n) ^ 2) / lam :=
    div_le_div_of_nonneg_right h5 hlam.le
  have h7 : pairAvg (d := d) (L := 2 * n) t (fun w w' => ((dep w' n : ℝ) - dep w n) ^ 4) / lam ^ 3 ≤
      16 * (80 * (n : ℝ) ^ 2 + 32 * n) / lam ^ 3 :=
    div_le_div_of_nonneg_right h4 (by positivity)
  linarith

end Kpz.Singlet
