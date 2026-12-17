import Kpz.ThermalState.Limit
import Kpz.Yangian.Cut
import Kpz.CurrentBound.LocalCurrent

/-!
# Thermal response on an open spin chain

The algebraic test on a single Lie direction fixes both the full
ordered-charge commutator and its restriction to the energy on any
subinterval. Thus the exact finite-size error can be expressed using
three kinds of correlations of physical sites and bonds.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- The bonds between two sites, excluding the right endpoint. -/
def between (l r : Fin (n+1)) :=
  univ.filter fun j : Fin n => l.val ≤ j.val ∧ j.val < r.val

@[simp] lemma mem_between {l r : Fin (n+1)} {j : Fin n} :
    j ∈ between l r ↔ l.val ≤ j.val ∧ j.val < r.val := by simp [between]

/-- Telescoping on a subinterval without changing the ambient configuration space. -/
lemma sum_between_sub {M : Type*} [AddCommGroup M] (f : Fin (n+1) → M)
    {l r : Fin (n+1)} (hlr : l ≤ r) :
    ∑ j ∈ between l r, (f j.castSucc - f j.succ) = f l - f r := by
  let g (i : ℕ) := if hi : i < n+1 then f ⟨i,hi⟩ else 0
  have hg (i : Fin (n+1)) : g i.val = f i := dite_eq_left i.isLt
  have hs : ∑ j ∈ between l r, (f j.castSucc - f j.succ) =
      ∑ i ∈ Ico l.val r.val, (g i - g (i+1)) := by
    refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · simp only [mem_between, mem_Ico, imp_self, implies_true]
    · exact fun _ _ _ _ e => Fin.ext e
    · intro i hi
      rw [mem_Ico] at hi
      exact ⟨⟨i, by omega⟩, mem_between.mpr hi, rfl⟩
    · intro j _
      exact congrArg₂ (· - ·) (hg j.castSucc).symm (hg j.succ).symm
  rw [hs, sum_Ico_eq_sub _ (show l.val ≤ r.val from hlr),
    sum_range_sub', sum_range_sub', hg, hg]
  abel

/-- The energy of the specified bonds, acting on the full open chain. -/
def bondEnergy (η : Bond d) {n : ℕ} (s : Finset (Fin n)) :=
  ∑ j ∈ s, η.bondF 0 (n+1) (j.val : ℤ)

theorem interior_deriv (he : η.h = toCfg h) (hi : Invariant V h)
    {v : Fin N → ℝ} (ht : Test V h σ (V.act v))
    {l r : Fin (n+1)} (hlr : l ≤ r) :
    spinDeriv (bondEnergy η (between l r)) (ordered V (V.act v) (n+1)) =
      (σ : ℂ) • (loc l (V.act v) - loc r (V.act v)) := by
  rw [spinDeriv, bondEnergy, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  simp_rw [ht.bond he hi, ← Finset.smul_sum]
  exact congrArg ((σ : ℂ) • ·) (sum_between_sub (fun i => loc i (V.act v)) hlr)

theorem energy_compl (η : Bond d) (s : Finset (Fin n)) :
    η.HZ 0 (n+1) - bondEnergy η s = bondEnergy η sᶜ := by
  rw [HZ_bonds, bondEnergy, bondEnergy, ← sum_add_sum_compl s, add_sub_cancel_left]

/-- The current leaving the left part of an open chain is on the single bond `j`. -/
theorem current_left (he : η.h = toCfg h) (hi : Invariant V h)
    (v : Fin N → ℝ) (j : Fin n) :
    current (η.HZ 0 (n+1)) (left j.succ (V.act v)) =
      -spinDeriv (η.bondF 0 (n+1) (j.val : ℤ)) (loc j.castSucc (V.act v)) := by
  have hp (i : Fin n) : adM (η.bondF 0 (n+1) (i.val : ℤ)) (left j.succ (V.act v)) =
      if j = i then adM (η.bondF 0 (n+1) (i.val : ℤ)) (loc i.castSucc (V.act v)) else 0 := by
    simpa only [left, Fin.succ_inj] using
      (onBond_of_comm he i (hi.act v)).partialSum j.succ
  rw [current, spinDeriv, spinDeriv, HZ_bonds, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [← ad_apply, hp, sum_ite_eq, mem_univ, ↓reduceIte]

/-- Summing current pairings over the Lie basis eliminates the structure constants. -/
theorem kubo_cut_trace (V : Rep G (Fin d)) (k : Fin (n+1)) (β : ℝ) (η : Bond d) :
    ∑ a, (β:ℂ) * kubo (η.HZ 0 (n+1)) β (ordered V (V.T a) (n+1))
        (current (η.HZ 0 (n+1)) (left k (V.T a))) =
      -(G.Cadj : ℂ) * ∑ a, gibbs (η.HZ 0 (n+1)) β
        (left k (V.T a) * right k (V.T a)) := by
  simp_rw [kubo_current]
  rw [← gibbs_sum, ← gibbs_sum, ← gibbs_smul]
  exact congrArg (gibbs _ β) (cut_contraction V k)

/-- The thermal derivative of the crossing sum in a direction,
with its two error terms. -/
theorem response_on_chain (he : η.h = toCfg h) (hi : Invariant V h)
    {v : Fin N → ℝ} (ht : Test V h σ (V.act v)) (k : Fin (n+1))
    {l r : Fin (n+1)} (hlr : l ≤ r) (β : ℝ) :
    let q := V.act v
    let H := η.HZ 0 (n+1)
    let Q := left k q
    let Y := ordered V q (n+1)
    response H Q Y β =
      (σ:ℂ) * gibbs H β ((loc l q - loc r q) * Q)
      - (β:ℂ) * ((σ:ℂ) * kubo H β (loc 0 q - loc (Fin.last n) q)
        (centered H β (bondEnergy η (between l r)) * Q))
      - connected H β (bondEnergy η (between l r)ᶜ) (spinDeriv Q Y) := by
  dsimp only
  rw [← energy_compl]
  exact response_of_ends _ _ _ _ _ (ht.interval he hi n) (interior_deriv he hi ht hlr)



/-- At zero inverse temperature each spin component pairs only with its
own site in a sum over a set of sites. -/
theorem trace_loc_sum (H : Matrix (Cfg d n) (Cfg d n) ℂ) {q : One d} (hq : trace q = 0)
    (i : Fin n) (s : Finset (Fin n)) :
    gibbs H 0 (loc i q * ∑ j ∈ s, loc j q) = if i ∈ s then ntr (q*q) else 0 := by
  have hp (j : Fin n) : gibbs H 0 (loc i q * loc j q) =
      if i = j then ntr (q*q) else 0 := by
    rw [gibbs_zero_beta]
    split_ifs with hij
    · subst j
      rw [loc_mul_loc, Kpz.CurrentBound.trace_loc, ntr]
      unfold Cfg
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        mul_div_cancel_right₀]
      exact pow_ne_zero _ (by exact_mod_cast NeZero.ne d)
    · rw [Kpz.CurrentBound.trace_loc_loc hij, hq, mul_zero, zero_mul, zero_div]
  rw [Finset.mul_sum, gibbs_sum]
  simp only [hp, sum_ite_eq]

theorem trace_loc_left (H : Matrix (Cfg d n) (Cfg d n) ℂ) {q : One d} (hq : trace q = 0)
    (i k : Fin n) :
    gibbs H 0 (loc i q * left k q) = if i < k then ntr (q*q) else 0 := by
  simp only [left, trace_loc_sum H hq, mem_Iio]

/-- The current overlap at zero inverse temperature is exactly the local
susceptibility times the Yangian end coefficient on every open chain. -/
theorem overlap_chain_zero (he : η.h = toCfg h) (hi : Invariant V h)
    {v : Fin N → ℝ} (ht : Test V h σ (V.act v)) (j : Fin n) :
    overlap (η.HZ 0 (n+1)) (left j.succ (V.act v)) (ordered V (V.act v) (n+1)) 0 =
      (σ : ℂ) * ntr (V.act v * V.act v) := by
  have hs : spinDeriv (η.HZ 0 (n+1)) (ordered V (V.act v) (n+1)) =
      (σ:ℂ) • (loc 0 (V.act v) - loc (Fin.last n) (V.act v)) := ht.interval he hi n
  rw [overlap_zero, response, connected_crossing, hs, Complex.ofReal_zero, zero_mul,
    zero_sub, neg_neg, Matrix.smul_mul, gibbs_smul, Matrix.sub_mul, gibbs_sub,
    trace_loc_left _ (V.trace_act v), trace_loc_left _ (V.trace_act v),
    ite_eq_left (show (0:Fin (n+1)) < j.succ from Nat.succ_pos _),
    ite_eq_right (show ¬ Fin.last n < j.succ from Nat.not_lt.mpr j.isLt), sub_zero]

theorem overlap_chain_zero_pos (he : η.h = toCfg h) (hi : Invariant V h)
    {v : Fin N → ℝ} (ht : Test V h σ (V.act v)) (hσ : 0 < σ)
    (hc : 0 < V.cT) (hv : v ≠ 0) (j : Fin n) :
    0 < (overlap (η.HZ 0 (n+1)) (left j.succ (V.act v))
      (ordered V (V.act v) (n+1)) 0).re := by
  have hp := re_ntr_conjTranspose_mul_self_pos _ (V.act_ne_zero hc v hv)
  rw [V.act_herm] at hp
  rw [overlap_chain_zero he hi ht j, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos hσ hp

end Kpz.ThermalState
