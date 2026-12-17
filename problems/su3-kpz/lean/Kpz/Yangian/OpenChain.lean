import Kpz.Yangian.Local
import Kpz.LaxFamily.Chain

/-!
# An ordered spin charge on an open interval

The commutator of each local interaction with the entire ordered sum
depends only on the pair on that bond. We prove this cancellation
before imposing the local test. Once the test holds, summing over
bonds leaves exactly the two end spins.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows
open scoped Kronecker

namespace Kpz.Yangian

variable {N d n : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

/-- Sum of the oriented pairs `-i[X_{x,y},q_x]` over the open interval.
Each Lie component gives a product of two one-site operators. -/
def ordered (q : One d) (L : ℕ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  -Complex.I • ∑ a, ∑ y : Fin L, (∑ x ∈ Iio y, loc x (adM (V.T a) q)) * loc y (V.T a)

/-- Every ordered pair contributes a Hermitian operator for a Hermitian probe. -/
theorem ordered_herm {q : One d} (hq : qᴴ = q) (L : ℕ) :
    (ordered V q L)ᴴ = ordered V q L := by
  have hp : ∀ (a : Fin N) (y : Fin L) (x : Fin L), x < y →
      (loc x (adM (V.T a) q) * loc y (V.T a))ᴴ =
        -(loc x (adM (V.T a) q) * loc y (V.T a)) := by
    intro a y x hxy
    rw [conjTranspose_mul, conjTranspose_loc, conjTranspose_loc, V.herm,
      loc_comm (ne_of_gt hxy), ad_apply, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, V.herm, hq, ← neg_sub, show ∀ M : One d, loc x (-M) = -loc x M
        from fun M => (locL x).map_neg M, neg_mul]
  unfold ordered
  rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul,
    ← smul_neg]
  congr 1
  rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, conjTranspose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x hx => hp a y x (mem_Iio.mp hx)

section Cancellation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Matrix ι ι ℂ}
    {A B : Fin (n + 1) → Matrix ι ι ℂ} (j : Fin n)

/-- The derivative is supported at the two endpoints of a single bond. -/
def OnBond (h : Matrix ι ι ℂ) (A : Fin (n + 1) → Matrix ι ι ℂ) : Prop :=
  (∀ x, x ≠ j.castSucc → x ≠ j.succ → adM h (A x) = 0) ∧
    adM h (A j.castSucc + A j.succ) = 0

variable {j}

lemma OnBond.deriv (hc : OnBond j h A) (x : Fin (n+1)) :
    adM h (A x) = (if x = j.castSucc then adM h (A j.castSucc) else 0)
                   - (if x = j.succ then adM h (A j.castSucc) else 0) := by
  have hs : j.succ.val = j.castSucc.val + 1 := rfl
  by_cases h₀ : x = j.castSucc
  · rw [ite_eq_left h₀, ite_eq_right (by omega), sub_zero, h₀]
  rw [ite_eq_right h₀]
  by_cases h₁ : x = j.succ
  · rw [ite_eq_left h₁, h₁, zero_sub, eq_neg_iff_add_eq_zero, add_comm, ← map_add, hc.2]
  rw [ite_eq_right h₁, hc.1 x h₀ h₁, sub_zero]

lemma OnBond.partialSum (hc : OnBond j h A) (y : Fin (n+1)) :
    adM h (∑ x ∈ Iio y, A x) = if y = j.succ then adM h (A j.castSucc) else 0 := by
  rw [map_sum, Finset.sum_congr rfl (fun x _ => hc.deriv x), Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', mem_Iio]
  have hs : j.succ.val = j.castSucc.val + 1 := rfl
  split_ifs <;> first | omega | simp

/-- A bond which conserves each of the two charges only sees the single
pair straddling that bond, even in a noncommutative matrix algebra. -/
theorem OnBond.ordered (ha : OnBond j h A) (hb : OnBond j h B) :
    adM h (∑ y, (∑ x ∈ Iio y, A x) * B y) = adM h (A j.castSucc * B j.succ) := by
  have hs : j.succ.val = j.castSucc.val + 1 := rfl
  let P := fun y => ∑ x ∈ Iio y, A x
  have hp : P j.succ = A j.castSucc + P j.castSucc := by
    have hi : Iio j.succ = insert j.castSucc (Iio j.castSucc) := by
      ext x; simp only [mem_Iio, mem_insert]; omega
    dsimp only [P]
    rw [hi, sum_insert (by simp)]
  change adM h (∑ y, P y * B y) = _
  rw [map_sum]
  simp only [ad_mul, Finset.sum_add_distrib]
  have h₁ : ∑ y, adM h (P y) * B y = adM h (A j.castSucc) * B j.succ := by
    dsimp only [P]
    simp only [ha.partialSum, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  have h₂ : ∑ y, P y * adM h (B y) = A j.castSucc * adM h (B j.succ) := by
    rw [Finset.sum_congr rfl (fun y _ => congrArg (P y * ·) (hb.deriv y))]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte]
    rw [hp, add_mul, hb.deriv j.succ, ite_eq_right (by omega), ite_eq_left rfl, zero_sub, mul_neg]
    abel
  rw [h₁, h₂]

end Cancellation

variable {V} [NeZero d] {h : Two d} {η : Bond d} {q : One d} {σ : ℝ}

theorem bond_at (he : η.h = toCfg h) (j : Fin n) :
    η.bondF 0 (n+1) j.val = padL d 0 (n+1) j.val 2 (toCfg h) := by
  rw [Bond.bondF, dite_eq_left (by omega), sub_zero, Int.toNat_natCast, he]

lemma pad_bond (j : Fin n) (A B : Two d) :
    padL d 0 (n+1) j.val 2 (toCfg (A * B)) =
      padL d 0 (n+1) j.val 2 (toCfg A) * padL d 0 (n+1) j.val 2 (toCfg B) := by
  rw [toCfg_mul, padL_mul (by omega)]

lemma ad_pad (j : Fin n) (A B : Two d) :
    padL d 0 (n+1) j.val 2 (toCfg (adM A B)) =
      adM (padL d 0 (n+1) j.val 2 (toCfg A)) (padL d 0 (n+1) j.val 2 (toCfg B)) := by
  rw [ad_apply, toCfg_sub, map_sub, pad_bond, pad_bond, ad_apply]

lemma pad_left (j : Fin n) (A : One d) :
    padL d 0 (n+1) j.val 2 (toCfg (A ⊗ₖ 1)) = loc j.castSucc A := by
  rw [toCfg_kron_one, padL_loc (by omega) 0 0 j.castSucc (by simp)]

lemma pad_right (j : Fin n) (A : One d) :
    padL d 0 (n+1) j.val 2 (toCfg (1 ⊗ₖ A)) = loc j.succ A := by
  rw [toCfg_one_kron, padL_loc (by omega) 0 1 j.succ (by simp)]

theorem onBond_of_comm (he : η.h = toCfg h) (j : Fin n)
    (hc : h * (q ⊗ₖ 1 + 1 ⊗ₖ q) = (q ⊗ₖ 1 + 1 ⊗ₖ q) * h) :
    OnBond j (η.bondF 0 (n+1) j.val) (fun x => loc x q) := by
  constructor
  · intro x h₀ h₁
    have hs : j.succ.val = j.val + 1 := rfl
    have hc : j.castSucc.val = j.val := rfl
    exact ad_eq_zero (comm_loc_iff x (η.comm_bondF 0 j.val x (by omega) (by omega)) q)
  · simp only
    rw [← pad_left, ← pad_right, ← map_add, ← toCfg_add, bond_at he, ← ad_pad,
      ad_eq_zero hc]
    simp [toCfg]

omit [NeZero d] in
lemma Invariant.ad_act (hi : Invariant V h) (a : Fin N) (v : Fin N → ℝ) :
    h * (adM (V.T a) (V.act v) ⊗ₖ 1 + 1 ⊗ₖ adM (V.T a) (V.act v)) =
    (adM (V.T a) (V.act v) ⊗ₖ 1 + 1 ⊗ₖ adM (V.T a) (V.act v)) * h := by
  rw [ad_apply, V.comm_act, smul_kronecker, kronecker_smul, ← smul_add, mul_smul_comm,
    smul_mul_assoc, hi.act]

omit [NeZero d] in
lemma coupling_ad (V : Rep G (Fin d)) (q : One d) :
    adM (coupling V) (q ⊗ₖ 1) = ∑ a, adM (V.T a) q ⊗ₖ V.T a := by
  simp only [ad_apply, coupling, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← mul_kronecker_mul, mul_one, one_mul, sub_kron]

lemma pad_kron (j : Fin n) (A B : One d) :
    padL d 0 (n+1) j.val 2 (toCfg (A ⊗ₖ B)) = loc j.castSucc A * loc j.succ B := by
  rw [← pad_left, ← pad_right, ← pad_bond, ← mul_kronecker_mul, mul_one, one_mul]

lemma pad_coupling (V : Rep G (Fin d)) (q : One d) (j : Fin n) :
    padL d 0 (n+1) j.val 2 (toCfg (adM (coupling V) (q ⊗ₖ 1))) =
      ∑ a, loc j.castSucc (adM (V.T a) q) * loc j.succ (V.T a) := by
  rw [coupling_ad]
  have hs : ∀ A : Fin N → Two d, toCfg (∑ x, A x) = ∑ x, toCfg (A x) :=
    fun A => (reindexAlgEquiv ℂ ℂ (cfgEquiv d)).map_sum A _
  rw [hs, map_sum]
  simp only [pad_kron]

/-- Even when the test fails, the commutator with each interaction is
the translate of the double commutator appearing in the local test. -/
theorem bond_ordered (he : η.h = toCfg h) (hi : Invariant V h)
    (v : Fin N → ℝ) (j : Fin n) :
    Complex.I • adM (η.bondF 0 (n+1) j.val) (ordered V (V.act v) (n+1)) =
      padL d 0 (n+1) j.val 2 (toCfg (adM h (adM (coupling V) (V.act v ⊗ₖ 1)))) := by
  rw [ordered, map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    ad_pad, pad_coupling, ← bond_at he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (onBond_of_comm he j (hi.ad_act a v)).ordered (onBond_of_comm he j (hi a))

/-- Local conservation of the ordered charge. The derivative of each
bond is the difference of its two spins in the same orientation. -/
theorem Test.bond (he : η.h = toCfg h) (hi : Invariant V h)
    {v : Fin N → ℝ} (ht : Test V h σ (V.act v)) (j : Fin n) :
    Complex.I • (η.bondF 0 (n+1) j.val * ordered V (V.act v) (n+1)
      - ordered V (V.act v) (n+1) * η.bondF 0 (n+1) j.val) =
      (σ : ℂ) • (loc j.castSucc (V.act v) - loc j.succ (V.act v)) := by
  unfold Test at ht
  rw [← ad_apply, bond_ordered he hi, ht, toCfg_smul, toCfg_sub, map_smul, map_sub,
    pad_left, pad_right]

theorem HZ_bonds (η : Bond d) (n : ℕ) :
    η.HZ 0 (n+1) = ∑ j : Fin n, η.bondF 0 (n+1) j.val := by
  have hh : η.HZ 0 (n+1) = ∑ j : Fin (n+1), η.bondF 0 (n+1) j.val := by
    symm
    unfold Bond.HZ
    refine sum_bij (fun j _ => (j.val : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _
      rw [mem_Ico]
      omega
    · intro i _ j _ h
      omega
    · intro x hx
      rw [mem_Ico] at hx
      exact ⟨⟨x.toNat, by omega⟩, mem_univ _, by simp [Int.toNat_of_nonneg hx.1]⟩
  rw [hh, Fin.sum_univ_castSucc]
  have hz : η.bondF 0 (n+1) (Fin.last n).val = 0 := by
    rw [Fin.val_last, Bond.bondF, dite_eq_right (by omega)]
  simp only [Fin.val_castSucc, hz, add_zero]

lemma spin_telescope {M : Type*} [AddCommGroup M] (A : Fin (n+1) → M) :
    ∑ j : Fin n, (A j.castSucc - A j.succ) = A 0 - A (Fin.last n) := by
  have ht := (Fin.sum_univ_castSucc A).symm.trans (Fin.sum_univ_succ A)
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact ht

/-- In the open chain the derivative is supported only at the ends. -/
theorem Test.interval (he : η.h = toCfg h) (hi : Invariant V h)
    {v : Fin N → ℝ} (ht : Test V h σ (V.act v)) (n : ℕ) :
    Complex.I • (η.HZ 0 (n+1) * ordered V (V.act v) (n+1)
      - ordered V (V.act v) (n+1) * η.HZ 0 (n+1)) =
      (σ : ℂ) • (loc 0 (V.act v) - loc (Fin.last n) (V.act v)) := by
  rw [HZ_bonds, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  simp_rw [ht.bond he hi, ← Finset.smul_sum]
  exact congrArg ((σ : ℂ) • ·) (spin_telescope (fun x => loc x (V.act v)))

/-- The test on a single nonzero spin gives the boundary equation in
every direction, on every finite open chain. -/
theorem Test.all_intervals (he : η.h = toCfg h) (hi : Invariant V h)
    {y : Fin N → ℝ} (hy : y ≠ 0) (ht : Test V h σ (V.act y)) (v : Fin N → ℝ) (n : ℕ) :
    Complex.I • (η.HZ 0 (n+1) * ordered V (V.act v) (n+1)
      - ordered V (V.act v) (n+1) * η.HZ 0 (n+1)) =
      (σ : ℂ) • (loc 0 (V.act v) - loc (Fin.last n) (V.act v)) :=
  (ht.all hi hy v).interval he hi n

end Kpz.Yangian
