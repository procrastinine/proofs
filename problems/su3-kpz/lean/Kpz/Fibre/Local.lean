import Kpz.Fibre.Anchor

/-!
# The fibre of a local vector

sec:fibers.

* `fib k B = Σ_j e^{ikj} B^{(j)}` (sec:fibers), defined for every `B ∈ ℋ` and every real `k` as a
  `tsum` (it is the manuscript's fibre whenever the series converges, in particular for local
  `B`, where it is a finite sum: `fib_eq_sum`).  It always lies in `𝒦_f` (`fib_mem`);
  `fibK k B` is `fib k B` as an element of the type `Kf d`.
* `sum_norm_comp_sq`: `‖B‖² = Σ_j ‖B^{(j)}‖²` for local `B ∈ ℋ₀` (sec:fibers).
* `hasFib_local`: a local `B ∈ ℋ₀` has the fibre `fib k B` at every `k`.
* `norm_fib_sq_le`: `‖B[k]‖² ≤ ℓ ‖B‖²` for `B ∈ ℋ₀` supported in an interval of `ℓ` sites
  (sec:fibers), for every `k`.
* `fib_of_Kf`: `A[k] = A` for `A ∈ 𝒦_f` (sec:fibers); `fib_Sh`: `(𝖲^n B)[k] = e^{ikn} B[k]`.
* `fib_mem_HL`, `fib_noOneSite`: `B[k]` is local with the span of `B`, and has no one-site part
  if `B` has none (sec:fibers, prop:localize-products).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Setting

variable {d : ℕ} [NeZero d]

/-- The fibre `B[k] = Σ_j e^{ikj} B^{(j)}` (sec:fibers). -/
def fib (k : ℝ) (B : Hs d) : Hs d := ∑' j : ℤ, ph k j • comp j B

lemma fib_mem (k : ℝ) (B : Hs d) : fib k B ∈ Kf d := by
  unfold fib
  by_cases hs : Summable fun j : ℤ => ph k j • comp j B
  · exact isClosed_Kf.mem_of_tendsto hs.hasSum
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (comp_mem j B))
  · rw [tsum_eq_zero_of_not_summable hs]; exact Submodule.zero_mem _

/-- The fibre as an element of the fibre space `Kf d`. -/
def fibK (k : ℝ) (B : Hs d) : Kf d := ⟨fib k B, fib_mem k B⟩

@[simp] lemma coe_fibK (k : ℝ) (B : Hs d) : ((fibK k B : Kf d) : Hs d) = fib k B := rfl

/-- For a local vector the fibre is a finite sum. -/
lemma fib_eq_sum (k : ℝ) {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) :
    fib k B = ∑ j ∈ Finset.Ico a (a + n), ph k j • comp j B := by
  unfold fib
  refine tsum_eq_sum fun j hj => ?_
  rw [comp_eq_zero hB (fun h => hj (Finset.mem_Ico.2 h)), smul_zero]

/-- `A[k] = A` for `A ∈ 𝒦_f` (sec:fibers). -/
lemma fib_of_Kf (k : ℝ) {b : Hs d} (hb : b ∈ Kf d) : fib k b = b := by
  unfold fib
  rw [tsum_eq_single 0 fun j hj => by rw [comp_of_Kf hb, if_neg hj, smul_zero], ph_zero,
    one_smul, comp_of_Kf hb, if_pos rfl]

/-- `(𝖲^n B)[k] = e^{ikn} B[k]` (sec:fibers). -/
lemma fib_Sh (k : ℝ) (n : ℤ) (B : Hs d) : fib k (Sh n B) = ph k n • fib k B := by
  unfold fib
  rw [← tsum_const_smul'' (ph k n)]
  rw [← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addRight]
  rw [comp_Sh, add_sub_cancel_right, smul_smul, ← ph_add, add_comm]

lemma fib_add (k : ℝ) {a : ℤ} {n : ℕ} {B B' : Hs d} (hB : B ∈ HL (Iv a n))
    (hB' : B' ∈ HL (Iv a n)) : fib k (B + B') = fib k B + fib k B' := by
  rw [fib_eq_sum k hB, fib_eq_sum k hB', fib_eq_sum k (Submodule.add_mem _ hB hB'),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [comp_add, smul_add]

lemma fib_smul (k : ℝ) (c : ℂ) (B : Hs d) : fib k (c • B) = c • fib k B := by
  unfold fib
  rw [← tsum_const_smul'' c]
  exact tsum_congr fun j => by rw [comp_smul, smul_comm]

lemma fib_sum (k : ℝ) {a : ℤ} {n : ℕ} {ι : Type*} (t : Finset ι) {B : ι → Hs d}
    (hB : ∀ i ∈ t, B i ∈ HL (Iv a n)) : fib k (∑ i ∈ t, B i) = ∑ i ∈ t, fib k (B i) := by
  rw [fib_eq_sum k (Submodule.sum_mem _ hB)]
  have h : ∀ i ∈ t, fib k (B i) = ∑ j ∈ Finset.Ico a (a + n), ph k j • comp j (B i) :=
    fun i hi => fib_eq_sum k (hB i hi)
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold comp; rw [map_sum, map_sum, Finset.smul_sum]

/-- `‖B‖² = Σ_j ‖B^{(j)}‖²` for a local `B ∈ ℋ₀` (sec:fibers). -/
theorem sum_norm_comp_sq {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    ∑ j ∈ Finset.Ico a (a + n), ‖comp j B‖ ^ 2 = ‖B‖ ^ 2 := by
  have h1 : (((‖B‖ ^ 2 : ℝ)) : ℂ) = ⟪B, B⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪B, B⟫_ℂ = ∑ j ∈ Finset.Ico a (a + n), (((‖comp j B‖ ^ 2 : ℝ)) : ℂ) := by
    conv_lhs => rw [local_decomp hB h0]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [(Sh j).inner_map_map, inner_self_eq_norm_sq_to_K]; norm_cast
    · intro j' _ hj'
      exact inner_Sh_Kf (comp_mem j B) (comp_mem j' B) (Ne.symm hj')
    · intro h; exact absurd hj h
  rw [h2] at h1
  exact_mod_cast h1.symm

/-- `‖J_{r,k} B‖ ≤ Σ_j ‖B^{(j)}‖` for a local `B ∈ ℋ₀`. -/
lemma norm_Jz_local_le (k : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {a : ℤ} {n : ℕ} {B : Hs d}
    (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    ‖Jz k r B‖ ≤ ∑ j ∈ Finset.Ico a (a + n), ‖comp j B‖ := by
  conv_lhs => rw [local_decomp hB h0]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Sh_Jz k hr0 hr1, LinearIsometryEquiv.norm_map, norm_Jz k hr0 hr1 (comp_mem j B)]

lemma sum_norm_comp_le {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    ∑ j ∈ Finset.Ico a (a + n), ‖comp j B‖ ≤ Real.sqrt n * ‖B‖ := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.Ico a (a + n)) (f := fun j => ‖comp j B‖)
  rw [sum_norm_comp_sq hB h0, Int.card_Ico] at h
  have hc : ((a + (n : ℤ) - a).toNat : ℝ) = n := by
    rw [add_sub_cancel_left]; simp
  rw [hc] at h
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico a (a + n), ‖comp j B‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : (Real.sqrt n * ‖B‖) ^ 2 = n * ‖B‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (pow_le_pow_iff_left₀ hnn (by positivity) two_ne_zero).1 (by rw [h2]; exact h)

/-- `‖J_{r,k} B‖ ≤ √ℓ ‖B‖` for `B ∈ ℋ₀` supported in an interval of `ℓ` sites. -/
lemma norm_Jz_local_le' (k : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {a : ℤ} {n : ℕ} {B : Hs d}
    (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) : ‖Jz k r B‖ ≤ Real.sqrt n * ‖B‖ :=
  (norm_Jz_local_le k hr0 hr1 hB h0).trans (sum_norm_comp_le hB h0)

/-- **A local `B ∈ ℋ₀` has the fibre `B[k]` at every `k`.** -/
theorem hasFib_local (k : ℝ) {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    HasFib k B (fib k B) := by
  rw [fib_eq_sum k hB]
  conv_lhs => rw [local_decomp hB h0]
  exact HasFib.sum _ fun j _ => (hasFib_self k (comp_mem j B)).shift j

/-- **The fibre norm bound** (sec:fibers): `‖B[k]‖ ≤ √ℓ ‖B‖` for every `k`. -/
theorem norm_fib_le (k : ℝ) {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    ‖fib k B‖ ≤ Real.sqrt n * ‖B‖ := by
  rw [fib_eq_sum k hB]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul, norm_ph, one_mul]
  exact sum_norm_comp_le hB h0

/-- sec:fibers: `‖B[k]‖² ≤ ℓ ‖B‖²` for every `k`. -/
theorem norm_fib_sq_le (k : ℝ) {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    ‖fib k B‖ ^ 2 ≤ n * ‖B‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_fib_le k hB h0) 2
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h

/-! ### Locality of the fibre -/

lemma HL_inter {Λ Λ' : Set ℤ} {v : Hs d} (h : v ∈ HL Λ) (h' : v ∈ HL Λ') : v ∈ HL (Λ ∩ Λ') := by
  intro w hw
  by_cases h1 : SuppIn Λ w
  · exact h' w fun h2 => hw fun x hx => ⟨h1 hx, h2 hx⟩
  · exact h w h1

/-- `B[k]` is supported in `[-ℓ+1, 0]` if `B` is supported in an interval of `ℓ` sites
(sec:fibers). -/
theorem fib_mem_HL (k : ℝ) {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) :
    fib k B ∈ HL (Iv (-(n : ℤ) + 1) n) := by
  rw [fib_eq_sum k hB]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have h1 := HL_inter (comp_mem_HL hB j) (Kf_le_Iic (comp_mem j B))
  refine HL_mono (fun x hx => ?_) h1
  have hj' := Finset.mem_Ico.1 hj
  simp only [Iv, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iic] at hx ⊢
  omega

lemma shW_single (j x : ℤ) (a : Lt d) :
    shW j (Finsupp.single x a : Word d) = Finsupp.single (x + j) a := by
  refine Finsupp.ext fun y => ?_
  rw [shW_apply]
  by_cases h : y = x + j
  · subst h; simp
  · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (show y - j ≠ x by omega)]

/-- If `B` has no one-site part at any site, `B[k]` has no one-site part at `0` (prop:localize-products). -/
theorem fib_noOneSite (k : ℝ) {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n))
    (h1 : ∀ x : ℤ, NoOneSite x B) : NoOneSite 0 (fib k B) := by
  intro l hl
  rw [fib_eq_sum k hB, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply]
  have ha : Anch (Finsupp.single (0 : ℤ) l : Word d) := by
    refine ⟨by simpa using hl, fun x hx => ?_⟩
    have hx0 : x = 0 := by simpa using Finsupp.support_single_subset hx
    rw [hx0]; exact (show (0 : ℤ) ≤ 0 by rfl)
  rw [comp_apply_pos _ _ ha, shW_single, zero_add, h1 j l hl, smul_zero]

end Kpz.Fibre
