import Kpz.Setting.Basic
import Mathlib

/-!
# Translation fibres: the fibre space and the fibre of a vector

sec:fibers.

* `Rm j w`: the rightmost point of the support of the word `w` is `j`; `Anch = Rm 0`.
* `Kf d ⊂ ℋ₀`: the closed span of the anchored words (sec:fibers, `𝒦_f`); `PK` is the orthogonal
  projection onto it.
* `comp j B = PK (𝖲^{-j} B)`: the component `B^{(j)} ∈ 𝒦_f` (sec:fibers), so that
  `B = Σ_j 𝖲^j B^{(j)}` (`local_decomp` for local `B ∈ ℋ₀`).
* `fib k B = Σ_j e^{ikj} B^{(j)}` (sec:fibers); for local `B` the sum is finite (`fib_eq_sum`).
* `Rz ζ = Σ_{n ≥ 0} ζ^n 𝖲^n = (1 - ζ𝖲)^{-1}` for `|ζ| < 1`, and the wave packets
  `Jz k r = √(1-r²) Rz (r e^{-ik})`.  `Jz k r` is isometric on `𝒦_f` (`inner_Jz`), commutes with
  every bounded operator commuting with `𝖲` (`ShComm.Jz`), and `Jz k r b` is an approximate
  eigenvector of `𝖲` with eigenvalue `e^{ik}` (`norm_Sh_Jz_sub_le`).
* `HasFib k B b`: `b ∈ 𝒦_f` and `‖Jz k r (B - b)‖ → 0` as `r ↑ 1`.  This is the notion of
  "`b` is the fibre of `B` at `k`" used throughout `Kpz.Fibre`; it is defined for *every* real `k`.
  A local `B ∈ ℋ₀` has the fibre `fib k B` (`hasFib_local`); fibres are unique, linear, and
  compatible with `𝖲` (`HasFib.shift`: `𝖲^n B` has fibre `e^{ikn} b`), with bounded operators
  commuting with `𝖲` (`HasFib.apply_iff`) and with dominated series (`HasFib.tsum`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Setting

variable {d : ℕ} [NeZero d]

lemma EL_mem_H0 (Λ : Set ℤ) {v : Hs d} (hv : v ∈ H0) : EL Λ v ∈ H0 := by
  rw [mem_H0] at hv ⊢
  have hz : SuppIn Λ (0 : Word d) := by intro x hx; simp at hx
  rw [EL, cproj_apply_pos _ hz, hv]

/-! ### Anchored words -/

/-- The rightmost point of the support of `w` is `j`. -/
def Rm (j : ℤ) (w : Word d) : Prop := w j ≠ 0 ∧ SuppIn (Set.Iic j) w

/-- `w` is anchored: the rightmost point of its support is `0` (sec:fibers). -/
def Anch (w : Word d) : Prop := Rm 0 w

lemma Rm.unique {j j' : ℤ} {w : Word d} (h : Rm j w) (h' : Rm j' w) : j = j' := by
  have h1 : j ≤ j' := h'.2 (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h.1))
  have h2 : j' ≤ j := h.2 (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h'.1))
  exact le_antisymm h1 h2

lemma Rm.ne_zero {j : ℤ} {w : Word d} (h : Rm j w) : w ≠ 0 := fun e => h.1 (by rw [e]; rfl)

lemma rm_shW {j n : ℤ} {w : Word d} : Rm j (shW n w) ↔ Rm (j - n) w := by
  unfold Rm
  rw [shW_apply]
  refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have hx' : x + n ∈ ((shW n w).support : Set ℤ) := by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, shW_apply, add_sub_cancel_right]
      exact Finsupp.mem_support_iff.1 hx
    have := h hx'
    simp only [Set.mem_Iic] at this ⊢; omega
  · have hx' : x - n ∈ (w.support : Set ℤ) := by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      have := Finsupp.mem_support_iff.1 hx
      rwa [shW_apply] at this
    have := h hx'
    simp only [Set.mem_Iic] at this ⊢; omega

lemma anch_shW {j : ℤ} {w : Word d} : Anch (shW (-j) w) ↔ Rm j w := by
  unfold Anch; rw [rm_shW]; simp

/-- A nonempty word has a rightmost point; if the word is supported in `[a, a+n-1]`, so is the
point. -/
lemma exists_rm {w : Word d} (hw : w ≠ 0) : ∃ j, Rm j w := by
  have hne : w.support.Nonempty := Finsupp.support_nonempty_iff.2 hw
  refine ⟨w.support.max' hne, Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne), fun x hx => ?_⟩
  exact Finset.le_max' _ x hx

lemma Rm.mem_of_suppIn {j : ℤ} {w : Word d} (h : Rm j w) {Λ : Set ℤ} (hw : SuppIn Λ w) : j ∈ Λ :=
  hw (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h.1))

/-! ### The fibre space -/

/-- The orthogonal projection onto `𝒦_f`. -/
def PK : Hs d →L[ℂ] Hs d := cproj Anch

variable (d) in
/-- `𝒦_f`: the closed span of the words whose support has rightmost point `0` (sec:fibers). -/
def Kf : Submodule ℂ (Hs d) where
  carrier := {v | ∀ w, ¬ Anch w → v w = 0}
  add_mem' {v v'} hv hv' w hw := by
    show (v + v') w = 0; rw [lp.coeFn_add, Pi.add_apply, hv w hw, hv' w hw, add_zero]
  zero_mem' w _ := rfl
  smul_mem' c v hv w hw := by
    show (c • v) w = 0; rw [lp.coeFn_smul, Pi.smul_apply, hv w hw, smul_zero]

lemma mem_Kf {v : Hs d} : v ∈ Kf d ↔ ∀ w, ¬ Anch w → v w = 0 := Iff.rfl

lemma PK_mem (v : Hs d) : PK v ∈ Kf d := fun _ hw => cproj_apply_neg v hw

lemma PK_of_mem {v : Hs d} (hv : v ∈ Kf d) : PK v = v := by
  refine ext_coef fun w => ?_
  by_cases h : Anch w
  · exact cproj_apply_pos v h
  · rw [PK, cproj_apply_neg v h, hv w h]

lemma isClosed_Kf : IsClosed ((Kf d : Submodule ℂ (Hs d)) : Set (Hs d)) := by
  have : ((Kf d : Submodule ℂ (Hs d)) : Set (Hs d)) = ⋂ w ∈ {w : Word d | ¬ Anch w},
      {v : Hs d | (v : Word d → ℂ) w = 0} := by
    ext v; simp [mem_Kf]
  rw [this]
  refine isClosed_biInter fun w _ => ?_
  have hc : Continuous fun v : Hs d => (v : Word d → ℂ) w := by
    have : (fun v : Hs d => (v : Word d → ℂ) w) = fun v => ⟪ew w, v⟫_ℂ := by
      funext v; rw [inner_ew_left]
    rw [this]; exact continuous_const.inner continuous_id
  exact isClosed_eq hc continuous_const

instance : CompleteSpace (Kf d) := isClosed_Kf.completeSpace_coe

lemma Kf_le_H0 {v : Hs d} (hv : v ∈ Kf d) : v ∈ H0 :=
  hv 0 fun h => h.1 rfl

lemma Kf_le_Iic {v : Hs d} (hv : v ∈ Kf d) : v ∈ HL (Set.Iic 0) :=
  fun w hw => hv w fun h => hw h.2

lemma ew_mem_Kf {w : Word d} (hw : Anch w) : ew w ∈ Kf d := fun w' hw' => by
  rw [ew_apply, if_neg]; rintro rfl; exact hw' hw

/-- Every word of a vector of `𝒦_f` contains the site `0`. -/
lemma zero_mem_support_of_Kf {v : Hs d} (hv : v ∈ Kf d) {w : Word d}
    (hw : (v : Word d → ℂ) w ≠ 0) : (0 : ℤ) ∈ w.support := by
  by_contra h
  exact hw (hv w fun ha => h (Finsupp.mem_support_iff.2 ha.1))

/-- A vector of `ℋ_{(-∞,0]}` all of whose words contain the site `0` is in `𝒦_f`. -/
lemma mem_Kf_of {v : Hs d} (h1 : v ∈ HL (Set.Iic 0))
    (h2 : ∀ w, (v : Word d → ℂ) w ≠ 0 → w 0 ≠ 0) : v ∈ Kf d := by
  intro w hw
  by_contra hv
  exact hw ⟨h2 w hv, by by_contra hs; exact hv (h1 w hs)⟩

/-! ### Translations -/

/-- `M` commutes with the translations. -/
def ShComm (M : Hs d →L[ℂ] Hs d) : Prop := ∀ (n : ℤ) (v : Hs d), M (Sh n v) = Sh n (M v)

/-- `𝖲^n` as a continuous linear map. -/
def ShL (n : ℤ) : Hs d →L[ℂ] Hs d := (Sh n).toLinearIsometry.toContinuousLinearMap

@[simp] lemma ShL_apply (n : ℤ) (v : Hs d) : ShL n v = Sh n v := rfl

lemma norm_ShL_le (n : ℤ) : ‖ShL (d := d) n‖ ≤ 1 :=
  (Sh n).toLinearIsometry.norm_toContinuousLinearMap_le

lemma Sh_comm (m n : ℤ) (v : Hs d) : Sh m (Sh n v) = Sh n (Sh m v) := by
  rw [Sh_add, Sh_add, add_comm]

lemma Sh_neg_Sh (n : ℤ) (v : Hs d) : Sh (-n) (Sh n v) = v := by
  rw [Sh_add, neg_add_cancel, Sh_zero]

lemma Sh_Sh_neg (n : ℤ) (v : Hs d) : Sh n (Sh (-n) v) = v := by
  rw [Sh_add, add_neg_cancel, Sh_zero]

lemma shComm_ShL (m : ℤ) : ShComm (ShL (d := d) m) := fun n v => Sh_comm m n v

lemma shComm_one : ShComm (1 : Hs d →L[ℂ] Hs d) := fun _ _ => rfl

lemma ShComm.mul {M N : Hs d →L[ℂ] Hs d} (hM : ShComm M) (hN : ShComm N) : ShComm (M * N) :=
  fun n v => by
    rw [ContinuousLinearMap.mul_apply, hN, hM]; rfl

lemma ShComm.add {M N : Hs d →L[ℂ] Hs d} (hM : ShComm M) (hN : ShComm N) : ShComm (M + N) :=
  fun n v => by
    rw [ContinuousLinearMap.add_apply, hM, hN, ContinuousLinearMap.add_apply, map_add]

lemma ShComm.smul {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (c : ℂ) : ShComm (c • M) :=
  fun n v => by
    rw [ContinuousLinearMap.smul_apply, hM, ContinuousLinearMap.smul_apply, map_smul]

lemma ShComm.sum {ι : Type*} (t : Finset ι) {M : ι → Hs d →L[ℂ] Hs d}
    (hM : ∀ i ∈ t, ShComm (M i)) : ShComm (∑ i ∈ t, M i) := fun n v => by
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => hM i hi n v

lemma ShComm.pow {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) : ∀ n : ℕ, ShComm (M ^ n)
  | 0 => by rw [pow_zero]; exact shComm_one
  | n + 1 => by rw [pow_succ]; exact (ShComm.pow hM n).mul hM

lemma ShComm.adjoint {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) :
    ShComm (ContinuousLinearMap.adjoint M) := fun n v => by
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_Sh]
  conv_rhs => rw [inner_Sh, ContinuousLinearMap.adjoint_inner_right, hM]

/-- Translates of vectors of `𝒦_f` by different amounts are orthogonal. -/
lemma inner_Kf_Sh {a b : Hs d} (ha : a ∈ Kf d) (hb : b ∈ Kf d) {n : ℤ} (hn : n ≠ 0) :
    ⟪a, Sh n b⟫_ℂ = 0 := by
  refine inner_eq_zero_of _ _ fun w => ?_
  by_cases hw : Anch w
  · right
    rw [Sh_apply]
    refine hb _ fun h => ?_
    rw [anch_shW] at h
    exact hn (h.unique hw)
  · left; exact ha w hw

lemma inner_Sh_Kf {a b : Hs d} (ha : a ∈ Kf d) (hb : b ∈ Kf d) {m n : ℤ} (hmn : m ≠ n) :
    ⟪Sh m a, Sh n b⟫_ℂ = 0 := by
  rw [← (Sh (-m)).inner_map_map, Sh_neg_Sh, Sh_add]
  exact inner_Kf_Sh ha hb (by omega)

/-! ### Components -/

/-- The component `B^{(j)} = P_𝒦 𝖲^{-j} B ∈ 𝒦_f` (sec:fibers). -/
def comp (j : ℤ) (B : Hs d) : Hs d := PK (Sh (-j) B)

lemma comp_mem (j : ℤ) (B : Hs d) : comp j B ∈ Kf d := PK_mem _

lemma comp_apply_pos (j : ℤ) (B : Hs d) {w : Word d} (hw : Anch w) :
    (comp j B : Word d → ℂ) w = B (shW j w) := by
  rw [comp, PK, cproj_apply_pos _ hw, Sh_apply, neg_neg]

lemma comp_add (j : ℤ) (B B' : Hs d) : comp j (B + B') = comp j B + comp j B' := by
  unfold comp; rw [map_add, map_add]

lemma comp_smul (j : ℤ) (c : ℂ) (B : Hs d) : comp j (c • B) = c • comp j B := by
  unfold comp; rw [map_smul, map_smul]

lemma comp_sub (j : ℤ) (B B' : Hs d) : comp j (B - B') = comp j B - comp j B' := by
  unfold comp; rw [map_sub, map_sub]

lemma comp_zero_right (j : ℤ) : comp j (0 : Hs d) = 0 := by
  unfold comp; rw [map_zero, map_zero]

lemma norm_comp_le (j : ℤ) (B : Hs d) : ‖comp j B‖ ≤ ‖B‖ := by
  unfold comp
  have h1 : ‖PK (Sh (-j) B)‖ ≤ ‖Sh (-j) B‖ := by
    have h := (PK (d := d)).le_opNorm (Sh (-j) B)
    have h2 : ‖PK (d := d)‖ ≤ 1 := by
      unfold PK cproj; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact h.trans (by nlinarith [norm_nonneg (Sh (-j) B)])
  rwa [LinearIsometryEquiv.norm_map] at h1

lemma comp_of_Kf {b : Hs d} (hb : b ∈ Kf d) (j : ℤ) : comp j b = if j = 0 then b else 0 := by
  split_ifs with h
  · subst h; unfold comp; rw [neg_zero, Sh_zero, PK_of_mem hb]
  · refine ext_coef fun w => ?_
    by_cases hw : Anch w
    · rw [comp_apply_pos _ _ hw]
      refine hb _ fun h' => ?_
      have := anch_shW (j := -j) (w := w)
      rw [neg_neg] at this
      exact h (by have := (this.1 h').unique hw; omega)
    · rw [comp_mem j b w hw]; rfl

lemma comp_Sh (j n : ℤ) (B : Hs d) : comp j (Sh n B) = comp (j - n) B := by
  unfold comp; rw [Sh_add, show -j + n = -(j - n) by ring]

/-- The component `B^{(j)}` of a vector supported in `Λ` vanishes unless `j ∈ Λ`. -/
lemma comp_eq_zero {Λ : Set ℤ} {B : Hs d} (hB : B ∈ HL Λ) {j : ℤ} (hj : j ∉ Λ) :
    comp j B = 0 := by
  refine ext_coef fun w => ?_
  by_cases hw : Anch w
  · rw [comp_apply_pos _ _ hw]
    refine hB _ fun hs => hj ?_
    have h1 : Rm j (shW j w) := by rw [rm_shW, sub_self]; exact hw
    exact h1.mem_of_suppIn hs
  · rw [comp_mem j B w hw]; rfl

/-- The words of `B^{(j)}` are the translates by `-j` of words of `B`. -/
lemma comp_mem_HL {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (j : ℤ) :
    comp j B ∈ HL (Iv (a - j) n) := by
  intro w hw
  by_cases ha : Anch w
  · rw [comp_apply_pos _ _ ha]
    refine hB _ fun hs => hw fun x hx => ?_
    have hx' : x + j ∈ ((shW j w).support : Set ℤ) := by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, shW_apply, add_sub_cancel_right]
      exact Finsupp.mem_support_iff.1 hx
    have := hs hx'
    simp only [Iv, Set.mem_setOf_eq] at this ⊢; omega
  · exact comp_mem j B w ha

/-- **Decomposition of a local vector** (sec:fibers): `B = Σ_j 𝖲^j B^{(j)}` for `B ∈ ℋ₀` supported
in `[a, a+n-1]`; only `j ∈ [a, a+n-1]` contribute. -/
theorem local_decomp {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    B = ∑ j ∈ Finset.Ico a (a + n), Sh j (comp j B) := by
  classical
  refine ext_coef fun w => ?_
  rw [lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ j : ℤ, (Sh j (comp j B) : Word d → ℂ) w = if Rm j w then B w else 0 := by
    intro j
    rw [Sh_apply]
    split_ifs with h
    · rw [comp_apply_pos _ _ (anch_shW.2 h), shW_add, add_neg_cancel, shW_zero]
    · exact comp_mem j B _ fun h' => h (anch_shW.1 h')
  simp_rw [hterm]
  by_cases hw0 : w = 0
  · subst hw0
    rw [show (B : Word d → ℂ) 0 = 0 from h0]
    simp
  · obtain ⟨j0, hj0⟩ := exists_rm hw0
    by_cases hs : SuppIn (Iv a n) w
    · have hmem : j0 ∈ Finset.Ico a (a + n) := by
        have := hj0.mem_of_suppIn hs
        simp only [Iv, Set.mem_setOf_eq] at this
        exact Finset.mem_Ico.2 this
      rw [Finset.sum_eq_single j0, if_pos hj0]
      · intro j _ hj; rw [if_neg fun h => hj (h.unique hj0)]
      · intro h; exact absurd hmem h
    · rw [hB w hs]; simp

/-! ### The resolvent of the shift and the wave packets -/

/-- `R(ζ) = Σ_{n ≥ 0} ζ^n 𝖲^n` (`= (1 - ζ𝖲)^{-1}` for `|ζ| < 1`). -/
def Rz (ζ : ℂ) : Hs d →L[ℂ] Hs d := ∑' n : ℕ, ζ ^ n • ShL (n : ℤ)

lemma summable_Rz {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    Summable fun n : ℕ => ζ ^ n • ShL (d := d) (n : ℤ) := by
  refine Summable.of_norm_bounded (g := fun n => ‖ζ‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) hζ) fun n => ?_
  rw [norm_smul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_ShL_le _)

lemma hasSum_Rz {ζ : ℂ} (hζ : ‖ζ‖ < 1) (v : Hs d) :
    HasSum (fun n : ℕ => ζ ^ n • Sh (n : ℤ) v) (Rz ζ v) := by
  have h := (summable_Rz (d := d) hζ).hasSum
  have h2 := h.mapL (ContinuousLinearMap.apply ℂ (Hs d) v)
  simpa [Rz] using h2

/-- `R(ζ) = 1 + ζ 𝖲 R(ζ)`. -/
lemma Rz_eq {ζ : ℂ} (hζ : ‖ζ‖ < 1) (v : Hs d) : Rz ζ v = v + ζ • Sh 1 (Rz ζ v) := by
  have h := hasSum_Rz hζ v
  have h1 : HasSum (fun n : ℕ => ζ ^ (n + 1) • Sh ((n + 1 : ℕ) : ℤ) v) (ζ • Sh 1 (Rz ζ v)) := by
    have h2 := (h.mapL (ShL 1)).const_smul ζ
    refine h2.congr_fun fun n => ?_
    show _ = ζ • Sh 1 (ζ ^ n • Sh (n : ℤ) v)
    rw [map_smul, Sh_add, smul_smul, ← pow_succ',
      show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by push_cast; ring]
  have h3 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, Sh_zero,
    one_smul] at h3
  have := h3.unique h1
  rw [← this]; abel

lemma Rz_comm {ζ : ℂ} (hζ : ‖ζ‖ < 1) {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (v : Hs d) :
    M (Rz ζ v) = Rz ζ (M v) := by
  have h1 := (hasSum_Rz hζ v).mapL M
  have h2 := hasSum_Rz hζ (M v)
  refine h1.unique (h2.congr_fun fun n => ?_)
  show M (ζ ^ n • Sh (n : ℤ) v) = _
  rw [map_smul, hM]

lemma Rz_Sh {ζ : ℂ} (hζ : ‖ζ‖ < 1) (n : ℤ) (v : Hs d) : Sh n (Rz ζ v) = Rz ζ (Sh n v) :=
  Rz_comm hζ (shComm_ShL n) v

/-- **The resolvent identity**: for `M` commuting with `𝖲`,
`(1 - |ζ|²) ⟨R a, M R b⟩ = ⟨R a, M b⟩ + ⟨a, M R b⟩ - ⟨a, M b⟩`. -/
theorem resolvent_identity {ζ : ℂ} (hζ : ‖ζ‖ < 1) {M : Hs d →L[ℂ] Hs d} (hM : ShComm M)
    (a b : Hs d) :
    ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) * ⟪Rz ζ a, M (Rz ζ b)⟫_ℂ
      = ⟪Rz ζ a, M b⟫_ℂ + ⟪a, M (Rz ζ b)⟫_ℂ - ⟪a, M b⟫_ℂ := by
  obtain ⟨A, hA⟩ : ∃ A, A = Rz ζ a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Rz ζ b := ⟨_, rfl⟩
  have ea : a = A - ζ • Sh 1 A := by rw [hA, eq_sub_iff_add_eq]; exact (Rz_eq hζ a).symm
  have eb : b = B - ζ • Sh 1 B := by rw [hB, eq_sub_iff_add_eq]; exact (Rz_eq hζ b).symm
  rw [← hA, ← hB]
  have e1 : ⟪A, M b⟫_ℂ = ⟪A, M B⟫_ℂ - ζ * ⟪A, Sh 1 (M B)⟫_ℂ := by
    rw [eb, map_sub, map_smul, hM, inner_sub_right, inner_smul_right]
  have e2 : ⟪a, M B⟫_ℂ = ⟪A, M B⟫_ℂ - conj ζ * ⟪Sh 1 A, M B⟫_ℂ := by
    rw [ea, inner_sub_left, inner_smul_left]
  have e3 : ⟪a, M b⟫_ℂ = ⟪A, M B⟫_ℂ - ζ * ⟪A, Sh 1 (M B)⟫_ℂ - conj ζ * ⟪Sh 1 A, M B⟫_ℂ
      + conj ζ * ζ * ⟪A, M B⟫_ℂ := by
    rw [ea, eb, map_sub, map_smul, hM, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      (Sh 1).inner_map_map]
    ring
  rw [e1, e2, e3, Complex.conj_mul']
  push_cast; ring

/-- `P_𝒦 R(ζ) b = b` for `b ∈ 𝒦_f`, in weak form. -/
lemma inner_Kf_Rz {ζ : ℂ} (hζ : ‖ζ‖ < 1) {a b : Hs d} (ha : a ∈ Kf d) (hb : b ∈ Kf d) :
    ⟪a, Rz ζ b⟫_ℂ = ⟪a, b⟫_ℂ := by
  have h1 := (hasSum_Rz hζ b).mapL (innerSL ℂ a)
  have h2 : HasSum (fun n : ℕ => (innerSL ℂ a) (ζ ^ n • Sh (n : ℤ) b)) ⟪a, b⟫_ℂ := by
    have := hasSum_single (f := fun n : ℕ => (innerSL ℂ a) (ζ ^ n • Sh (n : ℤ) b)) 0
      (fun n hn => by
        simp only [innerSL_apply_apply, inner_smul_right]
        rw [inner_Kf_Sh ha hb (by exact_mod_cast hn), mul_zero])
    simpa [Sh_zero] using this
  exact h1.unique h2

lemma inner_Rz_Kf {ζ : ℂ} (hζ : ‖ζ‖ < 1) {a b : Hs d} (ha : a ∈ Kf d) (hb : b ∈ Kf d) :
    ⟪Rz ζ a, b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [← inner_conj_symm, inner_Kf_Rz hζ hb ha, inner_conj_symm]

lemma inner_Rz_Rz {ζ : ℂ} (hζ : ‖ζ‖ < 1) {a b : Hs d} (ha : a ∈ Kf d) (hb : b ∈ Kf d) :
    ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) * ⟪Rz ζ a, Rz ζ b⟫_ℂ = ⟪a, b⟫_ℂ := by
  have h := resolvent_identity hζ shComm_one a b
  simp only [ContinuousLinearMap.one_apply] at h
  rw [h, inner_Rz_Kf hζ ha hb, inner_Kf_Rz hζ ha hb]; ring

/-- `ζ = r e^{-ik}`. -/
def zk (k r : ℝ) : ℂ := (r : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)

lemma norm_zk (k : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖zk k r‖ = r := by
  unfold zk
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp]
  simp

/-- The phase `e^{ikn}`. -/
def ph (k : ℝ) (n : ℤ) : ℂ := Complex.exp ((k : ℂ) * (n : ℂ) * Complex.I)

lemma norm_ph (k : ℝ) (n : ℤ) : ‖ph k n‖ = 1 := by
  unfold ph; rw [Complex.norm_exp]; simp

lemma ph_zero (k : ℝ) : ph k 0 = 1 := by unfold ph; simp

lemma ph_add (k : ℝ) (m n : ℤ) : ph k (m + n) = ph k m * ph k n := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ph_neg (k : ℝ) (n : ℤ) : ph k (-n) = (ph k n)⁻¹ := by
  unfold ph; rw [← Complex.exp_neg]; congr 1; push_cast; ring

lemma ph_ne_zero (k : ℝ) (n : ℤ) : ph k n ≠ 0 := Complex.exp_ne_zero _

lemma conj_ph (k : ℝ) (n : ℤ) : conj (ph k n) = ph k (-n) := by
  unfold ph; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast; ring

lemma zk_mul_ph (k r : ℝ) : zk k r * ph k 1 = r := by
  unfold zk ph; rw [mul_assoc, ← Complex.exp_add]; simp

/-- The wave packet map `J_{r,k} = √(1-r²) R(r e^{-ik})`. -/
def Jz (k r : ℝ) : Hs d →L[ℂ] Hs d := ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • Rz (zk k r)

lemma Jz_apply (k r : ℝ) (v : Hs d) :
    Jz k r v = ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • Rz (zk k r) v := rfl

lemma ShComm.Jz {M : Hs d →L[ℂ] Hs d} (hM : ShComm M) (k : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (v : Hs d) : M (Jz k r v) = Jz k r (M v) := by
  rw [Jz_apply, Jz_apply, map_smul, Rz_comm (by rw [norm_zk k h0]; exact h1) hM]

lemma Sh_Jz (k : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℤ) (v : Hs d) :
    Sh n (Jz k r v) = Jz k r (Sh n v) := (shComm_ShL n).Jz k h0 h1 v

/-- `J_{r,k}` is isometric on `𝒦_f`. -/
theorem inner_Jz (k : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {a b : Hs d} (ha : a ∈ Kf d)
    (hb : b ∈ Kf d) : ⟪Jz k r a, Jz k r b⟫_ℂ = ⟪a, b⟫_ℂ := by
  have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0]; exact h1
  have h := inner_Rz_Rz hζ ha hb
  rw [norm_zk k h0] at h
  have hpos : (0 : ℝ) ≤ 1 - r ^ 2 := by nlinarith
  rw [Jz_apply, Jz_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
  exact h

theorem norm_Jz (k : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {b : Hs d} (hb : b ∈ Kf d) :
    ‖Jz k r b‖ = ‖b‖ := by
  have h := inner_Jz k h0 h1 hb hb
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖Jz k r b‖ ^ 2 = ‖b‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- The defect of the approximate eigenvector: `ε(r) = (1/r - 1) + √(1-r²)/r`. -/
def epsR (r : ℝ) : ℝ := (r⁻¹ - 1) + Real.sqrt (1 - r ^ 2) * r⁻¹

lemma tendsto_epsR : Tendsto epsR (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt epsR 1 := by
    unfold epsR
    refine ContinuousAt.add (ContinuousAt.sub (continuousAt_inv₀ one_ne_zero) continuousAt_const)
      (ContinuousAt.mul ?_ (continuousAt_inv₀ one_ne_zero))
    exact (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simpa [epsR] using h

/-- `J_{r,k} b` is an approximate eigenvector of `𝖲` with eigenvalue `e^{ik}`. -/
theorem norm_Sh_Jz_sub_le (k : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {b : Hs d} (hb : b ∈ Kf d) :
    ‖Sh 1 (Jz k r b) - ph k 1 • Jz k r b‖ ≤ epsR r * ‖b‖ := by
  have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0.le]; exact h1
  have hz0 : zk k r ≠ 0 := by
    intro e; have := norm_zk k h0.le; rw [e, norm_zero] at this; linarith
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have hzinv : (zk k r)⁻¹ = (r : ℂ)⁻¹ * ph k 1 := by
    have h := zk_mul_ph k r
    have h' : zk k r = (r : ℂ) * (ph k 1)⁻¹ := by
      rw [← h, mul_assoc, mul_inv_cancel₀ (ph_ne_zero k 1), mul_one]
    rw [h', mul_inv, inv_inv]
  have hS : Sh 1 (Rz (zk k r) b) = (zk k r)⁻¹ • (Rz (zk k r) b - b) := by
    have h := Rz_eq hζ b
    rw [eq_inv_smul_iff₀ hz0, eq_sub_iff_add_eq, add_comm]; exact h.symm
  have e : Sh 1 (Jz k r b) - ph k 1 • Jz k r b
      = (((r⁻¹ - 1 : ℝ) : ℂ) * ph k 1) • Jz k r b
        - (((Real.sqrt (1 - r ^ 2) * r⁻¹ : ℝ) : ℂ) * ph k 1) • b := by
    rw [Jz_apply, map_smul, hS, hzinv]
    simp only [smul_sub, smul_smul]
    push_cast
    module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_ph, mul_one, mul_one, norm_Jz k h0.le h1 hb,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg, Real.norm_of_nonneg, epsR]
  · ring_nf; rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 h0.le)
  · rw [sub_nonneg]; exact (one_le_inv₀ h0).2 h1.le

/-! ### The fibre of a vector at `k` -/

/-- `b ∈ 𝒦_f` is the fibre of `B` at the wavevector `k`: `‖J_{r,k}(B - b)‖ → 0` as `r ↑ 1`. -/
def HasFib (k : ℝ) (B b : Hs d) : Prop :=
  b ∈ Kf d ∧ Tendsto (fun r => ‖Jz k r (B - b)‖) (𝓝[<] 1) (𝓝 0)

lemma ev_unit : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
  Ioo_mem_nhdsLT (zero_lt_one' ℝ)

lemma hasFib_self (k : ℝ) {b : Hs d} (hb : b ∈ Kf d) : HasFib k b b :=
  ⟨hb, by simp only [sub_self, map_zero, norm_zero]; exact tendsto_const_nhds⟩

lemma hasFib_zero (k : ℝ) : HasFib k (0 : Hs d) 0 := hasFib_self k (Submodule.zero_mem _)

lemma HasFib.add {k : ℝ} {B B' b b' : Hs d} (h : HasFib k B b) (h' : HasFib k B' b') :
    HasFib k (B + B') (b + b') := by
  have h3 := h.2.add h'.2
  rw [add_zero] at h3
  refine ⟨Submodule.add_mem _ h.1 h'.1, squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) h3⟩
  rw [add_sub_add_comm, map_add]; exact norm_add_le _ _

lemma HasFib.smul {k : ℝ} {B b : Hs d} (h : HasFib k B b) (c : ℂ) : HasFib k (c • B) (c • b) := by
  refine ⟨Submodule.smul_mem _ _ h.1, ?_⟩
  have := h.2.const_mul ‖c‖
  rw [mul_zero] at this
  refine this.congr fun r => ?_
  rw [← smul_sub, map_smul, norm_smul]

lemma HasFib.neg {k : ℝ} {B b : Hs d} (h : HasFib k B b) : HasFib k (-B) (-b) := by
  simpa using h.smul (-1)

lemma HasFib.sub {k : ℝ} {B B' b b' : Hs d} (h : HasFib k B b) (h' : HasFib k B' b') :
    HasFib k (B - B') (b - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma HasFib.sum {k : ℝ} {ι : Type*} (t : Finset ι) {B b : ι → Hs d}
    (h : ∀ i ∈ t, HasFib k (B i) (b i)) : HasFib k (∑ i ∈ t, B i) (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasFib_zero k
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The fibre is unique. -/
theorem HasFib.unique {k : ℝ} {B b b' : Hs d} (h : HasFib k B b) (h' : HasFib k B b') :
    b = b' := by
  have h1 := h'.sub h
  rw [sub_self] at h1
  have h2 : Tendsto (fun _ : ℝ => ‖b' - b‖) (𝓝[<] 1) (𝓝 0) := by
    refine h1.2.congr' ?_
    filter_upwards [ev_unit] with r hr
    rw [zero_sub, map_neg, norm_neg, norm_Jz k hr.1.le hr.2 h1.1]
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  exact (sub_eq_zero.1 (norm_eq_zero.1 h3.symm)).symm

/-- Bounded operators commuting with `𝖲` do not see the difference between `B` and its fibre. -/
theorem HasFib.apply_iff {k : ℝ} {B b : Hs d} (h : HasFib k B b) {M : Hs d →L[ℂ] Hs d}
    (hM : ShComm M) (c : Hs d) : HasFib k (M B) c ↔ HasFib k (M b) c := by
  have key : Tendsto (fun r => ‖Jz k r (M B - M b)‖) (𝓝[<] 1) (𝓝 0) := by
    have h1 := h.2.const_mul ‖M‖
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [ev_unit] with r hr
    rw [← map_sub, ← hM.Jz k hr.1.le hr.2]
    exact M.le_opNorm _
  constructor
  · rintro ⟨hc, h2⟩
    have h3 := h2.add key
    rw [add_zero] at h3
    refine ⟨hc, squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) h3⟩
    rw [show M b - c = (M B - c) - (M B - M b) by abel, map_sub]
    exact norm_sub_le _ _
  · rintro ⟨hc, h2⟩
    have h3 := h2.add key
    rw [add_zero] at h3
    refine ⟨hc, squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) h3⟩
    rw [show M B - c = (M b - c) + (M B - M b) by abel, map_add]
    exact norm_add_le _ _

/-- `𝖲 B` has fibre `e^{ik} b`. -/
lemma HasFib.shift_one {k : ℝ} {B b : Hs d} (h : HasFib k B b) :
    HasFib k (Sh 1 B) (ph k 1 • b) := by
  refine ⟨Submodule.smul_mem _ _ h.1, ?_⟩
  have h1 := h.2.add ((tendsto_epsR).mul_const ‖b‖)
  rw [zero_mul, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [ev_unit] with r hr
  have e : Jz k r (Sh 1 B - ph k 1 • b)
      = Sh 1 (Jz k r (B - b)) + (Sh 1 (Jz k r b) - ph k 1 • Jz k r b) := by
    rw [Sh_Jz k hr.1.le hr.2, Sh_Jz k hr.1.le hr.2, map_sub, map_sub, map_sub, map_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_Sh_Jz_sub_le k hr.1 hr.2 h.1))
  rw [LinearIsometryEquiv.norm_map]

/-- `𝖲^{-1} B` has fibre `e^{-ik} b`. -/
lemma HasFib.shift_neg_one {k : ℝ} {B b : Hs d} (h : HasFib k B b) :
    HasFib k (Sh (-1) B) (ph k (-1) • b) := by
  refine ⟨Submodule.smul_mem _ _ h.1, ?_⟩
  have h1 := h.2.add ((tendsto_epsR).mul_const ‖b‖)
  rw [zero_mul, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [ev_unit] with r hr
  have e1 : Sh (-1) (Jz k r (B - b)) = Jz k r (Sh (-1) B) - Sh (-1) (Jz k r b) := by
    rw [map_sub, map_sub, Sh_Jz k hr.1.le hr.2]
  have e2 : ph k (-1) • Sh (-1) (Sh 1 (Jz k r b) - ph k 1 • Jz k r b)
      = ph k (-1) • Jz k r b - Sh (-1) (Jz k r b) := by
    rw [map_sub, Sh_neg_Sh, map_smul, smul_sub, smul_smul, ← ph_add, neg_add_cancel, ph_zero,
      one_smul]
  have e : Jz k r (Sh (-1) B - ph k (-1) • b)
      = Sh (-1) (Jz k r (B - b))
        - ph k (-1) • Sh (-1) (Sh 1 (Jz k r b) - ph k 1 • Jz k r b) := by
    rw [map_sub, map_smul, e1, e2]; abel
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [LinearIsometryEquiv.norm_map]
  · rw [norm_smul, norm_ph, one_mul, LinearIsometryEquiv.norm_map]
    exact norm_Sh_Jz_sub_le k hr.1 hr.2 h.1

/-- **`𝖲` becomes multiplication by `e^{ik}`** (sec:fibers): `𝖲^n B` has fibre `e^{ikn} b`. -/
theorem HasFib.shift {k : ℝ} {B b : Hs d} (h : HasFib k B b) (n : ℤ) :
    HasFib k (Sh n B) (ph k n • b) := by
  induction n using Int.induction_on with
  | zero => simpa [ph_zero, Sh_zero] using h
  | succ i ih =>
    have := ih.shift_one
    rwa [Sh_add, smul_smul, ← ph_add, add_comm 1 (i : ℤ)] at this
  | pred i ih =>
    have := ih.shift_neg_one
    rwa [Sh_add, smul_smul, ← ph_add, show (-1 : ℤ) + (-(i : ℤ)) = -(i : ℤ) - 1 by ring] at this

/-- A bound on `‖J_{r,k} B‖` near `r = 1` bounds the fibre. -/
lemma HasFib.norm_le {k : ℝ} {B b : Hs d} (h : HasFib k B b) {m : ℝ}
    (hm : ∀ᶠ r in 𝓝[<] 1, ‖Jz k r B‖ ≤ m) : ‖b‖ ≤ m := by
  have h1 : Tendsto (fun r => m + ‖Jz k r (B - b)‖) (𝓝[<] 1) (𝓝 (m + 0)) :=
    tendsto_const_nhds.add h.2
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [ev_unit, hm] with r hr hmr
  rw [← norm_Jz k hr.1.le hr.2 h.1]
  have : Jz k r b = Jz k r B - Jz k r (B - b) := by rw [map_sub]; abel
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add hmr le_rfl)

/-- `‖J_{r,k} B‖ → ‖b‖`. -/
lemma HasFib.tendsto_norm {k : ℝ} {B b : Hs d} (h : HasFib k B b) :
    Tendsto (fun r => ‖Jz k r B‖) (𝓝[<] 1) (𝓝 ‖b‖) := by
  have h1 : Tendsto (fun r => ‖Jz k r B‖ - ‖b‖) (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h.2
    filter_upwards [ev_unit] with r hr
    rw [← norm_Jz k hr.1.le hr.2 h.1, Real.norm_eq_abs, map_sub]
    exact abs_norm_sub_norm_le _ _
  simpa using h1.add_const ‖b‖

/-- Inner products of wave packets converge to the inner product of the fibres. -/
theorem HasFib.tendsto_inner {k : ℝ} {A a B b : Hs d} (hA : HasFib k A a) (hB : HasFib k B b) :
    Tendsto (fun r => ⟪Jz k r A, Jz k r B⟫_ℂ) (𝓝[<] 1) (𝓝 ⟪a, b⟫_ℂ) := by
  have hbd := hB.tendsto_norm
  have h1 : Tendsto (fun r => ‖Jz k r (A - a)‖ * ‖Jz k r B‖ + ‖a‖ * ‖Jz k r (B - b)‖)
      (𝓝[<] 1) (𝓝 (0 * ‖b‖ + ‖a‖ * 0)) :=
    (hA.2.mul hbd).add (hB.2.const_mul ‖a‖)
  rw [zero_mul, mul_zero, add_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [ev_unit] with r hr
  have e : ⟪Jz k r A, Jz k r B⟫_ℂ - ⟪a, b⟫_ℂ
      = ⟪Jz k r (A - a), Jz k r B⟫_ℂ + ⟪Jz k r a, Jz k r (B - b)⟫_ℂ := by
    rw [← inner_Jz k hr.1.le hr.2 hA.1 hB.1, map_sub, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_Jz k hr.1.le hr.2 hA.1]

/-- **Dominated series.** If `B = Σ_i D_i` in `ℋ`, each `D_i` has a fibre `c_i`, and
`‖J_{r,k} D_i‖ ≤ m_i` with `Σ m_i < ∞`, then `B` has the fibre `Σ_i c_i`, of norm `≤ Σ m_i`. -/
theorem HasFib.tsum {k : ℝ} {B : Hs d} {D c : ℕ → Hs d} {m : ℕ → ℝ}
    (hD : ∀ i, HasFib k (D i) (c i)) (hm : Summable m)
    (hb : ∀ i r, 0 < r → r < 1 → ‖Jz k r (D i)‖ ≤ m i) (hsum : HasSum D B) :
    HasFib k B (∑' i, c i) ∧ ‖∑' i, c i‖ ≤ ∑' i, m i := by
  have hc : ∀ i, ‖c i‖ ≤ m i := fun i => (hD i).norm_le (by
    filter_upwards [ev_unit] with r hr using hb i r hr.1 hr.2)
  have hcs : Summable c := Summable.of_norm_bounded hm hc
  have hmem : ∑' i, c i ∈ Kf d :=
    isClosed_Kf.mem_of_tendsto hcs.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n => Submodule.sum_mem _ fun i _ => (hD i).1)
  refine ⟨⟨hmem, ?_⟩, (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc hm)).trans
    ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc hm).tsum_le_tsum hc hm)⟩
  have hs2 : HasSum (fun i => D i - c i) (B - ∑' i, c i) := hsum.sub hcs.hasSum
  have h1 : Tendsto (fun r => ∑' i, Jz k r (D i - c i)) (𝓝[<] 1) (𝓝 (∑' _ : ℕ, (0 : Hs d))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => m i + m i) (hm.add hm)
      (fun i => tendsto_zero_iff_norm_tendsto_zero.2 (hD i).2) ?_
    filter_upwards [ev_unit] with r hr i
    rw [map_sub]
    refine (norm_sub_le _ _).trans (add_le_add (hb i r hr.1 hr.2) ?_)
    rw [norm_Jz k hr.1.le hr.2 (hD i).1]; exact hc i
  rw [tsum_zero] at h1
  refine (tendsto_zero_iff_norm_tendsto_zero.1 h1).congr fun r => ?_
  rw [(hs2.mapL (Jz k r)).tsum_eq]

end Kpz.Fibre
