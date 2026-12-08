import Kpz.LaxFamily.PermFresh
import Kpz.Rows.Finite.Absorb
import Kpz.Inputs.EndSym

/-!
# The permutation chain: (R5)

(R5) for the permutation chain (the permutation-chain example after def:lax-family: (R5) is ext:endsym, lem:sector-chain and
prop:absorption). On `End(Sym^s ℂ^d)`:

* the sectors are the eigenspaces `ℋ_j`, `0 ≤ j ≤ s`, of the Casimir (`Kpz.Rows.Finite.Pj`,
  ext:endsym = `Kpz.Inputs.endSym`); the conjugation action of `π_s(t^b)` and of the `gl(d)`
  generators `G_ab` have the same invariant subspaces and intertwiners (`adg_eq`), and the
  Casimir `Σ_b [T^b, [T^b, ·]]` of `Aux_s` is Part I's `𝒞` (`cas_symAux`);
* the degree filtration is `𝒟_m = ⊕_{j ≤ m} ℋ_j`, preserved by `ad G_ab` and raised by one
  under multiplication by `G_ab` (lem:sector-chain(i), `Kpz.Rows.Finite.Pj_acg_tri`), with
  `𝒞 ≤ m(m+d-1) ≤ d(m+1)²` on `𝒟_m`;
* the sector chain of eq:pjl for `R_s(0)` is Part I's `p_kl` (`pjl_eq`), so the expected
  hitting times `m_j` of Part I (`Kpz.Rows.Finite.Chain.hitm`, `Kpz.Rows.Finite.Chain.hit_sol`) are a supersolution,
  and `m_j ≤ 12 d²(d+1)(d-1)² (s+1)² log(2+s)` (`Kpz.Rows.Finite.hitm_le`).

* `perm_R5`: (R5) for the permutation chain.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Inputs Kpz.Rows.Finite

open QLin

variable {N d : ℕ} {S : Setting N d}

/-! ### Conjugation by `T^b` versus the `gl(d)` generators -/

section Ad

variable (s : ℕ)

lemma adM_apply' {ι : Type*} [Fintype ι] [DecidableEq ι] (T X : Matrix ι ι ℂ) :
    adM T X = T * X - X * T := rfl

/-- `π_s(Y) = Σ_b 2Tr(D^b Y_0) T^b + (Tr Y/d) s`, `Y_0 = Y - Tr Y/d`. -/
lemma Q_decomp (hS : IsDefiningSU S) (Y : Matrix (Fin d) (Fin d) ℂ) :
    (symRep d s).Q Y = ∑ b, (2 * trace (S.V.T b * (Y - (trace Y / d) • 1))) • (symAux S hS s).T b
      + (trace Y / d * s) • (1 : EA d s) := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  set Y0 := Y - (trace Y / d) • (1 : Matrix (Fin d) (Fin d) ℂ) with hY0
  have htr : trace Y0 = 0 := by
    rw [hY0, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp; ring
  have hY : Y = Y0 + (trace Y / d) • 1 := by rw [hY0]; abel
  have hQ0 : (symRep d s).Q Y0 = ∑ b, (2 * trace (S.V.T b * Y0)) • (symAux S hS s).T b := by
    conv_lhs => rw [hS.complete Y0 htr]
    rw [Q_sum]
    simp_rw [Q_smul]
    rfl
  rw [← hQ0]
  conv_lhs => rw [hY]
  rw [Q_add, Q_smul, Q_one, smul_smul]

lemma adM_Q (hS : IsDefiningSU S) (Y : Matrix (Fin d) (Fin d) ℂ) (X : EA d s) :
    adM ((symRep d s).Q Y) X
      = ∑ b, (2 * trace (S.V.T b * (Y - (trace Y / d) • 1))) • adM ((symAux S hS s).T b) X := by
  rw [Q_decomp s hS Y, adM_apply', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_sub_add_right_eq_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  rfl

/-- `[G_ab, ·]` is a combination of the `[T^b, ·]`. -/
lemma adg_eq (hS : IsDefiningSU S) (a b : Fin d) (X : EA d s) :
    adg (symRep d s) a b X
      = ∑ b', (2 * trace (S.V.T b' * (Matrix.single a b 1
          - (trace (Matrix.single a b (1 : ℂ)) / d) • 1))) • adM ((symAux S hS s).T b') X := by
  rw [← adM_Q s hS, Q_single]
  rfl

lemma adg_mem (hS : IsDefiningSU S) (M : Submodule ℂ (EA d s))
    (hM : ∀ b, ∀ Y ∈ M, adM ((symAux S hS s).T b) Y ∈ M) (a b : Fin d) {Y : EA d s}
    (hY : Y ∈ M) : adg (symRep d s) a b Y ∈ M := by
  rw [adg_eq s hS]
  exact M.sum_mem fun b' _ => M.smul_mem _ (hM b' Y hY)

lemma adg_comm (hS : IsDefiningSU S) (φ : Module.End ℂ (EA d s))
    (hφ : ∀ b, φ ∘ₗ adM ((symAux S hS s).T b) = adM ((symAux S hS s).T b) ∘ₗ φ)
    (a b : Fin d) (Y : EA d s) : φ (adg (symRep d s) a b Y) = adg (symRep d s) a b (φ Y) := by
  rw [adg_eq s hS, adg_eq s hS, map_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [map_smul]
  congr 1
  exact LinearMap.congr_fun (hφ b') Y

/-- `[T^b, ·] = Σ_{aa'} D^b_{aa'} [G_aa', ·]`. -/
lemma adM_T_eq (hS : IsDefiningSU S) (b : Fin N) (X : EA d s) :
    adM ((symAux S hS s).T b) X = ∑ a, ∑ a', S.V.T b a a' • adg (symRep d s) a a' X := by
  rw [symAux_T, adM_apply']
  unfold GlRel.Q
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub]
  rfl

lemma adg_sum'' (a b : Fin d) {ι : Type*} (t : Finset ι) (Y : ι → EA d s) :
    adg (symRep d s) a b (∑ i ∈ t, Y i) = ∑ i ∈ t, adg (symRep d s) a b (Y i) :=
  map_sum (adgL (symRep d s) a b) Y t

lemma sum_adg_diag (Y : EA d s) : ∑ c, adg (symRep d s) c c Y = 0 := by
  have h : ∑ c, (symRep d s).g c c = (s : ℂ) • (1 : EA d s) := by
    rw [← Q_one (symRep d s)]; unfold GlRel.Q
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · simp
  unfold adg
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]

/-- The Casimir `Σ_b [T^b, [T^b, ·]]` of `Aux_s` is Part I's `𝒞` on `End(Sym^s)`. -/
lemma cas_symAux (hS : IsDefiningSU S) (M : EA d s) :
    (symAux S hS s).cas M = (symRep d s).cas M := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  have h1 : (symAux S hS s).cas M = ∑ a, ∑ a', ∑ c, ∑ c',
      (∑ b, S.V.T b a a' * S.V.T b c c') • adg (symRep d s) a a' (adg (symRep d s) c c' M) := by
    have e : (symAux S hS s).cas M = ∑ b, ∑ a, ∑ a', ∑ c, ∑ c',
        (S.V.T b a a' * S.V.T b c c') • adg (symRep d s) a a' (adg (symRep d s) c c' M) := by
      unfold Rep.cas
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← adM_apply', ← adM_apply', adM_T_eq s hS b M, adM_T_eq s hS b]
      simp only [adg_sum'', adg_smul', Finset.smul_sum, smul_smul]
    rw [e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_smul]
  have hA : ∀ a a' : Fin d, ∑ c, ∑ c', ((1 / 2 : ℂ) * (if a = c' ∧ a' = c then 1 else 0)) •
      adg (symRep d s) a a' (adg (symRep d s) c c' M)
      = (1 / 2 : ℂ) • adg (symRep d s) a a' (adg (symRep d s) a' a M) := by
    intro a a'
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun c' _ => ?_
      simp [Ne.symm hc]
    · simp
  have hB : ∀ a a' : Fin d, ∑ c, ∑ c', ((1 / 2 : ℂ) * ((if a = a' ∧ c = c' then 1 else 0) / d))
      • adg (symRep d s) a a' (adg (symRep d s) c c' M)
      = if a = a' then ((1 / 2 : ℂ) / d) • adg (symRep d s) a a (∑ c, adg (symRep d s) c c M)
        else 0 := by
    intro a a'
    by_cases h : a = a'
    · subst h
      rw [if_pos rfl, adg_sum'', Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · rw [if_pos ⟨rfl, rfl⟩]; congr 1; ring
      · intro c' _ hc'; simp [Ne.symm hc']
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
      simp [h]
  have e1 : ∀ a a' : Fin d, ∑ c, ∑ c', ((1 / 2 : ℂ) * ((if a = c' ∧ a' = c then 1 else 0)
      - (if a = a' ∧ c = c' then 1 else 0) / d)) • adg (symRep d s) a a' (adg (symRep d s) c c' M)
      = (2 : ℂ)⁻¹ • adg (symRep d s) a a' (adg (symRep d s) a' a M) := by
    intro a a'
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [hA, hB, sum_adg_diag]
    simp [adg]
  rw [h1, cas_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [hS.completeness]
  exact e1 a a'

end Ad

/-! ### The sectors -/

section Sec

variable (s : ℕ)

lemma range_Pj (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ s) :
    LinearMap.range (Pj d s j) = Hs d s j :=
  le_antisymm (by rintro _ ⟨X, rfl⟩; exact Pj_mem (by omega) j X)
    (fun Y hY => ⟨Y, by rw [Pj_Hs (by omega) hj hY, if_pos rfl]⟩)

lemma one_mem_Hs0 : (1 : EA d s) ∈ Hs d s 0 := by
  rw [mem_Hs, cj_zero, zero_smul, cas_eq_sum]
  have : ∀ e f : Fin d, adg (symRep d s) f e (1 : EA d s) = 0 := by
    intro e f; unfold adg; simp
  simp [this, adg]

lemma Pj_adM (hd : 2 ≤ d) (hS : IsDefiningSU S) (j : ℕ) (b : Fin N)
    (Y : EA d s) : Pj d s j (adM ((symAux S hS s).T b) Y) = adM ((symAux S hS s).T b) (Pj d s j Y) := by
  rw [adM_T_eq s hS, adM_T_eq s hS, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [map_smul, Pj_adg (by omega)]

/-- The sectors of (R5) on `End(Sym^s)`: the Casimir eigenspaces `ℋ_0, …, ℋ_s`. -/
def permSec (hS : IsDefiningSU S) : LaxData.Sectors (symAux S hS s).T where
  k := s
  P j := Pj d s j
  idem j := LinearMap.ext fun Y => by
    rw [LinearMap.comp_apply, Pj_Pj (by have := S.two_le; omega),
      if_pos ⟨Nat.lt_succ_iff.mp j.isLt, rfl⟩]
  orth j l hjl := LinearMap.ext fun Y => by
    rw [LinearMap.comp_apply, Pj_Pj (by have := S.two_le; omega),
      if_neg (fun h => hjl (Fin.ext h.2.symm))]
    rfl
  sum := LinearMap.ext fun Y => by
    rw [LinearMap.sum_apply, LinearMap.id_apply,
      Fin.sum_univ_eq_sum_range (fun j => Pj d s j Y) (s + 1),
      sum_Pj (by have := S.two_le; omega)]
  selfadj j X Y := ip_Pj (by have := S.two_le; omega) j X Y
  equivariant j b := LinearMap.ext fun Y => by
    simp only [LinearMap.comp_apply]
    exact Pj_adM s S.two_le hS j b Y
  range_zero := by
    have hd := S.two_le
    apply le_antisymm
    · rintro _ ⟨X, rfl⟩
      rw [show ((0 : Fin (s + 1)) : ℕ) = 0 from rfl, Pj0_eq hd]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨1, by rw [show ((0 : Fin (s + 1)) : ℕ) = 0 from rfl,
        Pj_Hs (by omega) (Nat.zero_le s) (one_mem_Hs0 s), if_pos rfl]⟩
  nonzero j h := by
    have hd := S.two_le
    have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
    apply hw_ne_zero hd hj
    have := LinearMap.congr_fun h ((symRep d s).g (i1 hd) (iD hd) ^ (j : ℕ))
    rwa [Pj_Hs (by omega) hj (hw_mem_Hs hd j), if_pos rfl] at this
  irred j M hM hinv := by
    have hd := S.two_le
    have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
    rw [range_Pj s hd hj] at hM ⊢
    exact (Kpz.Inputs.endSym hd s).irred j hj M hM (fun a b Y hY => adg_mem s hS M hinv a b hY)
  inequiv j l hjl φ hφ := LinearMap.ext fun Y => by
    have hd := S.two_le
    have hcas : ∀ Y, (symRep d s).cas (φ Y) = φ ((symRep d s).cas Y) := by
      intro Y
      rw [cas_eq_sum, cas_eq_sum, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [adg_comm s hS φ hφ, adg_comm s hS φ hφ]
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [Pj_comm (by omega) φ hcas l (Pj d s j Y), Pj_Pj (by omega),
      if_neg (fun h => hjl (Fin.ext h.2)), map_zero]

end Sec

/-! ### The degree filtration -/

section Filt

variable (s : ℕ)

/-- `𝒟_m = ⊕_{j ≤ m} ℋ_j`. -/
def Dm (m : ℕ) : Submodule ℂ (EA d s) where
  carrier := {Y | ∀ i, m < i → Pj d s i Y = 0}
  add_mem' ha hb i hi := by rw [map_add, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := map_zero _
  smul_mem' c Y hY i hi := by rw [map_smul, hY i hi, smul_zero]

lemma mem_Dm {m : ℕ} {Y : EA d s} : Y ∈ Dm s m ↔ ∀ i, m < i → Pj d s i Y = 0 := Iff.rfl

lemma acg_mem_Dm (hd : 2 ≤ d) {m : ℕ} {Y : EA d s} (hY : Y ∈ Dm s m)
    (a b : Fin d) : acg (symRep d s) a b Y ∈ Dm s (m + 1) := by
  intro i hi
  rw [← sum_Pj (by omega) Y, ← acgL_apply, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [acgL_apply]
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjm : j ≤ m
  · exact Pj_acg_tri hd hjs (Pj_mem (by omega) j Y) (Or.inr (by omega)) b a
  · rw [hY j (by omega)]
    show Pj d s i (acg (symRep d s) a b 0) = 0
    simp [acg]

lemma adg_mem_Dm (hd : 2 ≤ d) {m : ℕ} {Y : EA d s} (hY : Y ∈ Dm s m)
    (a b : Fin d) : adg (symRep d s) a b Y ∈ Dm s m := by
  intro i hi
  rw [Pj_adg (by omega), hY i hi]
  simp [adg]

lemma Dm_mono : Monotone (Dm (d := d) s) := fun _ _ h _ hY i hi => hY i (lt_of_le_of_lt h hi)

lemma g_mul_mem_Dm (hd : 2 ≤ d) {m : ℕ} {Y : EA d s} (hY : Y ∈ Dm s m)
    (a b : Fin d) : (symRep d s).g a b * Y ∈ Dm s (m + 1) := by
  have e : (symRep d s).g a b * Y
      = (2 : ℂ)⁻¹ • (acg (symRep d s) a b Y + adg (symRep d s) a b Y) := by
    unfold acg adg
    rw [show (symRep d s).g a b * Y + Y * (symRep d s).g a b + ((symRep d s).g a b * Y
      - Y * (symRep d s).g a b) = (2 : ℂ) • ((symRep d s).g a b * Y) by rw [two_smul]; abel,
      smul_smul]
    norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (acg_mem_Dm s hd hY a b)
    (Dm_mono s (Nat.le_succ m) (adg_mem_Dm s hd hY a b)))

lemma mul_g_mem_Dm (hd : 2 ≤ d) {m : ℕ} {Y : EA d s} (hY : Y ∈ Dm s m)
    (a b : Fin d) : Y * (symRep d s).g a b ∈ Dm s (m + 1) := by
  have e : Y * (symRep d s).g a b
      = (2 : ℂ)⁻¹ • (acg (symRep d s) a b Y - adg (symRep d s) a b Y) := by
    unfold acg adg
    rw [show (symRep d s).g a b * Y + Y * (symRep d s).g a b - ((symRep d s).g a b * Y
      - Y * (symRep d s).g a b) = (2 : ℂ) • (Y * (symRep d s).g a b) by rw [two_smul]; abel,
      smul_smul]
    norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (acg_mem_Dm s hd hY a b)
    (Dm_mono s (Nat.le_succ m) (adg_mem_Dm s hd hY a b)))

lemma cas_le_Dm (hd : 2 ≤ d) (hS : IsDefiningSU S) {m : ℕ} {Y : EA d s}
    (hY : Y ∈ Dm s m) :
    (trace (Yᴴ * (symAux S hS s).cas Y)).re ≤ d * ((m : ℝ) + 1) ^ 2 * (trace (Yᴴ * Y)).re := by
  have hd1 : 1 ≤ d := by omega
  have hcas : (symRep d s).cas Y = ∑ j ∈ range (s + 1), cj d j • Pj d s j Y := by
    conv_lhs => rw [← sum_Pj hd Y]
    rw [← casA_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [casA_apply]
    exact mem_Hs.mp (Pj_mem hd j Y)
  have hip : trace (Yᴴ * (symAux S hS s).cas Y)
      = ∑ j ∈ range (s + 1), (((cjR d j * hn (Pj d s j Y) ^ 2 : ℝ)) : ℂ) := by
    rw [cas_symAux s hS, hcas, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, show trace (Yᴴ * Pj d s j Y) = ip Y (Pj d s j Y)
      from rfl, ip_Pj_self hd, cj_eq hd1]
    push_cast; ring
  rw [hip, Complex.re_sum, ← hn_sq, hn_sq_Pj hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.ofReal_re]
  by_cases hjm : j ≤ m
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold cjR
    have hj : (j : ℝ) ≤ m := by exact_mod_cast hjm
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (j : ℝ) * (j + d - 1) ≤ m * (m + d - 1) :=
      mul_le_mul hj (by linarith) (by linarith) hm0
    nlinarith [sq_nonneg (m : ℝ)]
  · rw [hY j (by omega)]
    simp [hn]

/-- The degree filtration of (R5) with `C_deg = d`. -/
def permFilt (hS : IsDefiningSU S) : LaxData.Filtration (symAux S hS s) d where
  D := Dm s
  zero := by
    have hd := S.two_le
    apply le_antisymm
    · intro Y hY
      have h : Y = Pj d s 0 Y := by
        conv_lhs => rw [← sum_Pj (by omega) Y]
        rw [Finset.sum_eq_single 0]
        · intro j _ hj; exact hY j (Nat.pos_of_ne_zero hj)
        · simp
      rw [h, Pj0_eq hd]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      intro i hi
      rw [Pj_Hs (by omega) (Nat.zero_le s) (one_mem_Hs0 s), if_neg (by omega)]
  mono := Dm_mono s
  exhaust := ⟨s, eq_top_iff.mpr fun Y _ i hi => by rw [Pj_of_gt hi]; rfl⟩
  inv m b Y hY i hi := by
    rw [Pj_adM s S.two_le hS, hY i hi, map_zero]
  mulL m b Y hY := by
    rw [symAux_T]
    unfold GlRel.Q
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun a' _ => ?_
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ _
      (g_mul_mem_Dm s S.two_le hY a a')
  mulR m b Y hY := by
    rw [symAux_T]
    unfold GlRel.Q
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun a' _ => ?_
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _
      (mul_g_mem_Dm s S.two_le hY a a')
  cas m Y hY := cas_le_Dm s S.two_le hS hY

end Filt

/-! ### The sector chain of `R_s(0)` -/

section Chain

variable (s : ℕ)

lemma permData_R0 (hS : IsDefiningSU S) :
    (permData S hS).R s 0 = Rop (symL d s) (symU d s) 0 := by
  rw [R0_eq, permData_R, Rof, ← symZ hS s]
  simp only [Complex.ofReal_zero, zero_smul, zero_add, W0, Complex.ofReal_inv]
  congr 3
  ring_nf

lemma starG_symL : StarG (symL d s) := fun a b => by
  rw [GlRel.map_g, GlRel.map_g, star_auxHom, symRep_star]

lemma starU_symU : StarU (symU d s) := fun a b => by
  simp only [MU.map_E, stdMU_E, star_siteHom, conjTranspose_single, star_one]

lemma Kg_symL (a b : Fin d) (Y : EA d s) :
    Kg (symL d s) a b (auxHom (SymIdx d s) (Fin d) Y)
      = auxHom (SymIdx d s) (Fin d) (Kg (symRep d s) a b Y) := by
  simp only [Kg_eq, adg, GlRel.map_g, map_sum, map_sub, map_mul]

lemma blk_symU (F : Fin d → Fin d → EA d s) :
    (symU d s).blk (fun a b => auxHom (SymIdx d s) (Fin d) (F a b))
      = ∑ a, ∑ b, F a b ⊗ₖ Matrix.single a b 1 := by
  unfold MU.blk
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  show auxHom (SymIdx d s) (Fin d) (F a b) * siteHom (SymIdx d s) (Fin d) (Matrix.single a b 1)
    = F a b ⊗ₖ Matrix.single a b 1
  rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma kron_one_eq_sum (Y : EA d s) :
    Y ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
      = ∑ a, ∑ b, (if a = b then Y else 0) ⊗ₖ Matrix.single a b 1 := by
  ext ⟨i, x⟩ ⟨i', x'⟩
  simp only [kronecker_apply, Matrix.sum_apply, Matrix.one_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · by_cases h : x = x' <;> simp [h]
    · intro b _ hb; simp [hb, Ne.symm hb]
    · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha, Ne.symm ha]
  · simp

/-- lem:onesite(i) in block form for `R_s(0)`: `R^*(Y ⊗ 1)R = Σ_ab 𝒱_ab(Y) ⊗ e_ab`. -/
lemma R0_conj_blk (hS : IsDefiningSU S) (Y : EA d s) :
    ((permData S hS).R s 0)ᴴ * (Y ⊗ₖ 1) * (permData S hS).R s 0
      = ∑ a, ∑ b, Vm a b Y ⊗ₖ Matrix.single a b 1 := by
  have hM : (symU d s).Comm (auxHom (SymIdx d s) (Fin d) Y) := by
    intro a b
    rw [MU.map_E]
    exact aux_site_comm _ _
  rw [permData_R0, ← star_eq_conjTranspose, ← auxHom_apply,
    R0_conj (starG_symL s) (starU_symU s) (symCommU d s), XX_blk (symCommU d s) hM]
  simp only [Kg_symL, blk_symU]
  rw [auxHom_apply, kron_one_eq_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Vm_apply, sub_kron, smul_kronecker]

lemma liftL_blk (φ : Module.End ℂ (EA d s)) (W : Fin d → Fin d → EA d s) :
    liftL φ (∑ a, ∑ b, W a b ⊗ₖ Matrix.single a b (1 : ℂ))
      = ∑ a, ∑ b, φ (W a b) ⊗ₖ Matrix.single a b 1 := by
  ext ⟨i, x⟩ ⟨i', x'⟩
  have hblk : (Matrix.of fun c c' => (∑ a, ∑ b, W a b ⊗ₖ Matrix.single a b (1 : ℂ)) (c, x) (c', x'))
      = W x x' := by
    ext c c'
    simp only [of_apply, Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x']
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
    · simp
  simp only [liftL, of_apply]
  rw [hblk]
  simp only [Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
  · simp

lemma sum_perm4 {α β : Type*} [Fintype α] [Fintype β] (F : β → β → α → α → ℝ) :
    ∑ i, ∑ x, ∑ j, ∑ y, F y x i j = ∑ a, ∑ b, ∑ i, ∑ j, F a b i j :=
  calc _ = ∑ i, ∑ x, ∑ y, ∑ j, F y x i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ y, ∑ x, ∑ j, F y x i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y, ∑ i, ∑ x, ∑ j, F y x i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma re_trace_blk (W : Fin d → Fin d → EA d s) :
    (trace ((∑ a, ∑ b, W a b ⊗ₖ Matrix.single a b (1 : ℂ))ᴴ
      * ∑ a, ∑ b, W a b ⊗ₖ Matrix.single a b (1 : ℂ))).re = ∑ a, ∑ b, hn (W a b) ^ 2 := by
  have hentry : ∀ i x i' x', (∑ a, ∑ b, W a b ⊗ₖ Matrix.single a b (1 : ℂ)) (i, x) (i', x')
      = W x x' i i' := by
    intro i x i' x'
    simp only [Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x']
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [ha]
    · simp
  set Z := ∑ a, ∑ b, W a b ⊗ₖ Matrix.single a b (1 : ℂ) with hZ
  rw [re_trace_conjTranspose_mul_self Z]
  simp only [hn_sq, re_trace_conjTranspose_mul_self, Fintype.sum_prod_type, hentry]
  exact sum_perm4 (fun a b i j => Complex.normSq (W a b j i))

lemma sum_rot {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ x, ∑ x', ∑ a, ∑ b, f a b x x' = ∑ a, ∑ b, ∑ x, ∑ x', f a b x x' :=
  calc _ = ∑ x, ∑ a, ∑ x', ∑ b, f a b x x' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ b, ∑ x', f a b x x' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ x', f a b x x' := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- eq:pjl for `R_s(0)` is Part I's sector chain `p_jl` (`Kpz.Rows.Finite.pkl`). -/
lemma pjl_eq (hS : IsDefiningSU S) {j : ℕ} (hj : j ≤ s) (l : ℕ) :
    LaxData.pjl ((permData S hS).R s 0) (Pj d s j) (Pj d s l) = pkl d s j l := by
  have hd := S.two_le
  unfold LaxData.pjl pkl lamF hsM
  rw [range_Pj s hd hj, Fintype.card_fin]
  simp only [R0_conj_blk s hS, liftL_blk s, re_trace_blk s, FV, LinearMap.comp_apply]
  rw [div_div, div_eq_inv_mul, mul_inv]
  congr 1
  simp only [Fintype.sum_prod_type]
  exact sum_rot (fun a b x x' => hn (Pj d s l (Vm a b (Pj d s j (Matrix.single x x' 1)))) ^ 2)

end Chain

/-! ### (R5) -/

/-- (R5) for the permutation chain, with `C_deg = d` and `C_abs = 12 d²(d+1)(d-1)²`. -/
theorem perm_R5 (hS : IsDefiningSU S) : (permData S hS).R5 := by
  have hd := S.two_le
  refine ⟨(d : ℝ), 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2), fun s hs => ?_⟩
  set C := secChain (t := s) hd with hC
  have hw : ∀ j, 1 ≤ j → j ≤ s → 0 < wt d j := fun j hj _ => wt_pos hd hj
  have hdb : ∀ j, 1 ≤ j → j < s → wt d j * C.p j (j + 1) = wt d (j + 1) * C.p (j + 1) j :=
    fun j hj1 hjt => wt_db hd hj1 hjt
  have hdn : ∀ j, 1 ≤ j → j ≤ s → 0 < C.p j (j - 1) := by
    intro j hj1 hjt
    refine lt_of_lt_of_le ?_ (pkl_lower hd hj1 hjt)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have : (0 : ℝ) < (s : ℝ) - j + 1 := by
      have : (j : ℝ) ≤ s := by exact_mod_cast hjt
      linarith
    have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have : 0 < W0 s := by unfold W0; positivity
    positivity
  refine ⟨permSec s hS, permFilt s hS, fun j => C.hitm (wt d) j, ?_, ?_, ?_, ?_⟩
  · simp [Chain.hitm]
  · intro j
    exact C.hitm_nonneg (wt d) hw hdn j (Nat.lt_succ_iff.mp j.isLt)
  · intro j hj
    have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hjs : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
    have h := C.hit_sol (fun _ _ h => secChain_tri hd h) (wt d) hw hdb hdn j hj1 hjs
    show 1 + ∑ l : Fin (s + 1), LaxData.pjl ((permData S hS).R s 0) (Pj d s j) (Pj d s l)
      * C.hitm (wt d) l ≤ C.hitm (wt d) j
    simp only [pjl_eq s hS hjs]
    rw [Fin.sum_univ_eq_sum_range (fun l => pkl d s j l * C.hitm (wt d) l) (s + 1)]
    exact le_of_eq h
  · intro j
    have hjs : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
    calc C.hitm (wt d) j ≤ C.hitm (wt d) s := C.hitm_le (wt d) hw hdn j hjs
      _ ≤ 12 * ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2) * Kpz.Rows.Lsec s := hitm_le hd hs
      _ = _ := by unfold Kpz.Rows.Lsec; ring

end Kpz.LaxFamily
