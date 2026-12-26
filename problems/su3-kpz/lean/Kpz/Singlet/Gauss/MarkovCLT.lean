import Kpz.Singlet.ColourChain
import Mathlib.Probability.Distributions.Gaussian.Real

/-! lem:markov-clt: the central limit theorem for the colour chain.

The stationary colour chain `P` of lem:walk (iii) on `[d]`: the first colour is uniform and each
next colour is uniform among the `d - 1` others. A word `c : Fin M → Fin d` gets the weight
`d⁻¹ Σ_a cw M a c`, where `cw M a c = Π_i P(c_{i-1}, c_i)` with `c_{-1} = a` (the first colour
after a uniform colour `a` is again uniform). Expectations of products `Π_i φ_i(c_i)` are matrix
products `d⁻¹ 1ᵀ P D_0 P D_1 ⋯ P D_{M-1} 1` (`sum_cw_prod`).

The proof is the block argument of the manuscript: blocks of `ℓ` letters separated by gaps of `g`
letters. Since `P^g = Π + (-r)^g (1 - Π)` with `Π` the matrix with all entries `1/d` and `r = rr d`,
replacing each gap by `Π` makes the blocks independent, at a cost `2K r^g` for `K` blocks in the
`ℓ∞` operator norm; the gaps themselves contribute `|μ| (E S_G²)^{1/2}` with
`E[(-1)^{i+j} q(c_i) q(c_j)] = χ r^{|i-j|}`. -/

noncomputable section
open Matrix Finset Filter Topology

namespace Kpz.Singlet.Colour

open Kpz.Singlet (vel one_add_rr_div sum_pow_dist_eq sum_pow_dist_succ le_sum_pow_dist)
open Kpz.Singlet.Branch (rr rr_nonneg rr_le_half chi chi_nonneg)

variable {d : ℕ}

/-- The transition weights of the colour chain: `P(a, b) = 1{a ≠ b}/(d - 1)`. -/
def tr (a b : Fin d) : ℝ := if a = b then 0 else rr d

theorem tr_nonneg (hd : 2 ≤ d) (a b : Fin d) : 0 ≤ tr a b := by
  unfold tr; split_ifs
  · exact le_rfl
  · exact rr_nonneg hd

theorem tr_comm (a b : Fin d) : tr a b = tr b a := by
  unfold tr; by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem sum_tr (hd : 2 ≤ d) (a : Fin d) : ∑ b, tr a b = 1 := by
  unfold tr
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : ((univ : Finset (Fin d)).filter fun b => ¬a = b).card = d - 1 := by
    rw [Finset.filter_ne univ a, Finset.card_erase_of_mem (mem_univ a), card_univ,
      Fintype.card_fin]
  rw [hc, rr, Nat.cast_sub (by omega)]
  have : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  push_cast
  field_simp

/-- The weight of the colours `c_0, …, c_{M-1}` after the colour `a`. -/
def cw : (M : ℕ) → Fin d → (Fin M → Fin d) → ℝ
  | 0, _, _ => 1
  | M + 1, a, c => tr a (c 0) * cw M (c 0) (Fin.tail c)

theorem cw_nonneg (hd : 2 ≤ d) : ∀ (M : ℕ) (a : Fin d) (c : Fin M → Fin d), 0 ≤ cw M a c
  | 0, _, _ => by simp [cw]
  | M + 1, a, c => mul_nonneg (tr_nonneg hd _ _) (cw_nonneg hd M _ _)

/-- The transition matrix `P`. -/
def Pm : Matrix (Fin d) (Fin d) ℂ := of fun a b => (tr a b : ℂ)

/-- `P D_0 P D_1 ⋯ P D_{M-1}` with `D_i = diag(φ_i)`. -/
def mm : (M : ℕ) → (ℕ → Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | M + 1, φ => Pm * diagonal (φ 0) * mm M (fun i => φ (i + 1))

/-- Expectations of products are matrix products. -/
theorem sum_cw_prod (M : ℕ) (φ : ℕ → Fin d → ℂ) (a : Fin d) :
    ∑ c : Fin M → Fin d, (cw M a c : ℂ) * ∏ i : Fin M, φ i (c i) =
      (mm M φ *ᵥ fun _ => 1) a := by
  induction M generalizing φ a with
  | zero => simp [cw, mm]
  | succ M ih =>
    have hR : (mm (M + 1) φ *ᵥ fun _ => (1 : ℂ)) a = ∑ b, (tr a b : ℂ) *
        (φ 0 b * (mm M (fun i => φ (i + 1)) *ᵥ fun _ => (1 : ℂ)) b) := by
      rw [mm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Pm, of_apply, diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hR, ← (Fin.consEquiv fun _ : Fin (M + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cw, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ,
      Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ih (fun i => φ (i + 1)) b, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast
    ring

/-- The mean of a vector. -/
def avg (v : Fin d → ℂ) : ℂ := (1 / d : ℂ) * ∑ a, v a

/-- The expectation under the stationary chain of length `M`. -/
def cE (M : ℕ) (F : (Fin M → Fin d) → ℂ) : ℂ :=
  (1 / d : ℂ) * ∑ a, ∑ c : Fin M → Fin d, (cw M a c : ℂ) * F c

/-- The expectation of a real function under the stationary chain of length `M`. -/
def cER (M : ℕ) (F : (Fin M → Fin d) → ℝ) : ℝ :=
  (1 / d : ℝ) * ∑ a, ∑ c : Fin M → Fin d, cw M a c * F c

theorem cE_prod (M : ℕ) (φ : ℕ → Fin d → ℂ) :
    cE M (fun c => ∏ i : Fin M, φ i (c i)) = avg (mm M φ *ᵥ fun _ => 1) := by
  unfold cE avg
  congr 1
  exact Finset.sum_congr rfl fun a _ => sum_cw_prod M φ a

theorem cE_ofReal (M : ℕ) (F : (Fin M → Fin d) → ℝ) :
    cE M (fun c => (F c : ℂ)) = (cER M F : ℂ) := by
  unfold cE cER; push_cast; rfl

theorem mm_add (m n : ℕ) (φ : ℕ → Fin d → ℂ) :
    mm (m + n) φ = mm m φ * mm n (fun i => φ (i + m)) := by
  induction m generalizing φ with
  | zero => simp [mm]
  | succ m ih =>
    have e : (fun i => φ (i + (m + 1))) = (fun i => (fun j => φ (j + 1)) (i + m)) := by
      funext i; simp only [add_assoc]
    rw [show m + 1 + n = (m + n) + 1 by ring, mm, mm, ih, e]
    exact (Matrix.mul_assoc _ _ _).symm

theorem periodic_mul {p : ℕ} {φ : ℕ → Fin d → ℂ} (hφ : ∀ i, φ (i + p) = φ i) (K : ℕ) (i : ℕ) :
    φ (i + K * p) = φ i := by
  induction K generalizing i with
  | zero => simp
  | succ K ihK => rw [show i + (K + 1) * p = (i + K * p) + p by ring, hφ, ihK]

theorem mm_mul_periodic {p : ℕ} {φ : ℕ → Fin d → ℂ} (hφ : ∀ i, φ (i + p) = φ i) (K : ℕ) :
    mm (K * p) φ = mm p φ ^ K := by
  induction K with
  | zero => simp [mm]
  | succ K ih =>
    have hK := periodic_mul hφ K
    rw [show (K + 1) * p = K * p + p by ring, mm_add, ih, pow_succ]
    congr 2
    funext i
    exact hK i

theorem mm_one (n : ℕ) : mm (d := d) n (fun _ _ => (1 : ℂ)) = Pm ^ n := by
  induction n with
  | zero => simp [mm]
  | succ n ih => rw [mm, ih, diagonal_one, Matrix.mul_one, pow_succ']


/-! ### The matrix `Π` and the powers of `P` -/

/-- The matrix with all entries `1/d`. -/
def Pi1 : Matrix (Fin d) (Fin d) ℂ := of fun _ _ => (1 / d : ℂ)

theorem Pi1_mulVec (v : Fin d → ℂ) : Pi1 *ᵥ v = fun _ => avg v := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Pi1, of_apply, avg, Finset.mul_sum]

theorem Pi1_mul_Pi1 (hd : 0 < d) : (Pi1 : Matrix (Fin d) (Fin d) ℂ) * Pi1 = Pi1 := by
  ext a b
  simp only [Pi1, Matrix.mul_apply, of_apply, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem Pm_eq (hd : 2 ≤ d) : (Pm : Matrix (Fin d) (Fin d) ℂ) = Pi1 - (rr d : ℂ) • (1 - Pi1) := by
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  ext a b
  simp only [Pm, Pi1, tr, of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases h : a = b
  · subst h
    simp only [if_true]
    rw [rr]
    push_cast
    have h1' : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast h1
    have h0' : (d : ℂ) ≠ 0 := by exact_mod_cast h0
    field_simp
    ring
  · simp only [if_neg h]
    rw [rr]
    push_cast
    have h1' : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast h1
    have h0' : (d : ℂ) ≠ 0 := by exact_mod_cast h0
    field_simp
    ring

theorem Pm_pow (hd : 2 ≤ d) (g : ℕ) :
    (Pm : Matrix (Fin d) (Fin d) ℂ) ^ g = Pi1 + ((-(rr d : ℂ)) ^ g) • (1 - Pi1) := by
  have hP := Pi1_mul_Pi1 (d := d) (by omega)
  have e1 : (Pi1 : Matrix (Fin d) (Fin d) ℂ) * (1 - Pi1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have e2 : (1 - Pi1 : Matrix (Fin d) (Fin d) ℂ) * Pi1 = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
  have e3 : (1 - Pi1 : Matrix (Fin d) (Fin d) ℂ) * (1 - Pi1) = 1 - Pi1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, e1, sub_zero]
  induction g with
  | zero =>
    simp
  | succ g ih =>
    rw [pow_succ, ih, Pm_eq hd]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, hP, pow_succ]
    module

theorem Pm_mulVec_one (hd : 2 ≤ d) : (Pm : Matrix (Fin d) (Fin d) ℂ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Pm, of_apply, mul_one]
  rw [← Complex.ofReal_sum, sum_tr hd, Complex.ofReal_one]

theorem avg_Pm_mulVec (hd : 2 ≤ d) (v : Fin d → ℂ) : avg (Pm *ᵥ v) = avg v := by
  simp only [avg, Matrix.mulVec, dotProduct, Pm, of_apply]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ a, (tr a b : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]
    simp_rw [tr_comm _ b]
    rw [sum_tr hd, Complex.ofReal_one]
  rw [this, one_mul]

/-! ### One- and two-point functions -/

theorem mm_congr : ∀ {M : ℕ} {φ ψ : ℕ → Fin d → ℂ}, (∀ i < M, φ i = ψ i) → mm M φ = mm M ψ
  | 0, _, _, _ => rfl
  | M + 1, φ, ψ, h => by
    rw [mm, mm, h 0 (by omega), mm_congr fun i hi => h (i + 1) (by omega)]

theorem mm_succ_right (k : ℕ) (φ : ℕ → Fin d → ℂ) :
    mm (k + 1) φ = mm k φ * (Pm * diagonal (φ k)) := by
  rw [mm_add]
  simp [mm]

theorem Pm_pow_mulVec_one (hd : 2 ≤ d) (n : ℕ) :
    ((Pm : Matrix (Fin d) (Fin d) ℂ) ^ n) *ᵥ (fun _ => 1) = fun _ => 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, Pm_mulVec_one hd, ih]

theorem avg_Pm_pow_mulVec (hd : 2 ≤ d) (n : ℕ) (v : Fin d → ℂ) :
    avg (((Pm : Matrix (Fin d) (Fin d) ℂ) ^ n) *ᵥ v) = avg v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, avg_Pm_mulVec hd, ih]

/-- The observable `f` at the position `k` and `1` elsewhere. -/
def ind1 (k : ℕ) (f : Fin d → ℂ) : ℕ → Fin d → ℂ := fun i a => if i = k then f a else 1

/-- The observables `f` at `k` and `h` at `l`, `1` elsewhere. -/
def ind2 (k l : ℕ) (f h : Fin d → ℂ) : ℕ → Fin d → ℂ :=
  fun i a => if i = k then f a else if i = l then h a else 1

theorem prod_ind1 {M k : ℕ} (hk : k < M) (f : Fin d → ℂ) (c : Fin M → Fin d) :
    ∏ i : Fin M, ind1 k f i (c i) = f (c ⟨k, hk⟩) := by
  rw [Finset.prod_eq_single ⟨k, hk⟩ (fun i _ hi => by
    unfold ind1; rw [if_neg (fun h => hi (Fin.ext h))]) (fun h => absurd (mem_univ _) h)]
  simp [ind1]

theorem prod_ind2 {M k l : ℕ} (hkl : k < l) (hl : l < M) (f h : Fin d → ℂ) (c : Fin M → Fin d) :
    ∏ i : Fin M, ind2 k l f h i (c i) = f (c ⟨k, by omega⟩) * h (c ⟨l, hl⟩) := by
  rw [← Finset.prod_erase_mul _ _ (mem_univ ⟨l, hl⟩),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.2 ⟨fun e => by
      have := congrArg Fin.val e; simp at this; omega, mem_univ (⟨k, by omega⟩ : Fin M)⟩)]
  rw [Finset.prod_eq_one fun i hi => by
    have h1 := Finset.ne_of_mem_erase hi
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    unfold ind2
    rw [if_neg (fun e => h1 (Fin.ext e)), if_neg (fun e => h2 (Fin.ext e))]]
  simp only [ind2, if_true, one_mul, show l ≠ k by omega, if_false]

/-- Stationarity: `E f(c_k) = avg f`. -/
theorem cE_one_point (hd : 2 ≤ d) {M k : ℕ} (hk : k < M) (f : Fin d → ℂ) :
    cE M (fun c => f (c ⟨k, hk⟩)) = avg f := by
  have e := cE_prod M (ind1 k f)
  simp only [prod_ind1 hk] at e
  rw [e]
  obtain ⟨n, rfl⟩ : ∃ n, M = k + (n + 1) := ⟨M - k - 1, by omega⟩
  rw [mm_add, mm_congr (ψ := fun _ _ => 1) (fun i hi => by
    funext a; simp [ind1, show i ≠ k by omega]), mm_one, mm,
    mm_congr (ψ := fun _ _ => 1) (fun i hi => by funext a; simp [ind1])]
  rw [mm_one, ← Matrix.mulVec_mulVec, avg_Pm_pow_mulVec hd, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, avg_Pm_mulVec hd, Pm_pow_mulVec_one hd]
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Matrix.mulVec, dotProduct, diagonal_apply, ind1]

/-- The two-point function: `E f(c_k) h(c_l) = avg (f · P^{l-k} h)` for `k < l`. -/
theorem cE_two_point (hd : 2 ≤ d) {M k l : ℕ} (hkl : k < l) (hl : l < M) (f h : Fin d → ℂ) :
    cE M (fun c => f (c ⟨k, by omega⟩) * h (c ⟨l, hl⟩)) =
      avg (fun a => f a * (((Pm : Matrix (Fin d) (Fin d) ℂ) ^ (l - k)) *ᵥ h) a) := by
  have e := cE_prod M (ind2 k l f h)
  simp only [prod_ind2 hkl hl] at e
  rw [e]
  obtain ⟨m, rfl⟩ : ∃ m, l = k + 1 + m := ⟨l - k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, M = k + 1 + m + 1 + n := ⟨M - k - m - 2, by omega⟩
  set φ := ind2 k (k + 1 + m) f h with hφ
  have s1 : mm (k + 1 + m + 1 + n) φ = mm k φ * (Pm * diagonal (φ k)) *
      mm m (fun i => φ (i + (k + 1))) * (Pm * diagonal (φ (k + 1 + m))) *
        mm n (fun i => φ (i + (k + 1 + m + 1))) := by
    rw [mm_add, mm_succ_right, mm_add, mm_succ_right]
  have o1 : mm k φ = Pm ^ k := by
    rw [← mm_one]; exact mm_congr fun i hi => by
      funext a; simp [hφ, ind2, show i ≠ k by omega, show i ≠ k + 1 + m by omega]
  have o2 : mm m (fun i => φ (i + (k + 1))) = Pm ^ m := by
    rw [← mm_one]; exact mm_congr fun i hi => by
      funext a; simp [hφ, ind2, show i + (k + 1) ≠ k by omega,
        show i + (k + 1) ≠ k + 1 + m by omega]
  have o3 : mm n (fun i => φ (i + (k + 1 + m + 1))) = Pm ^ n := by
    rw [← mm_one]; exact mm_congr fun i hi => by
      funext a; simp [hφ, ind2, show i + (k + 1 + m + 1) ≠ k by omega,
        show i + (k + 1 + m + 1) ≠ k + 1 + m by omega]
  have f1 : φ k = f := by funext a; simp [hφ, ind2]
  have f2 : φ (k + 1 + m) = h := by funext a; simp [hφ, ind2, show k + 1 + m ≠ k by omega]
  rw [s1, o1, o2, o3, f1, f2]
  simp only [← Matrix.mulVec_mulVec, Pm_pow_mulVec_one hd, avg_Pm_pow_mulVec hd,
    avg_Pm_mulVec hd]
  rw [show (k + 1 + m - k) = m + 1 by omega, pow_succ, ← Matrix.mulVec_mulVec]
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Matrix.mulVec, dotProduct, diagonal_apply]

/-! ### Moments of linear statistics of the staggered charge -/

theorem cE_add (M : ℕ) (F G : (Fin M → Fin d) → ℂ) :
    cE M (fun c => F c + G c) = cE M F + cE M G := by
  simp only [cE, mul_add, Finset.sum_add_distrib]

theorem cE_sum {ι : Type*} (s : Finset ι) (M : ℕ) (F : ι → (Fin M → Fin d) → ℂ) :
    cE M (fun c => ∑ i ∈ s, F i c) = ∑ i ∈ s, cE M (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cE]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [cE_add, ih]

theorem cE_smul (M : ℕ) (z : ℂ) (F : (Fin M → Fin d) → ℂ) :
    cE M (fun c => z * F c) = z * cE M F := by
  simp only [cE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

variable (q : Fin d → ℝ)

/-- The charge as a complex vector. -/
def qc : Fin d → ℂ := fun a => (q a : ℂ)

theorem avg_qc (hq : ∑ a, q a = 0) : avg (qc q) = 0 := by
  simp only [avg, qc]
  rw [← Complex.ofReal_sum, hq, Complex.ofReal_zero, mul_zero]

theorem Pm_pow_mulVec_qc (hd : 2 ≤ d) (hq : ∑ a, q a = 0) (h : ℕ) :
    ((Pm : Matrix (Fin d) (Fin d) ℂ) ^ h) *ᵥ qc q = ((-(rr d : ℂ)) ^ h) • qc q := by
  rw [Pm_pow hd, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi1_mulVec, avg_qc q hq]
  funext a
  simp

theorem avg_qc_mul_qc : avg (fun a => qc q a * qc q a) = (chi q : ℂ) := by
  simp only [avg, qc, chi]
  push_cast
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => by ring
  · simp

/-- `E q(c_k) q(c_l) = χ (-r)^{|k-l|}`. -/
theorem cE_qq (hd : 2 ≤ d) (hq : ∑ a, q a = 0) {M : ℕ} (k l : Fin M) :
    cE M (fun c => qc q (c k) * qc q (c l)) =
      (chi q : ℂ) * (-(rr d : ℂ)) ^ ((k : ℕ) - l + ((l : ℕ) - k)) := by
  rcases lt_trichotomy (k : ℕ) l with h | h | h
  · have e := cE_two_point hd (M := M) h l.2 (qc q) (qc q)
    simp only [Fin.eta] at e
    rw [e, Pm_pow_mulVec_qc q hd hq, show (k : ℕ) - l = 0 by omega, zero_add]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← avg_qc_mul_qc q]
    simp only [avg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  · have hkl : k = l := Fin.ext h
    subst hkl
    have e := cE_one_point hd k.2 (fun a => qc q a * qc q a)
    simp only [Fin.eta] at e
    rw [e, avg_qc_mul_qc, Nat.sub_self, pow_zero, mul_one]
  · have e := cE_two_point hd (M := M) h k.2 (qc q) (qc q)
    simp only [Fin.eta] at e
    have e2 : (fun c : Fin M → Fin d => qc q (c k) * qc q (c l)) =
        fun c => qc q (c l) * qc q (c k) := by funext c; ring
    rw [e2, e, Pm_pow_mulVec_qc q hd hq, show (l : ℕ) - k = 0 by omega, add_zero]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← avg_qc_mul_qc q]
    simp only [avg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring

theorem cE_q (hd : 2 ≤ d) (hq : ∑ a, q a = 0) {M : ℕ} (k : Fin M) :
    cE M (fun c => qc q (c k)) = 0 := by
  have e := cE_one_point hd k.2 (qc q)
  simp only [Fin.eta] at e
  rw [e, avg_qc q hq]

/-- The second moment of a linear statistic: `E(Σ_i s_i q(c_i))² = χ Σ_{i,j} s_i s_j (-r)^{|i-j|}`. -/
theorem cE_lin_sq (hd : 2 ≤ d) (hq : ∑ a, q a = 0) {M : ℕ} (s : Fin M → ℝ) :
    cE M (fun c => ((∑ i, s i * q (c i) : ℝ) : ℂ) ^ 2) =
      (chi q : ℂ) * ∑ i, ∑ j, (s i * s j : ℂ) * (-(rr d : ℂ)) ^ ((i : ℕ) - j + ((j : ℕ) - i)) := by
  have e : (fun c : Fin M → Fin d => ((∑ i, s i * q (c i) : ℝ) : ℂ) ^ 2) =
      fun c => ∑ i, ∑ j, (s i * s j : ℂ) * (qc q (c i) * qc q (c j)) := by
    funext c
    push_cast
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [qc]; ring
  rw [e, cE_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cE_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cE_smul, cE_qq q hd hq]
  ring

/-- The row sums of `r^{|i-j|}`. -/
theorem sum_pow_dist_row_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (i M : ℕ) :
    ∑ j ∈ range M, r ^ (i - j + (j - i)) ≤ (1 + r) / (1 - r) := by
  have hsub : range M ⊆ range (i + 1) ∪ Ico (i + 1) (i + 1 + M) := by
    intro j hj
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hj ⊢
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have hdisj : Disjoint (range (i + 1)) (Ico (i + 1) (i + 1 + M)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  rw [Finset.sum_union hdisj]
  have h1 : ∑ j ∈ range (i + 1), r ^ (i - j + (j - i)) ≤ 1 / (1 - r) := by
    have e : ∑ j ∈ range (i + 1), r ^ (i - j + (j - i)) = ∑ j ∈ range (i + 1), r ^ j := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      congr 1
      omega
    rw [e, Finset.range_eq_Ico]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := i + 1) hr0 hr1
    simpa using this
  have h2 : ∑ j ∈ Ico (i + 1) (i + 1 + M), r ^ (i - j + (j - i)) ≤ r / (1 - r) := by
    rw [Finset.sum_Ico_eq_sum_range, show i + 1 + M - (i + 1) = M by omega]
    have e : ∑ k ∈ range M, r ^ (i - (i + 1 + k) + (i + 1 + k - i)) = ∑ k ∈ Ico 1 (M + 1), r ^ k := by
      rw [Finset.sum_Ico_eq_sum_range, show M + 1 - 1 = M by omega]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      omega
    rw [e]
    simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := M + 1) hr0 hr1
  have e3 : (1 + r) / (1 - r) = 1 / (1 - r) + r / (1 - r) := by ring
  rw [e3]
  linarith

/-! ### The chain expectation as a probability -/

omit q in
theorem cE_one (hd : 2 ≤ d) (M : ℕ) : cE (d := d) M (fun _ => (1 : ℂ)) = 1 := by
  have e := cE_prod (d := d) M (fun _ _ => (1 : ℂ))
  simp only [Finset.prod_const_one] at e
  rw [e, mm_one, avg_Pm_pow_mulVec hd]
  simp only [avg, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast (show 0 < d by omega).ne'
  field_simp

omit q in
theorem cER_one (hd : 2 ≤ d) (M : ℕ) : cER (d := d) M (fun _ => (1 : ℝ)) = 1 := by
  have := cE_ofReal (d := d) M (fun _ => (1 : ℝ))
  push_cast at this
  rw [cE_one hd] at this
  exact_mod_cast this.symm

omit q in
theorem norm_cE_le (hd : 2 ≤ d) (M : ℕ) (F : (Fin M → Fin d) → ℂ) :
    ‖cE M F‖ ≤ cER M (fun c => ‖F c‖) := by
  unfold cE cER
  rw [norm_mul]
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_)))) (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cw_nonneg hd _ _ _)]

omit q in
theorem cER_add (M : ℕ) (F G : (Fin M → Fin d) → ℝ) :
    cER M (fun c => F c + G c) = cER M F + cER M G := by
  simp only [cER, mul_add, Finset.sum_add_distrib]

omit q in
theorem cER_smul (M : ℕ) (z : ℝ) (F : (Fin M → Fin d) → ℝ) :
    cER M (fun c => z * F c) = z * cER M F := by
  simp only [cER, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

omit q in
theorem cER_nonneg (hd : 2 ≤ d) (M : ℕ) {F : (Fin M → Fin d) → ℝ} (hF : ∀ c, 0 ≤ F c) :
    0 ≤ cER M F := by
  unfold cER
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (cw_nonneg hd _ _ _) (hF c))

omit q in
theorem cER_mono (hd : 2 ≤ d) (M : ℕ) {F G : (Fin M → Fin d) → ℝ} (h : ∀ c, F c ≤ G c) :
    cER M F ≤ cER M G := by
  unfold cER
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h c) (cw_nonneg hd _ _ _)) (by positivity)

omit q in
/-- Jensen: `E|X| ≤ (E X²)^{1/2}`. -/
theorem cER_abs_le_sqrt (hd : 2 ≤ d) (M : ℕ) (X : (Fin M → Fin d) → ℝ) :
    cER M (fun c => |X c|) ≤ √(cER M (fun c => X c ^ 2)) := by
  set m := cER M (fun c => |X c|)
  have h0 := cER_nonneg hd M (F := fun c => (|X c| - m) ^ 2) fun c => sq_nonneg _
  have e : (fun c => (|X c| - m) ^ 2) = fun c => X c ^ 2 + (-2 * m) * |X c| + m ^ 2 * 1 := by
    funext c; rw [sub_sq, sq_abs]; ring
  rw [e, cER_add, cER_add, cER_smul, cER_smul, cER_one hd] at h0
  have hm : 0 ≤ m := cER_nonneg hd M fun c => abs_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

/-- The second moment of a linear statistic with coefficients `|s_i| ≤ 1`. -/
theorem cER_lin_sq_le (hd : 3 ≤ d) (hq : ∑ a, q a = 0) {M : ℕ} (s : Fin M → ℝ)
    (hs : ∀ i, |s i| ≤ 1) :
    cER M (fun c => (∑ i, s i * q (c i)) ^ 2) ≤ chi q * (∑ i, |s i|) / vel d := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 : rr d < 1 := lt_of_le_of_lt (rr_le_half hd) (by norm_num)
  have e := cE_lin_sq q (show 2 ≤ d by omega) hq s
  have e2 : cE M (fun c => ((∑ i, s i * q (c i) : ℝ) : ℂ) ^ 2) =
      (cER M (fun c => (∑ i, s i * q (c i)) ^ 2) : ℂ) := by
    rw [← cE_ofReal]; push_cast; rfl
  have e3 : (chi q : ℂ) * ∑ i, ∑ j, (s i * s j : ℂ) * (-(rr d : ℂ)) ^ ((i : ℕ) - j + ((j : ℕ) - i)) =
      ((chi q * ∑ i, ∑ j, s i * s j * (-rr d) ^ ((i : ℕ) - j + ((j : ℕ) - i)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e2, e3] at e
  have e4 := Complex.ofReal_injective e
  rw [e4, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (chi_nonneg q)
  have hrow : ∀ i : Fin M, ∑ j : Fin M, rr d ^ ((i : ℕ) - j + ((j : ℕ) - i)) ≤ 1 / vel d := by
    intro i
    rw [← one_add_rr_div hd]
    have := sum_pow_dist_row_le hr0 hr1 i M
    rwa [← Fin.sum_univ_eq_sum_range (fun j => rr d ^ ((i : ℕ) - j + (j - i))) M] at this
  calc ∑ i, ∑ j, s i * s j * (-rr d) ^ ((i : ℕ) - j + ((j : ℕ) - i))
      ≤ ∑ i, |s i| * ∑ j : Fin M, rr d ^ ((i : ℕ) - j + ((j : ℕ) - i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : s i * s j * (-rr d) ^ ((i : ℕ) - j + ((j : ℕ) - i)) ≤
            |s i * s j * (-rr d) ^ ((i : ℕ) - j + ((j : ℕ) - i))| := le_abs_self _
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr0] at h1
        refine h1.trans ?_
        have := hs j
        have h2 : 0 ≤ rr d ^ ((i : ℕ) - j + ((j : ℕ) - i)) := pow_nonneg hr0 _
        have h3 := abs_nonneg (s i)
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h3 h2)]
    _ ≤ ∑ i, |s i| * (1 / vel d) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
    _ = (∑ i, |s i|) / vel d := by rw [← Finset.sum_mul]; ring

/-! ### One block -/

/-- The sign `(-1)^{i+1}` of the position `i` (positions are counted from `1` in the manuscript). -/
def sg (i : ℕ) : ℝ := (-1) ^ (i + 1)

theorem abs_sg (i : ℕ) : |sg i| = 1 := by simp [sg]

/-- `S_M = Σ_{i=1}^M (-1)^i q(η_i)`. -/
def Sm (M : ℕ) (c : Fin M → Fin d) : ℝ := ∑ i : Fin M, sg i * q (c i)

/-- `g(ℓ) = Σ_{i,i'<ℓ} r^{|i-i'|}`. -/
def gl (d ℓ : ℕ) : ℝ := ∑ i ∈ range ℓ, ∑ i' ∈ range ℓ, rr d ^ (i - i' + (i' - i))

theorem sg_mul_sg_mul (i j : ℕ) (r : ℝ) :
    sg i * sg j * (-r) ^ (i - j + (j - i)) = r ^ (i - j + (j - i)) := by
  unfold sg
  rw [neg_pow r, ← mul_assoc, ← pow_add, ← pow_add]
  have : Even (i + 1 + (j + 1) + (i - j + (j - i))) := by
    rcases le_total i j with h | h
    · exact ⟨j + 1, by omega⟩
    · exact ⟨i + 1, by omega⟩
  rw [this.neg_one_pow, one_mul]

theorem cER_Sm_sq (hd : 2 ≤ d) (hq : ∑ a, q a = 0) (ℓ : ℕ) :
    cER ℓ (fun c => Sm q ℓ c ^ 2) = chi q * gl d ℓ := by
  have e := cE_lin_sq q hd hq (M := ℓ) (fun i => sg i)
  have e2 : cE ℓ (fun c => ((∑ i : Fin ℓ, sg i * q (c i) : ℝ) : ℂ) ^ 2) =
      (cER ℓ (fun c => (∑ i : Fin ℓ, sg i * q (c i)) ^ 2) : ℂ) := by
    rw [← cE_ofReal]; simp only [Complex.ofReal_pow]
  rw [e2] at e
  have e3 : (chi q : ℂ) * ∑ i : Fin ℓ, ∑ j : Fin ℓ, ((sg i : ℝ) * sg j : ℂ) *
      (-(rr d : ℂ)) ^ ((i : ℕ) - j + ((j : ℕ) - i)) = ((chi q * gl d ℓ : ℝ) : ℂ) := by
    have : ∀ i j : Fin ℓ, ((sg i : ℝ) * sg j : ℂ) * (-(rr d : ℂ)) ^ ((i : ℕ) - j + ((j : ℕ) - i)) =
        ((rr d ^ ((i : ℕ) - j + ((j : ℕ) - i)) : ℝ) : ℂ) := by
      intro i j
      rw [← sg_mul_sg_mul i j (rr d)]
      push_cast; ring
    simp only [this]
    unfold gl
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ i' ∈ range ℓ, rr d ^ (i - i' + (i' - i))) ℓ]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i' => (rr d : ℂ) ^ ((i : ℕ) - i' + (i' - i))) ℓ]
  rw [e3] at e
  exact Complex.ofReal_injective e

theorem cE_Sm (hd : 2 ≤ d) (hq : ∑ a, q a = 0) (ℓ : ℕ) :
    cE ℓ (fun c => (Sm q ℓ c : ℂ)) = 0 := by
  simp only [Sm]
  push_cast
  rw [cE_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [cE_smul]
  have := cE_q q hd hq i
  simp only [qc] at this
  rw [this, mul_zero]

/-- A bound for the charge: `|q a| ≤ Σ_b |q b|`. -/
def qn : ℝ := ∑ a, |q a|

theorem abs_q_le (a : Fin d) : |q a| ≤ qn q :=
  Finset.single_le_sum (f := fun b => |q b|) (fun b _ => abs_nonneg _) (mem_univ a)

theorem qn_nonneg : 0 ≤ qn q := Finset.sum_nonneg fun a _ => abs_nonneg _

theorem abs_Sm_le (ℓ : ℕ) (c : Fin ℓ → Fin d) : |Sm q ℓ c| ≤ ℓ * qn q := by
  unfold Sm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i : Fin ℓ, |sg i * q (c i)| ≤ qn q := fun i => by
    rw [abs_mul, abs_sg, one_mul]; exact abs_q_le q _
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  simp

/-- **The characteristic function of one block**:
`|E e^{iμS_ℓ} - (1 - μ²χg(ℓ)/2)| ≤ (2/9)(|μ| ℓ ‖q‖)³` when `|μ| ℓ ‖q‖ ≤ 1`. -/
theorem norm_block_chf_sub_le (hd : 2 ≤ d) (hq : ∑ a, q a = 0) (ℓ : ℕ) (μ : ℝ)
    (hμ : |μ| * ℓ * qn q ≤ 1) :
    ‖cE ℓ (fun c => Complex.exp (Complex.I * μ * Sm q ℓ c)) -
        (1 - (μ ^ 2 * chi q * gl d ℓ / 2 : ℝ))‖ ≤ 2 / 9 * (|μ| * ℓ * qn q) ^ 3 := by
  have hS2 := cER_Sm_sq q hd hq ℓ
  have hS2c : cE ℓ (fun c => ((Sm q ℓ c : ℂ)) ^ 2) = (chi q * gl d ℓ : ℝ) := by
    rw [← hS2, ← cE_ofReal]; simp only [Complex.ofReal_pow]
  have e : cE ℓ (fun c => Complex.exp (Complex.I * μ * Sm q ℓ c)) -
      (1 - (μ ^ 2 * chi q * gl d ℓ / 2 : ℝ)) = cE ℓ (fun c => Complex.exp (Complex.I * μ * Sm q ℓ c) -
        ∑ m ∈ range 3, (Complex.I * μ * Sm q ℓ c) ^ m / m.factorial) := by
    have e1 : (fun c : Fin ℓ → Fin d => Complex.exp (Complex.I * μ * Sm q ℓ c) -
        ∑ m ∈ range 3, (Complex.I * μ * Sm q ℓ c) ^ m / m.factorial) =
        fun c => Complex.exp (Complex.I * μ * Sm q ℓ c) + ((-1 : ℂ) * 1 +
          ((-(Complex.I * μ)) * (Sm q ℓ c : ℂ) + ((μ ^ 2 / 2 : ℝ) : ℂ) * (Sm q ℓ c : ℂ) ^ 2)) := by
      funext c
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
        Nat.factorial, Nat.cast_one, Nat.succ_eq_add_one, zero_add, div_one]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e1, cE_add, cE_add, cE_smul, cE_one hd, cE_add, cE_smul, cE_smul, cE_Sm q hd hq, hS2c]
    push_cast
    ring
  rw [e]
  refine (norm_cE_le hd ℓ _).trans ?_
  have hb : ∀ c : Fin ℓ → Fin d, ‖Complex.exp (Complex.I * μ * Sm q ℓ c) -
      ∑ m ∈ range 3, (Complex.I * μ * Sm q ℓ c) ^ m / m.factorial‖ ≤ 2 / 9 * (|μ| * ℓ * qn q) ^ 3 := by
    intro c
    have hx : ‖Complex.I * μ * Sm q ℓ c‖ ≤ |μ| * ℓ * qn q := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_Sm_le q ℓ c) (abs_nonneg _)
    refine (Complex.exp_bound (hx.trans hμ) (n := 3) (by norm_num)).trans ?_
    have key : ∀ y : ℝ, 0 ≤ y → y ≤ |μ| * ℓ * qn q →
        y ^ 3 * (((3 : ℕ).succ : ℝ) * (((3 : ℕ).factorial : ℝ) * ((3 : ℕ) : ℝ))⁻¹) ≤
          2 / 9 * (|μ| * ℓ * qn q) ^ 3 := by
      intro y hy hyb
      have : y ^ 3 ≤ (|μ| * ℓ * qn q) ^ 3 := pow_le_pow_left₀ hy hyb 3
      norm_num [Nat.factorial]
      linarith
    exact key _ (norm_nonneg _) hx
  calc cER ℓ (fun c => ‖Complex.exp (Complex.I * μ * Sm q ℓ c) -
        ∑ m ∈ range 3, (Complex.I * μ * Sm q ℓ c) ^ m / m.factorial‖)
      ≤ cER ℓ (fun _ => 2 / 9 * (|μ| * ℓ * qn q) ^ 3 * 1) :=
        cER_mono hd ℓ fun c => by rw [mul_one]; exact hb c
    _ = 2 / 9 * (|μ| * ℓ * qn q) ^ 3 := by rw [cER_smul, cER_one hd, mul_one]

/-! ### Blocks and gaps -/

/-- The positions in the blocks: `i < K p` and `i mod p < ℓ`. -/
def inB (p ℓ K i : ℕ) : Prop := i < K * p ∧ i % p < ℓ

instance (p ℓ K i : ℕ) : Decidable (inB p ℓ K i) := by unfold inB; infer_instance

/-- The block part `S_B` of `S_M`. -/
def SB (p ℓ K M : ℕ) (c : Fin M → Fin d) : ℝ :=
  ∑ i : Fin M, if inB p ℓ K i then sg i * q (c i) else 0

/-- The gap part `S_G` of `S_M`. -/
def SG (p ℓ K M : ℕ) (c : Fin M → Fin d) : ℝ :=
  ∑ i : Fin M, if inB p ℓ K i then 0 else sg i * q (c i)

theorem Sm_eq_SB_add_SG (p ℓ K M : ℕ) (c : Fin M → Fin d) :
    Sm q M c = SB q p ℓ K M c + SG q p ℓ K M c := by
  unfold Sm SB SG
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem sg_add_even {p : ℕ} (hp : Even p) (i : ℕ) : sg (i + p) = sg i := by
  unfold sg
  rw [show i + p + 1 = (i + 1) + p by ring, pow_add, hp.neg_one_pow, mul_one]

/-- The phases of the block letters. -/
def phi (μ : ℝ) : ℕ → Fin d → ℂ := fun i a => Complex.exp (Complex.I * μ * (sg i * q a))

theorem norm_phi (μ : ℝ) (i : ℕ) (a : Fin d) : ‖phi q μ i a‖ = 1 := by
  unfold phi
  rw [show Complex.I * μ * (sg i * q a) = ((μ * (sg i * q a) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem cE_block_eq (hd : 2 ≤ d) {p ℓ g K M : ℕ} (hp : Even p) (hlg : ℓ + g = p)
    (hKM : K * p ≤ M) (μ : ℝ) :
    cE M (fun c => Complex.exp (Complex.I * μ * SB q p ℓ K M c)) =
      avg ((mm ℓ (phi q μ) * Pm ^ g) ^ K *ᵥ fun _ => 1) := by
  set ψ : ℕ → Fin d → ℂ := fun i a => if inB p ℓ K i then phi q μ i a else 1 with hψ
  have e1 : (fun c : Fin M → Fin d => Complex.exp (Complex.I * μ * SB q p ℓ K M c)) =
      fun c => ∏ i : Fin M, ψ i (c i) := by
    funext c
    unfold SB
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hψ, phi]
    split_ifs <;> simp
  rw [e1, cE_prod]
  obtain ⟨ρ, rfl⟩ : ∃ ρ, M = K * p + ρ := ⟨M - K * p, by omega⟩
  set ψP : ℕ → Fin d → ℂ := fun i a => if i % p < ℓ then phi q μ i a else 1 with hψP
  have hper : ∀ i, ψP (i + p) = ψP i := by
    intro i; funext a
    simp only [hψP, Nat.add_mod_right, phi, sg_add_even hp]
  have h1 : mm (K * p) ψ = (mm ℓ (phi q μ) * Pm ^ g) ^ K := by
    rw [mm_congr (ψ := ψP) (fun i hi => by funext a; simp [hψ, hψP, inB, hi]),
      mm_mul_periodic hper, ← hlg, mm_add,
      mm_congr (M := ℓ) (ψ := phi q μ) (fun i hi => by
        funext a; rw [hψP]; dsimp only
        rw [Nat.mod_eq_of_lt (show i < p by omega), if_pos hi]),
      mm_congr (M := g) (ψ := fun _ _ => 1) (fun i hi => by
        funext a; rw [hψP]; dsimp only
        rw [Nat.mod_eq_of_lt (show i + ℓ < p by omega), if_neg (by omega)]), mm_one]
  have h2 : mm ρ (fun i => ψ (i + K * p)) = Pm ^ ρ := by
    rw [← mm_one]
    exact mm_congr fun i hi => by funext a; simp [hψ, inB]
  rw [mm_add, h1, h2, ← Matrix.mulVec_mulVec, Pm_pow_mulVec_one hd]

/-- The number of gap positions: `#{i < M : i ∉ blocks} = K g + (M - K p)`. -/
theorem card_gap {p ℓ g K M : ℕ} (hlg : ℓ + g = p) (hKM : K * p ≤ M) :
    ∑ i : Fin M, (if inB p ℓ K i then (0 : ℝ) else 1) = K * g + (M - K * p : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if inB p ℓ K i then (0 : ℝ) else 1) M]
  obtain ⟨ρ, rfl⟩ : ∃ ρ, M = K * p + ρ := ⟨M - K * p, by omega⟩
  rw [Finset.sum_range_add, show K * p + ρ - K * p = ρ by omega]
  have h2 : ∑ x ∈ range ρ, (if inB p ℓ K (K * p + x) then (0 : ℝ) else 1) = ρ := by
    rw [Finset.sum_congr rfl fun x _ => if_neg (by unfold inB; omega)]
    simp
  have h1 : ∀ K' ≤ K, ∑ x ∈ range (K' * p), (if inB p ℓ K x then (0 : ℝ) else 1) = K' * g := by
    intro K' hK'
    induction K' with
    | zero => simp
    | succ K' ih =>
      rw [show (K' + 1) * p = K' * p + p by ring, Finset.sum_range_add, ih (by omega)]
      have : ∑ x ∈ range p, (if inB p ℓ K (K' * p + x) then (0 : ℝ) else 1) = g := by
        rw [show range p = range (ℓ + g) by rw [hlg], Finset.sum_range_add]
        have a1 : ∑ x ∈ range ℓ, (if inB p ℓ K (K' * p + x) then (0 : ℝ) else 1) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            simp only [Finset.mem_range] at hx
            rw [if_pos]
            refine ⟨by nlinarith, ?_⟩
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            exact hx
        have a2 : ∑ x ∈ range g, (if inB p ℓ K (K' * p + (ℓ + x)) then (0 : ℝ) else 1) = g := by
          rw [Finset.sum_congr rfl fun x hx => if_neg (by
            simp only [Finset.mem_range] at hx
            unfold inB
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            omega)]
          simp
        rw [a1, a2, zero_add]
      rw [this]; push_cast; ring
  rw [h1 K le_rfl, h2]

/-- **The gaps**: `|E e^{iμS_M} - E e^{iμS_B}| ≤ |μ| (χ #G / v)^{1/2}`. -/
theorem norm_cE_sub_block_le (hd : 3 ≤ d) (hq : ∑ a, q a = 0) {p ℓ g K M : ℕ}
    (hlg : ℓ + g = p) (hKM : K * p ≤ M) (μ : ℝ) :
    ‖cE M (fun c => Complex.exp (Complex.I * μ * Sm q M c)) -
        cE M (fun c => Complex.exp (Complex.I * μ * SB q p ℓ K M c))‖ ≤
      |μ| * √(chi q * (K * g + (M - K * p : ℕ)) / vel d) := by
  have hd2 : 2 ≤ d := by omega
  have e : cE M (fun c => Complex.exp (Complex.I * μ * Sm q M c)) -
      cE M (fun c => Complex.exp (Complex.I * μ * SB q p ℓ K M c)) =
      cE M (fun c => Complex.exp (Complex.I * μ * SB q p ℓ K M c) *
        (Complex.exp (Complex.I * ((μ * SG q p ℓ K M c : ℝ) : ℂ)) - 1)) := by
    rw [show (fun c => Complex.exp (Complex.I * μ * SB q p ℓ K M c) *
        (Complex.exp (Complex.I * ((μ * SG q p ℓ K M c : ℝ) : ℂ)) - 1)) =
        fun c => Complex.exp (Complex.I * μ * Sm q M c) +
          (-1 : ℂ) * Complex.exp (Complex.I * μ * SB q p ℓ K M c) by
      funext c
      rw [Sm_eq_SB_add_SG q p ℓ K M c]
      push_cast
      rw [mul_sub, ← Complex.exp_add]
      ring_nf]
    rw [cE_add, cE_smul]; ring
  rw [e]
  refine (norm_cE_le hd2 M _).trans ?_
  have hb : ∀ c : Fin M → Fin d, ‖Complex.exp (Complex.I * μ * SB q p ℓ K M c) *
      (Complex.exp (Complex.I * ((μ * SG q p ℓ K M c : ℝ) : ℂ)) - 1)‖ ≤
        |μ| * |SG q p ℓ K M c| := by
    intro c
    rw [norm_mul, show Complex.I * μ * SB q p ℓ K M c =
      ((μ * SB q p ℓ K M c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul]
  refine (cER_mono hd2 M hb).trans ?_
  rw [cER_smul]
  refine mul_le_mul_of_nonneg_left ((cER_abs_le_sqrt hd2 M _).trans
    (Real.sqrt_le_sqrt ?_)) (abs_nonneg _)
  have h := cER_lin_sq_le q hd hq (fun i : Fin M => if inB p ℓ K i then 0 else sg i)
    (fun i => by split_ifs <;> simp [abs_sg])
  have e2 : (fun c : Fin M → Fin d => SG q p ℓ K M c ^ 2) =
      fun c => (∑ i : Fin M, (if inB p ℓ K i then 0 else sg i) * q (c i)) ^ 2 := by
    funext c; unfold SG
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [e2]
  refine h.trans (le_of_eq ?_)
  congr 2
  rw [← card_gap (p := p) (ℓ := ℓ) (g := g) hlg hKM]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [abs_sg]

section Norms

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

theorem linfty_le {A : Matrix (Fin d) (Fin d) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  rw [linfty_opNorm_def]
  have : (univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ ⟨c, hc⟩ := Finset.sup_le fun i _ => by
    refine NNReal.coe_le_coe.1 ?_
    rw [NNReal.coe_sum]
    simp only [coe_nnnorm]
    exact h i
  exact_mod_cast this

theorem norm_Pm_le (hd : 2 ≤ d) : ‖(Pm : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 :=
  linfty_le zero_le_one fun i => by
    simp only [Pm, of_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tr_nonneg hd _ _)]
    rw [sum_tr hd]

theorem norm_diagonal_le {φ : Fin d → ℂ} (hφ : ∀ a, ‖φ a‖ ≤ 1) : ‖diagonal φ‖ ≤ 1 :=
  linfty_le zero_le_one fun i => by
    rw [Finset.sum_eq_single i (fun j _ h => by rw [diagonal_apply_ne _ (Ne.symm h), norm_zero])
      (fun h => absurd (mem_univ i) h), diagonal_apply_eq]
    exact hφ i

theorem norm_one_le : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one]
  exact norm_diagonal_le fun a => by simp

theorem norm_Pi1_le (hd : 0 < d) : ‖(Pi1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 :=
  linfty_le zero_le_one fun i => by
    simp only [Pi1, of_apply, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_div, norm_one, Complex.norm_natCast]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [mul_one_div_cancel this]

theorem norm_mm_le (hd : 2 ≤ d) {φ : ℕ → Fin d → ℂ} (hφ : ∀ i a, ‖φ i a‖ ≤ 1) (M : ℕ) :
    ‖mm M φ‖ ≤ 1 := by
  induction M generalizing φ with
  | zero => exact norm_one_le
  | succ M ih =>
    rw [mm]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul ((norm_mul_le _ _).trans ?_) (ih fun i a => hφ (i + 1) a)
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact (mul_le_mul (norm_Pm_le hd) (norm_diagonal_le (hφ 0)) (norm_nonneg _)
      zero_le_one).trans (by rw [one_mul])

theorem norm_avg_mulVec_le (hd : 0 < d) (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖avg (X *ᵥ fun _ => 1)‖ ≤ ‖X‖ := by
  have h1 : ‖(fun _ => (1 : ℂ) : Fin d → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => by simp
  have h2 : ∀ a, ‖(X *ᵥ fun _ => (1 : ℂ)) a‖ ≤ ‖X‖ := fun a =>
    (norm_le_pi_norm _ a).trans ((linfty_opNorm_mulVec X _).trans
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (by rw [mul_one])))
  unfold avg
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h2 a) (by positivity)).trans ?_
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rfl

theorem norm_pow_sub_pow_le {C R : Matrix (Fin d) (Fin d) ℂ} (hC : ‖C‖ ≤ 1) (hR : ‖R‖ ≤ 1) :
    ∀ K : ℕ, ‖C ^ K - R ^ K‖ ≤ K * ‖C - R‖ := by
  have hCK : ∀ K : ℕ, ‖C ^ K‖ ≤ 1 := by
    intro K
    induction K with
    | zero => rw [pow_zero]; exact norm_one_le
    | succ K ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans ((mul_le_mul ih hC (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]))
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have e : C ^ (K + 1) - R ^ (K + 1) = C ^ K * (C - R) + (C ^ K - R ^ K) * R := by
      rw [pow_succ, pow_succ, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖C ^ K * (C - R)‖ ≤ ‖C - R‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hCK K) (norm_nonneg _)).trans
        (by rw [one_mul]))
    have h2 : ‖(C ^ K - R ^ K) * R‖ ≤ K * ‖C - R‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul ih hR (norm_nonneg _) (by positivity)).trans
        (by rw [mul_one]))
    push_cast
    linarith

theorem avg_const_mulVec (B : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) :
    avg (B *ᵥ fun _ => c) = c * avg (B *ᵥ fun _ => 1) := by
  simp only [avg, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem avg_pow_Pi1 (hd : 0 < d) (B : Matrix (Fin d) (Fin d) ℂ) (K : ℕ) :
    avg ((B * Pi1) ^ K *ᵥ fun _ => 1) = avg (B *ᵥ fun _ => 1) ^ K := by
  induction K with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, avg, Finset.sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  | succ K ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Pi1_mulVec, avg_const_mulVec,
      ih, pow_succ, mul_comm]

/-- **Decoupling of the blocks**: replacing `P^g` by `Π` after each of `K` blocks changes the
expectation by at most `2 K r^g`. -/
theorem norm_avg_decouple_le (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℂ} (hB : ‖B‖ ≤ 1)
    (g K : ℕ) :
    ‖avg ((B * Pm ^ g) ^ K *ᵥ fun _ => 1) - avg (B *ᵥ fun _ => 1) ^ K‖ ≤ 2 * K * rr d ^ g := by
  have hd0 : 0 < d := by omega
  have hPg : ‖(Pm : Matrix (Fin d) (Fin d) ℂ) ^ g‖ ≤ 1 := by
    rw [← mm_one]; exact norm_mm_le hd (fun _ _ => by simp) g
  have hC : ‖B * Pm ^ g‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul hB hPg (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hR : ‖B * Pi1‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul hB (norm_Pi1_le hd0) (norm_nonneg _)
      zero_le_one).trans (by rw [one_mul]))
  have hCR : ‖B * Pm ^ g - B * Pi1‖ ≤ 2 * rr d ^ g := by
    rw [← Matrix.mul_sub, Pm_pow hd, add_sub_cancel_left, Matrix.mul_smul, norm_smul, norm_pow,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rr_nonneg hd)]
    have h3 : ‖(1 : Matrix (Fin d) (Fin d) ℂ) - Pi1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [norm_one_le (d := d), norm_Pi1_le hd0])
    have h1 : ‖B * (1 - Pi1)‖ ≤ 2 :=
      (norm_mul_le _ _).trans ((mul_le_mul hB h3 (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
    have h2 : 0 ≤ rr d ^ g := pow_nonneg (rr_nonneg hd) g
    nlinarith
  rw [← avg_pow_Pi1 hd0]
  have e : avg ((B * Pm ^ g) ^ K *ᵥ fun _ => 1) - avg ((B * Pi1) ^ K *ᵥ fun _ => 1) =
      avg (((B * Pm ^ g) ^ K - (B * Pi1) ^ K) *ᵥ fun _ => 1) := by
    simp only [avg, Matrix.sub_mulVec, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
  rw [e]
  refine (norm_avg_mulVec_le hd0 _).trans ((norm_pow_sub_pow_le hC hR K).trans ?_)
  have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

theorem norm_avg_decouple_mm_le (hd : 2 ≤ d) (μ : ℝ) (ℓ g K : ℕ) :
    ‖avg ((mm ℓ (phi q μ) * Pm ^ g) ^ K *ᵥ fun _ => 1) - avg (mm ℓ (phi q μ) *ᵥ fun _ => 1) ^ K‖ ≤
      2 * K * rr d ^ g :=
  norm_avg_decouple_le hd (norm_mm_le hd (fun i a => (norm_phi q μ i a).le) ℓ) g K

end Norms

/-! ### Assembly -/

theorem cE_exp_Sm (M : ℕ) (μ : ℝ) :
    cE M (fun c => Complex.exp (Complex.I * μ * Sm q M c)) = avg (mm M (phi q μ) *ᵥ fun _ => 1) := by
  rw [← cE_prod]
  congr 1
  funext c
  unfold Sm phi
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]

theorem norm_pow_sub_pow_le' {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ K : ℕ, ‖a ^ K - b ^ K‖ ≤ K * ‖a - b‖ := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have e : a ^ (K + 1) - b ^ (K + 1) = a ^ K * (a - b) + (a ^ K - b ^ K) * b := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖a‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
    have h2 := norm_nonneg (a - b)
    have h3 := norm_nonneg b
    push_cast
    nlinarith [mul_le_mul h1 (le_refl ‖a - b‖) h2 zero_le_one,
      mul_le_mul ih hb h3 (by positivity)]

/-- **The error at given block parameters.** -/
theorem norm_chf_sub_le (hd : 3 ≤ d) (hq : ∑ a, q a = 0) {ℓ g K M : ℕ} (hp : Even (ℓ + g))
    (hKM : K * (ℓ + g) ≤ M) (μ : ℝ) (hμ : |μ| * ℓ * qn q ≤ 1)
    (hx : μ ^ 2 * chi q * gl d ℓ / 2 ≤ 1) :
    ‖cE M (fun c => Complex.exp (Complex.I * μ * Sm q M c)) -
        (Real.exp (-(K * (μ ^ 2 * chi q * gl d ℓ / 2))) : ℂ)‖ ≤
      |μ| * √(chi q * (K * g + (M - K * (ℓ + g) : ℕ)) / vel d) + 2 * K * rr d ^ g +
        K * (2 / 9 * (|μ| * ℓ * qn q) ^ 3 + (μ ^ 2 * chi q * gl d ℓ / 2) ^ 2) := by
  have hd2 : 2 ≤ d := by omega
  set x := μ ^ 2 * chi q * gl d ℓ / 2 with hxdef
  have hx0 : 0 ≤ x := by
    have : 0 ≤ gl d ℓ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      pow_nonneg (rr_nonneg hd2) _
    have := chi_nonneg q
    positivity
  set a := cE ℓ (fun c => Complex.exp (Complex.I * μ * Sm q ℓ c)) with ha
  have T1 := norm_cE_sub_block_le q hd hq (p := ℓ + g) (ℓ := ℓ) (g := g) rfl hKM μ
  have T2 := norm_avg_decouple_mm_le q hd2 μ ℓ g K
  rw [← cE_block_eq q hd2 hp rfl hKM μ, ← cE_exp_Sm, ← ha] at T2
  have ha1 : ‖a‖ ≤ 1 := by
    refine (norm_cE_le hd2 ℓ _).trans (le_of_eq ?_)
    have : (fun c : Fin ℓ → Fin d => ‖Complex.exp (Complex.I * μ * Sm q ℓ c)‖) = fun _ => 1 := by
      funext c
      rw [show Complex.I * μ * Sm q ℓ c = ((μ * Sm q ℓ c : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, cER_one hd2]
  have hb1 : ‖(Real.exp (-x) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  have T3 := norm_pow_sub_pow_le' ha1 hb1 K
  have T4 : ‖a - (Real.exp (-x) : ℂ)‖ ≤ 2 / 9 * (|μ| * ℓ * qn q) ^ 3 + x ^ 2 := by
    have h1 := norm_block_chf_sub_le q hd2 hq ℓ μ hμ
    rw [← hxdef, ← ha] at h1
    have h2 : |Real.exp (-x) - 1 - (-x)| ≤ (-x) ^ 2 :=
      Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg, abs_of_nonneg hx0]; exact hx)
    have e : a - (Real.exp (-x) : ℂ) = (a - (1 - (x : ℂ))) - ((Real.exp (-x) - 1 - (-x) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, neg_sq] at *
    push_cast at h1
    linarith
  have e5 : ((Real.exp (-(K * x)) : ℝ) : ℂ) = (Real.exp (-x) : ℂ) ^ K := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 1; ring
  rw [e5]
  have e6 : cE M (fun c => Complex.exp (Complex.I * μ * Sm q M c)) - (Real.exp (-x) : ℂ) ^ K =
      (cE M (fun c => Complex.exp (Complex.I * μ * Sm q M c)) -
        cE M (fun c => Complex.exp (Complex.I * μ * SB q (ℓ + g) ℓ K M c))) +
      (cE M (fun c => Complex.exp (Complex.I * μ * SB q (ℓ + g) ℓ K M c)) - a ^ K) +
      (a ^ K - (Real.exp (-x) : ℂ) ^ K) := by ring
  rw [e6]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add T1 T2)) ?_)
  refine T3.trans ?_
  exact mul_le_mul_of_nonneg_left T4 (Nat.cast_nonneg K)

omit q in
theorem gl_nonneg (hd : 2 ≤ d) (ℓ : ℕ) : 0 ≤ gl d ℓ :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg (rr_nonneg hd) _

omit q in
theorem gl_le (hd : 3 ≤ d) (ℓ : ℕ) : gl d ℓ ≤ ℓ / vel d := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hr1 : rr d < 1 := lt_of_le_of_lt (rr_le_half hd) (by norm_num)
  have := Kpz.Singlet.sum_pow_dist_le hr0 hr1 ℓ
  rw [one_add_rr_div hd] at this
  unfold gl; rw [div_eq_mul_one_div]; exact this

omit q in
theorem gl_eq {r : ℝ} (hr1 : r < 1) (ℓ : ℕ) :
    ∑ i ∈ range ℓ, ∑ i' ∈ range ℓ, r ^ (i - i' + (i' - i)) =
      ℓ * ((1 + r) / (1 - r)) - 2 * r * (1 - r ^ ℓ) / (1 - r) ^ 2 := by
  have h1 : (1 : ℝ) - r ≠ 0 := by linarith
  have h2 : r - 1 ≠ 0 := by linarith
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_pow_dist_succ, ih, geom_sum_Ico hr1.ne (show 1 ≤ ℓ + 1 by omega)]
    push_cast
    field_simp
    ring

omit q in
theorem gl_ge (hd : 3 ≤ d) (ℓ : ℕ) : ℓ / vel d - 4 ≤ gl d ℓ := by
  have hr0 := rr_nonneg (show 2 ≤ d by omega)
  have hrh := rr_le_half hd
  have hr1 : rr d < 1 := lt_of_le_of_lt hrh (by norm_num)
  unfold gl
  rw [gl_eq hr1, one_add_rr_div hd, ← div_eq_mul_one_div]
  have h1 : 0 ≤ rr d ^ ℓ := pow_nonneg hr0 ℓ
  have h2 : rr d ^ ℓ ≤ 1 := pow_le_one₀ hr0 hr1.le
  have h3 : 2 * rr d * (1 - rr d ^ ℓ) / (1 - rr d) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  linarith

/-- The 16th root (rounded down). -/
def r16 (M : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt M)))

theorem r16_spec (M : ℕ) : r16 M ^ 16 ≤ M ∧ M < (r16 M + 1) ^ 16 := by
  unfold r16
  set s1 := Nat.sqrt M
  set s2 := Nat.sqrt s1
  set s3 := Nat.sqrt s2
  set m := Nat.sqrt s3
  have a1 := Nat.sqrt_le' M
  have a2 := Nat.sqrt_le' s1
  have a3 := Nat.sqrt_le' s2
  have a4 := Nat.sqrt_le' s3
  have b1 := Nat.lt_succ_sqrt' M
  have b2 := Nat.lt_succ_sqrt' s1
  have b3 := Nat.lt_succ_sqrt' s2
  have b4 := Nat.lt_succ_sqrt' s3
  refine ⟨?_, ?_⟩
  · have c1 : m ^ 4 ≤ s3 ^ 2 := by
      rw [show m ^ 4 = (m ^ 2) ^ 2 by ring]; exact Nat.pow_le_pow_left a4 2
    have c2 : m ^ 8 ≤ s2 ^ 2 := by
      rw [show m ^ 8 = (m ^ 4) ^ 2 by ring]; exact Nat.pow_le_pow_left (c1.trans a3) 2
    have c3 : m ^ 16 ≤ s1 ^ 2 := by
      rw [show m ^ 16 = (m ^ 8) ^ 2 by ring]; exact Nat.pow_le_pow_left (c2.trans a2) 2
    exact c3.trans a1
  · have c1 : s2 < (m + 1) ^ 4 := by
      refine lt_of_lt_of_le b3 ?_
      rw [show (m + 1) ^ 4 = ((m + 1) ^ 2) ^ 2 by ring]
      exact Nat.pow_le_pow_left (by simpa using b4) 2
    have c2 : s1 < (m + 1) ^ 8 := by
      refine lt_of_lt_of_le b2 ?_
      rw [show (m + 1) ^ 8 = ((m + 1) ^ 4) ^ 2 by ring]
      exact Nat.pow_le_pow_left (by simpa using c1) 2
    refine lt_of_lt_of_le b1 ?_
    rw [show (m + 1) ^ 16 = ((m + 1) ^ 8) ^ 2 by ring]
    exact Nat.pow_le_pow_left (by simpa using c2) 2

theorem abs_exp_neg_sub_exp_neg_le {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    |Real.exp (-u) - Real.exp (-w)| ≤ |u - w| := by
  wlog h : u ≤ w generalizing u w
  · rw [abs_sub_comm, abs_sub_comm u]; exact this hw hu (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), abs_of_nonpos (by linarith)]
  have e : Real.exp (-w) = Real.exp (-u) * Real.exp (-(w - u)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have h1 := Real.add_one_le_exp (-(w - u))
  have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := Real.exp_pos (-u)
  nlinarith

theorem vel_pos (hd : 3 ≤ d) : 0 < vel d := by
  unfold vel
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem vel_le_one : vel d ≤ 1 := by
  unfold vel
  have : (0 : ℝ) ≤ 2 / d := by positivity
  linarith

/-- The error bound along the choice `m = ⌊M^{1/16}⌋`, `ℓ = 2m²`, `g = 2m`. -/
theorem chf_err_le (hd : 3 ≤ d) (hq : ∑ a, q a = 0) (hχ : 0 < chi q) (t : ℝ) (M : ℕ)
    (hm1 : 1 ≤ r16 M)
    (hcond : 2 * (|t| * √(vel d / chi q)) * qn q + t ^ 2 ≤ r16 M) :
    ‖cE M (fun c => Complex.exp (Complex.I * ((t / √(chi q * M / vel d) : ℝ) : ℂ) * Sm q M c)) -
        ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      |t| * √(5 / r16 M) + 2 * ((r16 M : ℝ) + 1) ^ 16 / 4 ^ (r16 M) +
        (8 / 9 * (|t| * √(vel d / chi q) * qn q) ^ 3 + t ^ 4 / 2 + 3 * t ^ 2) / r16 M := by
  have hd2 : 2 ≤ d := by omega
  set m := r16 M with hmdef
  obtain ⟨hM16, hMlt⟩ := r16_spec M
  rw [← hmdef] at hM16 hMlt
  set v := vel d with hvdef
  set χ := chi q with hχdef
  set Q := qn q with hQdef
  set a := |t| * √(v / χ) with hadef
  have hv : 0 < v := vel_pos hd
  have hv1 : v ≤ 1 := vel_le_one
  have hQ : 0 ≤ Q := qn_nonneg q
  have ha : 0 ≤ a := by positivity
  have hr0 := rr_nonneg hd2
  have hrh := rr_le_half hd
  set ℓ := 2 * m ^ 2 with hℓ
  set g := 2 * m with hg
  set p := ℓ + g with hp
  have hp0 : 0 < p := by omega
  set K := M / p with hK
  have hKp : K * p ≤ M := Nat.div_mul_le_self M p
  have hMK : M < p * (K + 1) := Nat.lt_mul_div_succ M hp0
  have hpe : Even p := ⟨m ^ 2 + m, by omega⟩
  -- real versions
  have mr1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have Mr16 : (m : ℝ) ^ 16 ≤ M := by exact_mod_cast hM16
  have MrLt : (M : ℝ) < ((m : ℝ) + 1) ^ 16 := by exact_mod_cast hMlt
  have Mpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) Mr16
  have sqM : (m : ℝ) ^ 8 ≤ √(M : ℝ) := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact Mr16)
  have ℓr : (ℓ : ℝ) = 2 * (m : ℝ) ^ 2 := by rw [hℓ]; push_cast; ring
  have gr : (g : ℝ) = 2 * (m : ℝ) := by rw [hg]; push_cast; ring
  have pr : (p : ℝ) = 2 * (m : ℝ) ^ 2 + 2 * m := by
    have : (p : ℝ) = (ℓ : ℝ) + g := by rw [hp]; push_cast; ring
    rw [this, ℓr, gr]
  have Kpr : (K : ℝ) * p ≤ M := by exact_mod_cast hKp
  have MKr : (M : ℝ) < p * ((K : ℝ) + 1) := by exact_mod_cast hMK
  have ppos : (0 : ℝ) < p := by rw [pr]; positivity
  -- μ
  set μ := t / √(χ * M / v) with hμdef
  have hμabs : |μ| = a / √(M : ℝ) := by
    rw [hμdef, hadef, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div' _ hv.le,
      Real.sqrt_div' _ hχ.le, Real.sqrt_mul hχ.le]
    field_simp
  have hμsq : μ ^ 2 = t ^ 2 * v / (χ * M) := by
    rw [hμdef, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  -- conditions
  have hc1 : |μ| * ℓ * Q ≤ 1 := by
    rw [hμabs, ℓr]
    have h1 : a / √(M : ℝ) * (2 * (m : ℝ) ^ 2) * Q ≤ 2 * a * Q / m := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (m : ℝ) ^ 2 * m ≤ √(M : ℝ) := by
        have : (m : ℝ) ^ 2 * m ≤ (m : ℝ) ^ 8 := by
          rw [← pow_succ]; exact pow_le_pow_right₀ mr1 (by norm_num)
        linarith
      have h0 : 0 ≤ a * Q := mul_nonneg ha hQ
      have h3 := mul_le_mul_of_nonneg_left this h0
      have h4 : a * (2 * (m : ℝ) ^ 2) * Q * m = 2 * (a * Q * ((m : ℝ) ^ 2 * m)) := by ring
      rw [h4]
      have h5 : 2 * a * Q * √(M : ℝ) = 2 * (a * Q * √(M : ℝ)) := by ring
      rw [h5]
      linarith
    refine h1.trans ?_
    rw [div_le_one (by positivity)]
    linarith [sq_nonneg t]
  have hgl := gl_le hd ℓ
  have hgl0 := gl_nonneg hd2 ℓ
  set x := μ ^ 2 * χ * gl d ℓ / 2 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ t ^ 2 * ℓ / (2 * M) := by
    rw [hxdef, hμsq]
    have : t ^ 2 * v / (χ * M) * χ * gl d ℓ / 2 = t ^ 2 * (v * gl d ℓ) / (2 * M) := by
      field_simp
    rw [this]
    have h2 : v * gl d ℓ ≤ ℓ := by
      have := mul_le_mul_of_nonneg_left hgl hv.le
      rwa [mul_div_cancel₀ _ hv.ne'] at this
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg t)) (by positivity)
  have hℓM : (ℓ : ℝ) / M ≤ 2 / m := by
    rw [ℓr, div_le_div_iff₀ Mpos (by positivity)]
    have : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 16 := pow_le_pow_right₀ mr1 (by norm_num)
    have e : 2 * (m : ℝ) ^ 2 * m = 2 * (m : ℝ) ^ 3 := by ring
    rw [e]
    linarith
  have hc2 : x ≤ 1 := by
    refine hxle.trans ?_
    have h1 : t ^ 2 * ℓ / (2 * M) = t ^ 2 / 2 * (ℓ / M) := by field_simp
    rw [h1]
    have h2 : t ^ 2 / 2 * (ℓ / M) ≤ t ^ 2 / 2 * (2 / m) :=
      mul_le_mul_of_nonneg_left hℓM (by positivity)
    refine h2.trans ?_
    rw [show t ^ 2 / 2 * (2 / (m : ℝ)) = t ^ 2 / m by ring, div_le_one (by positivity)]
    linarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ha) hQ]
  have main := norm_chf_sub_le q hd hq (ℓ := ℓ) (g := g) (K := K) (M := M) hpe hKp μ hc1 hc2
  rw [← hp, ← hχdef, ← hvdef, ← hQdef, ← hxdef] at main
  set ρ : ℕ := M - K * p with hρ
  have ρr : (ρ : ℝ) = M - K * p := by rw [hρ, Nat.cast_sub hKp]; push_cast; ring
  have ρlt : (ρ : ℝ) < p := by
    have e : (p : ℝ) * (K + 1) = K * p + p := by ring
    rw [ρr]; rw [e] at MKr; linarith
  have h1g : (g : ℝ) * m ≤ p := by
    rw [gr, pr]
    have e : 2 * (m : ℝ) * m = 2 * (m : ℝ) ^ 2 := by ring
    rw [e]; linarith
  have hpm : (p : ℝ) * m ≤ 4 * M := by
    have : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 16 := pow_le_pow_right₀ mr1 (by norm_num)
    have e : (p : ℝ) * m = 2 * (m : ℝ) ^ 3 + 2 * (m : ℝ) ^ 2 := by rw [pr]; ring
    have : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ mr1 (by norm_num)
    linarith
  have hρm : (ρ : ℝ) * m ≤ p * m := mul_le_mul_of_nonneg_right ρlt.le (by positivity)
  -- the gap term
  have hX : ((K : ℝ) * g + ρ) * m ≤ 5 * M := by
    have h3 : (K : ℝ) * g * m ≤ K * p := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1g (Nat.cast_nonneg K)
    have e : ((K : ℝ) * g + ρ) * m = K * g * m + ρ * m := by ring
    rw [e]; linarith
  have hG : |μ| * √(χ * (K * g + ρ) / v) ≤ |t| * √(5 / m) := by
    have e1 : |μ| * √(χ * (K * g + ρ) / v) = √(t ^ 2 * ((K * g + ρ) / M)) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), hμsq]
      congr 1
      field_simp
    rw [e1, ← Real.sqrt_sq_eq_abs t, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    rw [div_le_div_iff₀ Mpos (by positivity)]
    linarith
  -- the decoupling term
  have hD : 2 * (K : ℝ) * rr d ^ g ≤ 2 * ((m : ℝ) + 1) ^ 16 / 4 ^ m := by
    have hKM : (K : ℝ) ≤ ((m : ℝ) + 1) ^ 16 := by
      have : (K : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M p
      linarith
    have hrg : rr d ^ g ≤ 1 / 4 ^ m := by
      calc rr d ^ g ≤ (1 / 2 : ℝ) ^ g := pow_le_pow_left₀ hr0 hrh g
        _ = 1 / 4 ^ m := by rw [hg, pow_mul]; norm_num [div_pow]
    calc 2 * (K : ℝ) * rr d ^ g ≤ 2 * ((m : ℝ) + 1) ^ 16 * (1 / 4 ^ m) := by
          apply mul_le_mul (by linarith) hrg (pow_nonneg hr0 _) (by positivity)
      _ = _ := by ring
  -- the cubic and quadratic terms
  set s := √(M : ℝ) with hs
  have spos : 0 < s := Real.sqrt_pos.2 Mpos
  have ss : s ^ 2 = M := Real.sq_sqrt Mpos.le
  have hlp : (ℓ : ℝ) ≤ p := by rw [ℓr, pr]; linarith
  have Kl : (K : ℝ) * ℓ ≤ M :=
    (mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg K)).trans Kpr
  have hu : |μ| * ℓ * Q = (a * Q) * ℓ / s := by rw [hμabs]; ring
  have hC : (K : ℝ) * (2 / 9 * (|μ| * ℓ * Q) ^ 3) ≤ 8 / 9 * (a * Q) ^ 3 / m := by
    rw [hu]
    have key : (K : ℝ) * ℓ ^ 3 * m ≤ 4 * s ^ 3 := by
      have m5 : (m : ℝ) ^ 5 ≤ s := by
        have : (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ mr1 (by norm_num)
        linarith
      have e : (K : ℝ) * ℓ ^ 3 * m = (K * ℓ) * (4 * (m : ℝ) ^ 5) := by rw [ℓr]; ring
      rw [e]
      calc (K : ℝ) * ℓ * (4 * (m : ℝ) ^ 5) ≤ s ^ 2 * (4 * s) := by
            apply mul_le_mul (by rw [ss]; exact Kl) (by linarith) (by positivity) (by positivity)
        _ = 4 * s ^ 3 := by ring
    have hw0 : 0 ≤ a * Q := mul_nonneg ha hQ
    have e2 : (K : ℝ) * (2 / 9 * (a * Q * ℓ / s) ^ 3) =
        2 / 9 * (a * Q) ^ 3 * (K * ℓ ^ 3 * m) / (s ^ 3 * m) := by
      field_simp
    rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 / 9 * (a * Q) ^ 3 by positivity)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ m by positivity)
    linarith
  have h3 : (K : ℝ) * ℓ / M ≤ 1 := by rw [div_le_one Mpos]; exact Kl
  have hQd : (K : ℝ) * x ^ 2 ≤ t ^ 4 / 2 / m := by
    have h1 : x ^ 2 ≤ (t ^ 2 * ℓ / (2 * M)) ^ 2 := pow_le_pow_left₀ hx0 hxle 2
    have h2 : (K : ℝ) * (t ^ 2 * ℓ / (2 * M)) ^ 2 = t ^ 4 / 4 * (K * ℓ / M) * (ℓ / M) := by
      field_simp; ring
    calc (K : ℝ) * x ^ 2 ≤ K * (t ^ 2 * ℓ / (2 * M)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
      _ = t ^ 4 / 4 * (K * ℓ / M) * (ℓ / M) := h2
      _ ≤ t ^ 4 / 4 * 1 * (2 / m) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hℓM (by positivity)
            (by positivity)
      _ = t ^ 4 / 2 / m := by ring
  -- the exponent
  have hE : |K * x - t ^ 2 / 2| ≤ 3 * t ^ 2 / m := by
    have hx_eq : x = t ^ 2 * (v * gl d ℓ) / (2 * M) := by rw [hxdef, hμsq]; field_simp
    have hup : (K : ℝ) * x ≤ t ^ 2 / 2 := by
      calc (K : ℝ) * x ≤ K * (t ^ 2 * ℓ / (2 * M)) :=
            mul_le_mul_of_nonneg_left hxle (Nat.cast_nonneg K)
        _ = t ^ 2 / 2 * (K * ℓ / M) := by field_simp
        _ ≤ t ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = t ^ 2 / 2 := mul_one _
    have hvg : (ℓ : ℝ) - 4 ≤ v * gl d ℓ := by
      have := gl_ge hd ℓ
      have h' := mul_le_mul_of_nonneg_left this hv.le
      rw [mul_sub, mul_div_cancel₀ _ hv.ne'] at h'
      linarith
    have hKx : t ^ 2 * (K * (ℓ - 4)) / (2 * M) ≤ K * x := by
      rw [hx_eq, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      have := mul_le_mul_of_nonneg_left hvg (show (0 : ℝ) ≤ t ^ 2 * K by positivity)
      linarith
    have hlin : ((M : ℝ) - K * ℓ + 4 * K) * m ≤ 6 * M := by
      have e : ((M : ℝ) - K * ℓ + 4 * K) * m = ρ * m + K * ((g + 4) * m) := by
        have : (p : ℝ) = ℓ + g := by rw [hp]; push_cast; ring
        rw [ρr, this]; ring
      have h5 : ((g : ℝ) + 4) * m ≤ 2 * p := by
        rw [gr, pr]
        have e : (2 * (m : ℝ) + 4) * m = 2 * (m : ℝ) ^ 2 + 4 * m := by ring
        rw [e]; linarith [sq_nonneg (m : ℝ)]
      have h6 : (K : ℝ) * ((g + 4) * m) ≤ K * (2 * p) :=
        mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg K)
      rw [e]; linarith
    have hlow : t ^ 2 / 2 - K * x ≤ 3 * t ^ 2 / m := by
      have e3 : t ^ 2 / 2 - t ^ 2 * (K * (ℓ - 4)) / (2 * M) =
          t ^ 2 * (((M : ℝ) - K * ℓ + 4 * K) * m) / (2 * M * m) := by field_simp; ring
      have e4 : 3 * t ^ 2 / m = t ^ 2 * (6 * M) / (2 * M * m) := by field_simp; ring
      calc t ^ 2 / 2 - K * x ≤ t ^ 2 / 2 - t ^ 2 * (K * (ℓ - 4)) / (2 * M) := by linarith
        _ = _ := e3
        _ ≤ t ^ 2 * (6 * M) / (2 * M * m) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (sq_nonneg t))
              (by positivity)
        _ = 3 * t ^ 2 / m := e4.symm
    rw [abs_le]
    have : 0 ≤ 3 * t ^ 2 / m := by positivity
    constructor <;> linarith
  have hexp : ‖((Real.exp (-(K * x)) : ℝ) : ℂ) - ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      3 * t ^ 2 / m := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_exp_neg_sub_exp_neg_le (mul_nonneg (Nat.cast_nonneg K) hx0)
      (by positivity)).trans hE
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((Real.exp (-(K * x)) : ℝ) : ℂ)) _).trans ?_
  refine (add_le_add main hexp).trans ?_
  have e5 : (8 / 9 * (a * Q) ^ 3 + t ^ 4 / 2 + 3 * t ^ 2) / m =
      8 / 9 * (a * Q) ^ 3 / m + t ^ 4 / 2 / m + 3 * t ^ 2 / m := by ring
  have e6 : (K : ℝ) * (2 / 9 * (|μ| * ℓ * Q) ^ 3 + x ^ 2) =
      K * (2 / 9 * (|μ| * ℓ * Q) ^ 3) + K * x ^ 2 := by ring
  rw [e5, e6]
  linarith

theorem tendsto_r16 : Tendsto r16 atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 16, fun M hM => ?_⟩
  by_contra h
  replace h : r16 M < b := lt_of_not_ge h
  have h1 := (r16_spec M).2
  have h2 : (r16 M + 1) ^ 16 ≤ b ^ 16 := Nat.pow_le_pow_left h 16
  exact absurd (lt_of_lt_of_le h1 (h2.trans hM)) (lt_irrefl M)

/-- The error bound of `chf_err_le` tends to zero. -/
theorem tendsto_chf_err (a C : ℝ) :
    Tendsto (fun m : ℕ => a * √(5 / m) + 2 * ((m : ℝ) + 1) ^ 16 / 4 ^ m + C / m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => a * √(5 / m)) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ => √(5 / (m : ℝ))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ))
      rwa [Real.sqrt_zero] at this
    have := this.const_mul a
    rwa [mul_zero] at this
  have h2 : Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1) ^ 16 / 4 ^ m) atTop (𝓝 0) := by
    have := ((tendsto_pow_const_div_const_pow_of_one_lt 16 (show (1 : ℝ) < 4 by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul 8
    simp only [mul_zero] at this
    refine this.congr fun m => ?_
    rw [Function.comp_apply]
    push_cast
    rw [pow_succ (4 : ℝ) m]
    field_simp
    ring
  have h3 : Tendsto (fun m : ℕ => C / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have := (h1.add h2).add h3
  rw [add_zero, add_zero] at this
  exact this

/-- **lem:markov-clt**, characteristic functions: `E exp(i t S_M / √(χ M / v)) → e^{-t²/2}`. -/
theorem tendsto_chf (hd : 3 ≤ d) (hq : ∑ a, q a = 0) (hχ : 0 < chi q) (t : ℝ) :
    Tendsto (fun M : ℕ => cE M (fun c =>
        Complex.exp (Complex.I * ((t / √(chi q * M / vel d) : ℝ) : ℂ) * Sm q M c)))
      atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
  set A := |t| * √(vel d / chi q) * qn q with hA
  set C := 8 / 9 * A ^ 3 + t ^ 4 / 2 + 3 * t ^ 2 with hC
  have hE0 := tendsto_chf_err |t| C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun M => norm_nonneg _) ?_ (hE0.comp tendsto_r16)
  have hev := tendsto_r16.eventually (eventually_ge_atTop (max 1 ⌈2 * A + t ^ 2⌉₊))
  filter_upwards [hev] with M hM
  have hm1 : 1 ≤ r16 M := le_trans (le_max_left _ _) hM
  have hcond : 2 * (|t| * √(vel d / chi q)) * qn q + t ^ 2 ≤ r16 M := by
    have : ⌈2 * A + t ^ 2⌉₊ ≤ r16 M := le_trans (le_max_right _ _) hM
    have h' := (Nat.le_ceil (2 * A + t ^ 2)).trans (Nat.cast_le.2 this)
    rw [hA] at h'
    linarith
  exact chf_err_le q hd hq hχ t M hm1 hcond

section Law
open MeasureTheory ProbabilityTheory

/-- The stationary chain of length `M`, together with the hidden uniform colour before it. -/
def chainPMF (hd : 2 ≤ d) (M : ℕ) : PMF (Fin d × (Fin M → Fin d)) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (cw M x.1 x.2 / d)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ => div_nonneg (cw_nonneg hd _ _ _) (Nat.cast_nonneg d)), ← ENNReal.ofReal_one]
    congr 1
    have := cER_one (d := d) hd M
    unfold cER at this
    simp only [mul_one] at this
    rw [Fintype.sum_prod_type, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring)

/-- The law of `S_M / √(χ M / v)` under the stationary chain. -/
def lawS (hd : 2 ≤ d) (M : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(chainPMF hd M).toMeasure.map (fun x => Sm q M x.2 / √(chi q * M / vel d)), inferInstance⟩

theorem charFun_lawS (hd : 2 ≤ d) (M : ℕ) (t : ℝ) :
    charFun (lawS q hd M : Measure ℝ) t =
      cE M (fun c => Complex.exp (Complex.I * ((t / √(chi q * M / vel d) : ℝ) : ℂ) * Sm q M c)) := by
  rw [lawS, ProbabilityMeasure.coe_mk, charFun_apply_real,
    integral_map (measurable_of_finite _).aemeasurable (by fun_prop),
    PMF.integral_eq_sum, Fintype.sum_prod_type]
  unfold cE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [chainPMF, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg (cw_nonneg hd _ _ _) (Nat.cast_nonneg d)),
    Complex.real_smul]
  have e : (t : ℂ) * ((Sm q M c / √(chi q * M / vel d) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((t / √(chi q * M / vel d) : ℝ) : ℂ) * (Sm q M c : ℂ) := by
    push_cast; ring
  rw [e]
  push_cast
  ring

/-- **lem:markov-clt**: `S_M / √(χ M / v)` converges in distribution to `N(0,1)`. -/
theorem tendsto_lawS (hd : 3 ≤ d) (hq : ∑ a, q a = 0) (hχ : 0 < chi q) :
    Tendsto (lawS q (by omega)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  rw [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  simp_rw [charFun_lawS]
  convert tendsto_chf q hd hq hχ t using 2
  push_cast
  ring_nf

end Law

end Kpz.Singlet.Colour
