import Kpz.LaxFamily.WedgePartOne
import Kpz.Setting.Shift
import Kpz.Transport.Equilibrium
import Kpz.Transport.Limsup
import Kpz.Experiment.BondTransferLaw
import Kpz.Experiment.TransferMoments
import Kpz.Experiment.WallStrength

/-!
# lem:wedge-dual: the case `a = d - 1`

For `V = ∧^{d-1}ℂ^d` every basis vector is `e_{[d]∖{i}}` for a unique `i` (`wIdx_compl`). In this
basis `X_VV = P + (d - 2)` (`wedgeXX_dual`: the diagonal entries are `|I ∩ J|`, and `e^∧_pq ⊗ e^∧_qp`
with `p ≠ q` maps `e_I ⊗ e_J` to `±e_J ⊗ e_I`, the two signs being equal), so the bond of
eq:wedge-bond is `h^{(d-1)} = P - 1` (`wedgeBond_dual`). The chain with sites `∧^{d-1}ℂ^d` is
therefore the permutation chain with its bond shifted by `-1`: it has the same dynamics, the same
normalized current `𝗑`, correlations `c_t(x)` and measures `I_k`, `S_k` for every charge
(`wedge_dual`, from `Kpz.Setting.Bond.U_eq_of_shift` and its companions). In finite volume the
interval Hamiltonians differ by a real scalar, so the interval dynamics, the transferred charges
and the law of the measured transfer agree as well (`Kpz.Setting.Bond.UΛ_eq_of_shift`,
`Kpz.Experiment.bondTransferLaw_eq_of_shift`). The results proved for the permutation chain hold
for the chain with the charge `π_V(y)`: the transport exponents, the infinite diffusion constant,
cor:current-zero, the measured transfer and thm:wall (ii) are written out
(`wedge_dual_transport_exponents`, `wedge_dual_superlinear`, `wedge_dual_current_zero`,
`wedge_dual_transfer_law`, `wedge_dual_wall_strength`).

The unitary of the lemma: `U e_{[d]∖{i}} = (-1)^i e_i` satisfies `U π_V(Y) U^* = Tr Y - Yᵀ` for
`Y ∈ 𝔤𝔩(d)` and `U (∧^{d-1} g) U^* = adj(g)ᵀ` for `g ∈ M_d(ℂ)` (`wedge_dual_unitary`; the sign of
`e^∧_ji e_{[d]∖{i}} = ±e_{[d]∖{j}}` is `-(-1)^{i+j}`, `sign_dual`; the entries of `∧^{d-1} g`
(`wedgeGrp`) are cofactors, `wedgeGrp_dual_apply`). Hence `U (∧^{d-1} g) U^* = ḡ` for
`g ∈ SU(d)` (`wedge_dual_SU`) and `U π_V(y) U^* = -ȳ`. The automorphism `γ` acting as `Ad U` on
every site preserves the inner product, the local algebras and the translations, maps the bond to
itself and commutes with the dynamics, and maps the charge `π_V(y)` and its current to the colour
charge `-ȳ` and its current; for the group `Γ` of the setting, `U π_V(γ) U^* = \overline{π_D(γ)}`
(`wedge_dual_gauge`, `grp_conj_bar`). With the `U(d)` invariance of the permutation chain, the
chain with charge `π_V(y)` has the `χ`, `I_k`, `S_k` and `c_t` of the permutation chain with the
colour charge `-ȳ` (`wedge_dual_colour`).
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Real
open scoped Kronecker Topology InnerProductSpace BoundedContinuousFunction

namespace Kpz.LaxFamily

open Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound

/-! ### The bond for `a = d - 1` -/

section Bond

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

/-- For `a + 1 = d` every `e_I` is `e_{[d]∖{i}}`. -/
lemma wIdx_compl (had : a + 1 = d) (x : Fin n) : ∃ i : Fin d, ∀ k, k ∈ (w x).1 ↔ k ≠ i := by
  have hc : ((w x).1)ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, (w x).2]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  refine ⟨i, fun k => ?_⟩
  have e : k ∈ ((w x).1)ᶜ ↔ k = i := by rw [hi, Finset.mem_singleton]
  rw [Finset.mem_compl] at e
  constructor
  · intro hk hki; exact (e.mpr hki) hk
  · intro hki; by_contra h; exact hki (e.mp h)

/-- The entries of `e^∧_pq`, `p ≠ q`, between `e_{[d]∖{i}}` and `e_{[d]∖{j}}`: nonzero only for
`p = j`, `q = i`. -/
lemma wedgeE_dual {x y : Fin n} {i j : Fin d} (hi : ∀ k, k ∈ (w x).1 ↔ k ≠ i)
    (hj : ∀ k, k ∈ (w y).1 ↔ k ≠ j) {p q : Fin d} (hpq : p ≠ q) :
    wedgeE w p q x y = if p = j ∧ q = i then jsg (w x).1 p * jsg (w y).1 q else 0 := by
  have hc : (q ∈ (w y).1 ∧ p ∈ (w x).1 ∧ (w y).1.erase q = (w x).1.erase p) ↔ (p = j ∧ q = i) := by
    constructor
    · rintro ⟨hq, hp, he⟩
      rw [hj] at hq
      rw [hi] at hp
      have hpe : p ∉ (w y).1.erase q := by rw [he]; exact Finset.notMem_erase p _
      have hpj : p = j := by
        by_contra hpj
        exact hpe (Finset.mem_erase.mpr ⟨hpq, (hj p).mpr hpj⟩)
      refine ⟨hpj, ?_⟩
      have hie : i ∉ (w y).1.erase q := by
        rw [he]; exact fun h => (hi i).mp (Finset.mem_of_mem_erase h) rfl
      by_contra hqi
      apply hie
      refine Finset.mem_erase.mpr ⟨Ne.symm hqi, (hj i).mpr ?_⟩
      intro hij
      exact hp (hpj.trans hij.symm)
    · rintro ⟨rfl, rfl⟩
      refine ⟨(hj _).mpr (Ne.symm hpq), (hi _).mpr hpq, ?_⟩
      ext k
      simp only [Finset.mem_erase, hi, hj]
      tauto
  rw [wedgeE_apply]
  simp only [hc]

/-- **`X_VV = P + (d - 2)` on `∧^{d-1}ℂ^d`.** -/
theorem wedgeXX_dual (had : a + 1 = d) :
    wedgeXX w = swapM + ((d : ℂ) - 2) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
  choose c hc using wIdx_compl w had
  have hcinj : ∀ x y, c x = c y → x = y := by
    intro x y h
    apply w.injective
    apply Subtype.ext
    ext k
    rw [hc x, hc y, h]
  ext ⟨x, x'⟩ ⟨y, y'⟩
  by_cases hdiag : x = y ∧ x' = y'
  · obtain ⟨rfl, rfl⟩ := hdiag
    rw [wedgeXX_apply_diag]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      swapM, Matrix.of_apply]
    by_cases hxx : x = x'
    · subst hxx
      rw [Finset.inter_self, (w x).2, if_pos ⟨rfl, rfl⟩, ← had]
      push_cast
      ring
    · have hcne : c x ≠ c x' := fun h => hxx (hcinj _ _ h)
      have hI : (w x).1 ∩ (w x').1 = (Finset.univ.erase (c x)).erase (c x') := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, hc]
        tauto
      have hd2 : 2 ≤ d := by
        have h1 := (c x).isLt
        have h2 := (c x').isLt
        have h3 : (c x).val ≠ (c x').val := Fin.val_ne_of_ne hcne
        omega
      rw [hI, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hcne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        if_neg (fun h => hxx h.1)]
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
  · have hterm : ∀ p q, wedgeE w p q x y * wedgeE w q p x' y'
        = if p = c y ∧ q = c x ∧ x' = y ∧ y' = x then 1 else 0 := by
      intro p q
      by_cases hpq : p = q
      · subst hpq
        rw [wedgeE_diag_apply, wedgeE_diag_apply]
        have hR : ¬ (p = c y ∧ p = c x ∧ x' = y ∧ y' = x) := by
          rintro ⟨h1, h2, h3, h4⟩
          have hxy : x = y := hcinj _ _ (h2.symm.trans h1)
          exact hdiag ⟨hxy, h3.trans (hxy.symm.trans h4.symm)⟩
        rw [if_neg hR]
        by_cases h1 : x = y ∧ p ∈ (w x).1
        · rw [if_pos h1, if_neg (fun h2 => hdiag ⟨h1.1, h2.1⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
      · rw [wedgeE_dual w (hc x) (hc y) hpq, wedgeE_dual w (hc x') (hc y') (Ne.symm hpq)]
        by_cases h : p = c y ∧ q = c x ∧ x' = y ∧ y' = x
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl, rfl⟩]
          calc jsg (w y').1 (c x') * jsg (w x').1 (c y') * (jsg (w x').1 (c y') * jsg (w y').1 (c x'))
              = (jsg (w y').1 (c x') * jsg (w y').1 (c x'))
                * (jsg (w x').1 (c y') * jsg (w x').1 (c y')) := by ring
            _ = 1 := by rw [jsg_mul_self, jsg_mul_self, mul_one]
        · rw [if_neg h]
          by_cases h1 : p = c y ∧ q = c x
          · by_cases h2 : q = c y' ∧ p = c x'
            · exact absurd ⟨h1.1, h1.2, hcinj _ _ (h2.2.symm.trans h1.1),
                hcinj _ _ (h2.1.symm.trans h1.2)⟩ h
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
    simp only [wedgeXX, Matrix.sum_apply, kronecker_apply, hterm, Matrix.add_apply,
      Matrix.smul_apply, swapM, Matrix.of_apply, smul_eq_mul]
    rw [Matrix.one_apply_ne (fun h => hdiag (Prod.mk.inj h)), mul_zero, add_zero]
    by_cases hP : x' = y ∧ y' = x
    · rw [if_pos ⟨hP.2.symm, hP.1⟩]
      simp only [hP, and_true, ite_and]
      simp
    · rw [if_neg (fun h => hP ⟨h.2, h.1.symm⟩)]
      simp only [hP, and_false, ite_false, Finset.sum_const_zero]

/-- **`h^{(d-1)} = P - 1`** (lem:wedge-dual). -/
theorem wedgeBond_dual (had : a + 1 = d) (ha : 1 ≤ a) : wedgeBond w = swapM - 1 := by
  have hm : wedgeM d a = 1 := by unfold wedgeM; omega
  unfold wedgeBond
  rw [hm, Finset.sum_range_succ, Finset.sum_range_one]
  have hb : Lagrange.basis (range (1 + 1)) (wedgeNodes a) 1
      = Lagrange.basisDivisor (wedgeNodes a 1) (wedgeNodes a 0) := by
    unfold Lagrange.basis
    rw [show (range (1 + 1)).erase 1 = {0} by decide, Finset.prod_singleton]
  rw [hb]
  unfold Lagrange.basisDivisor
  have hh1 : ((harmonic 1 : ℚ) : ℂ) = 1 := by norm_num [harmonic]
  simp only [harmonic_zero, hh1, Rat.cast_zero, mul_zero, zero_smul,
    zero_add, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, wedgeNodes, wedgeXX_dual w had]
  subst had
  rw [Matrix.smul_mul, Matrix.one_mul]
  push_cast
  have h2 : ((a : ℂ) - 1 * (1 + 1) - ((a : ℂ) - 0 * (0 + 1))) = -2 := by ring
  rw [h2]
  simp only [zero_smul, Matrix.zero_mul, sub_zero]
  module

/-! ### The unitary `U : V → ℂ^d` -/

lemma card_erase_filter_lt {d : ℕ} (i j : Fin d) :
    ((Finset.univ.erase i).filter (· < j)).card = j.val - (if i < j then 1 else 0) := by
  rw [Finset.filter_erase]
  have h0 : (Finset.univ.filter (· < j)).card = j.val := by
    rw [show Finset.univ.filter (· < j) = Finset.Iio j by ext; simp]
    exact Fin.card_Iio j
  split_ifs with hij
  · rw [Finset.card_erase_of_mem (by simp [hij]), h0]
  · rw [Finset.erase_eq_of_notMem (by simp [hij]), h0, Nat.sub_zero]

/-- The sign of `e^∧_ji : e_{[d]∖{i}} ↦ ±e_{[d]∖{j}}` is `-(-1)^{i+j}`. -/
lemma sign_dual {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (-1 : ℂ) ^ i.val * (jsg (Finset.univ.erase i) j * jsg (Finset.univ.erase j) i)
      * (-1 : ℂ) ^ j.val = -1 := by
  unfold jsg
  rw [card_erase_filter_lt, card_erase_filter_lt, ← pow_add, ← pow_add, ← pow_add]
  apply Odd.neg_one_pow
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : ¬ j < i := not_lt.mpr h.le
    have hv : i.val < j.val := h
    rw [if_pos h, if_neg h']
    exact ⟨i.val + j.val - 1, by omega⟩
  · have h' : ¬ i < j := not_lt.mpr h.le
    have hv : j.val < i.val := h
    rw [if_neg h', if_pos h]
    exact ⟨i.val + j.val - 1, by omega⟩

/-- **The group action on `V = ∧^aℂ^d`**: `∧^a g` in the basis `e_I` (`I` listed increasingly),
`∧^a g e_J = Σ_I det(g_{IJ}) e_I`, with `g_{IJ}` the minor of `g` with rows `I` and columns `J`. -/
def wedgeGrp (g : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun x y => det (g.submatrix ((w x).1.orderEmbOfFin (w x).2) ((w y).1.orderEmbOfFin (w y).2))

/-- For `a + 1 = d` the entries of `∧^{d-1} g` are cofactors:
`(∧^{d-1} g)_{[d]∖{i}, [d]∖{j}} = (-1)^{i+j} adj(g)_{ji}`. -/
lemma wedgeGrp_dual_apply (had : a + 1 = d) {x y : Fin n} {i j : Fin d}
    (hi : (w x).1 = Finset.univ.erase i) (hj : (w y).1 = Finset.univ.erase j)
    (g : Matrix (Fin d) (Fin d) ℂ) :
    wedgeGrp w g x y = (-1) ^ (i.val + j.val) * adjugate g j i := by
  subst had
  have hemb : ∀ (s : Finset (Fin (a + 1))) (hs : s.card = a) (k : Fin (a + 1)),
      s = Finset.univ.erase k → ⇑(s.orderEmbOfFin hs) = k.succAbove := by
    intro s hs k hk
    funext m
    have hk' : s = {k}ᶜ := by rw [hk, Finset.compl_singleton]
    subst hk'
    rw [Finset.orderEmbOfFin_compl_singleton_apply]
    rfl
  unfold wedgeGrp
  rw [hemb _ _ i hi, hemb _ _ j hj, adjugate_fin_succ_eq_det_submatrix, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **The unitary of lem:wedge-dual**: for `a + 1 = d` there are a bijection `e` of the basis
`e_{[d]∖{i}}` with `Fin d` (`e_{[d]∖{i}} ↦ i`) and a diagonal unitary `U` (signs `(-1)^i`) with
`U π_V(Y) U^* = Tr Y - Yᵀ` for every `Y ∈ 𝔤𝔩(d)`, and `U (∧^{d-1} g) U^* = adj(g)ᵀ` for every
`g ∈ M_d(ℂ)` (which is `det g (gᵀ)⁻¹` for invertible `g`), read in the basis `e`. -/
theorem wedge_dual_unitary (had : a + 1 = d) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n ≃ Fin d), U * Uᴴ = 1 ∧
      (∀ M : Matrix (Fin d) (Fin d) ℂ,
        U * wedgeOf w M * Uᴴ = (trace M • (1 : Matrix (Fin d) (Fin d) ℂ) - Mᵀ).submatrix e e) ∧
      ∀ g : Matrix (Fin d) (Fin d) ℂ, U * wedgeGrp w g * Uᴴ = (adjugate g)ᵀ.submatrix e e := by
  choose c hc using wIdx_compl w had
  have hcinj : Function.Injective c := by
    intro x y h
    apply w.injective
    apply Subtype.ext
    ext k
    rw [hc x, hc y, h]
  have hset : ∀ x, (w x).1 = Finset.univ.erase (c x) := fun x => by
    ext k; simp [hc x]
  have hsurj : Function.Surjective c := by
    intro i
    obtain ⟨x, hx⟩ := w.surjective ⟨Finset.univ.erase i, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega⟩
    refine ⟨x, ?_⟩
    have h1 := hc x i
    rw [hx] at h1
    by_contra hne
    exact Finset.notMem_erase i _ (h1.mpr (Ne.symm hne))
  let e : Fin n ≃ Fin d := Equiv.ofBijective c ⟨hcinj, hsurj⟩
  let s : Fin n → ℂ := fun x => (-1) ^ (c x).val
  have hs : ∀ x, s x * star (s x) = 1 := fun x => by
    simp only [s, star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨diagonal s, e, ?_, fun M => ?_, fun g => ?_⟩
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact hs x
  swap
  · ext x y
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, submatrix_apply, transpose_apply,
      wedgeGrp_dual_apply w had (hset x) (hset y)]
    show s x * _ * star (s y) = adjugate g (c y) (c x)
    simp only [s, star_pow, star_neg, star_one]
    calc (-1 : ℂ) ^ (c x).val * ((-1) ^ ((c x).val + (c y).val) * adjugate g (c y) (c x))
          * (-1) ^ (c y).val
        = ((-1 : ℂ) * (-1)) ^ (c x).val * ((-1 : ℂ) * (-1)) ^ (c y).val
          * adjugate g (c y) (c x) := by rw [mul_pow, mul_pow, pow_add]; ring
      _ = adjugate g (c y) (c x) := by rw [neg_one_mul, neg_neg, one_pow, one_pow, one_mul,
          one_mul]
  · ext x y
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, submatrix_apply]
    simp only [wedgeOf, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.transpose_apply, Pi.star_apply]
    show s x * _ * star (s y)
      = trace M * (1 : Matrix (Fin d) (Fin d) ℂ) (c x) (c y) - M (c y) (c x)
    by_cases hxy : x = y
    · subst hxy
      have hterm : ∀ p q, M p q * wedgeE w p q x x = if p = q ∧ p ≠ c x then M p p else 0 := by
        intro p q
        by_cases hpq : p = q
        · subst hpq
          rw [wedgeE_diag_apply]
          by_cases hp : p ≠ c x
          · rw [if_pos ⟨rfl, (hc x p).mpr hp⟩, if_pos ⟨rfl, hp⟩, mul_one]
          · rw [if_neg (fun h => hp ((hc x p).mp h.2)), if_neg (fun h => hp h.2), mul_zero]
        · rw [wedgeE_apply_self w hpq, mul_zero, if_neg (fun h => hpq h.1)]
      have hsum : ∑ p, ∑ q, M p q * wedgeE w p q x x = trace M - M (c x) (c x) := by
        simp_rw [hterm]
        have h1 : ∀ p, ∑ q, (if p = q ∧ p ≠ c x then M p p else 0)
            = if p ≠ c x then M p p else 0 := by
          intro p
          rw [Finset.sum_eq_single p (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
          simp
        simp_rw [h1]
        rw [eq_sub_iff_add_eq, trace]
        simp only [diag_apply]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (c x)),
          ← Finset.sum_erase_add _ (fun p => M p p) (Finset.mem_univ (c x)),
          if_neg (not_not.mpr rfl), add_zero]
        congr 1
        exact Finset.sum_congr rfl fun p hp => if_pos (Finset.ne_of_mem_erase hp)
      rw [hsum, Matrix.one_apply_eq, mul_one, mul_comm (s x), mul_assoc, hs x, mul_one]
    · have hterm : ∀ p q, M p q * wedgeE w p q x y = if p = c y ∧ q = c x then
          M (c y) (c x) * (jsg (w x).1 (c y) * jsg (w y).1 (c x)) else 0 := by
        intro p q
        by_cases hpq : p = q
        · subst hpq
          rw [wedgeE_diag_apply, if_neg (fun h => hxy h.1), mul_zero, if_neg]
          rintro ⟨h1, h2⟩
          exact hxy (hcinj (h2.symm.trans h1))
        · rw [wedgeE_dual w (hc x) (hc y) hpq]
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; rfl
          · rw [mul_zero]
      have hsum : ∑ p, ∑ q, M p q * wedgeE w p q x y
          = M (c y) (c x) * (jsg (w x).1 (c y) * jsg (w y).1 (c x)) := by
        simp_rw [hterm]
        rw [Finset.sum_eq_single (c y) (fun p _ hp => by simp [hp]) (by simp),
          Finset.sum_eq_single (c x) (fun q _ hq => by simp [hq]) (by simp)]
        simp
      rw [hsum, Matrix.one_apply_ne (hcinj.ne hxy), mul_zero, zero_sub, hset x, hset y]
      have hsg := sign_dual (hcinj.ne hxy)
      have hsy : star (s y) = (-1) ^ (c y).val := by simp [s]
      rw [hsy]
      calc s x * (M (c y) (c x) * (jsg (Finset.univ.erase (c x)) (c y)
            * jsg (Finset.univ.erase (c y)) (c x))) * (-1) ^ (c y).val
          = M (c y) (c x) * ((-1 : ℂ) ^ (c x).val * (jsg (Finset.univ.erase (c x)) (c y)
            * jsg (Finset.univ.erase (c y)) (c x)) * (-1 : ℂ) ^ (c y).val) := by
            simp only [s]; ring
        _ = -M (c y) (c x) := by rw [hsg, mul_neg_one]

end Bond

/-! ### The chain -/

lemma toCfg_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    toCfg (∑ i ∈ s, M i) = ∑ i ∈ s, toCfg (M i) := by
  ext c c'
  simp [toCfg_apply, Matrix.sum_apply]

lemma toCfg_one {n : ℕ} : toCfg (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) = 1 := by
  ext c c'
  rw [toCfg_apply, Matrix.one_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext i
    fin_cases i
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  · intro h; rw [h]

/-- The swap of `ℂ^n ⊗ ℂ^n` is the swap bond `P_{01}` of the chain. -/
lemma toCfg_swapM {n : ℕ} [NeZero n] :
    toCfg (swapM : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) = Psw (0 : Fin 2) 1 := by
  have h : (swapM : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
      = ∑ p, ∑ q, (eu p q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
          * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ eu q p) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [swapM, Matrix.of_apply, Matrix.sum_apply, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, kronecker_apply, eu, Matrix.single_apply]
    by_cases h1 : i1 = j2 <;> by_cases h2 : i2 = j1 <;>
      simp [h1, h2, ite_and, Finset.sum_ite_eq, eq_comm]
  rw [h, toCfg_sum]
  unfold Psw Kpz.Lax.swap
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [toCfg_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [toCfg_mul, toCfg_kron_one, toCfg_one_kron, siteMU_E, siteMU_E]

variable {N n : ℕ}

/-- For `a = d - 1` the bond of the chain is the swap bond minus `1`. -/
lemma bondOf_dual (S : Setting N n) [NeZero n] {d a : ℕ} (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a)
    (had : a + 1 = d) (hh : S.h = wedgeBond w) :
    (bondOf S).h = (swapBond n).h + ((-1 : ℝ) : ℂ) • 1 := by
  show toCfg S.h = Psw (0 : Fin 2) 1 + ((-1 : ℝ) : ℂ) • 1
  rw [hh, wedgeBond_dual w had ha, toCfg_sub, toCfg_swapM, toCfg_one, Complex.ofReal_neg,
    Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]

/-- **lem:wedge-dual**: for `a = d - 1` the bond is `h^{(d-1)} = P - 1`, so the chain with sites
`∧^{d-1}ℂ^d` has the dynamics of the permutation chain, and for every charge `q` the same
normalized current, correlations `c_t(x)` and measures `I_k`, `S_k` (`d ≥ 2`; the manuscript
states it for `d ≥ 3`, `d = 2` being the permutation chain itself). -/
theorem wedge_dual (S : Setting N n) [NeZero n] {d a : ℕ} (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a)
    (had : a + 1 = d) (hh : S.h = wedgeBond w) :
    S.h = swapM - 1 ∧ (∀ t, (bondOf S).U t = U t) ∧
      ∀ q : Matrix (Fin n) (Fin n) ℂ, (bondOf S).xv q = (swapBond n).xv q ∧
        (∀ k, (bondOf S).Ik q k = Ik q k) ∧ (∀ k, (bondOf S).Sk q k = Sk q k) ∧
        ∀ t x, (bondOf S).ct q t x = ct q t x := by
  have h1 : S.h = swapM - 1 := by rw [hh, wedgeBond_dual w had ha]
  have hb := bondOf_dual S w ha had hh
  exact ⟨h1, fun t => Bond.U_eq_of_shift hb t, fun q => ⟨Bond.xv_eq_of_shift hb q,
    fun k => Bond.Ik_eq_of_shift hb q k, fun k => Bond.Sk_eq_of_shift hb q k,
    fun t x => Bond.ct_eq_of_shift hb q t x⟩⟩

/-- lem:wedge-dual, consequence: **the transport exponents** of `Kpz.Main.transport_exponents`
hold for the chain with sites `∧^{d-1}ℂ^d`, bond `h^{(d-1)}` and charge `π_V(y)`, `y ≠ 0`. -/
theorem wedge_dual_transport_exponents (S : Setting N n) [NeZero n] {d a : ℕ}
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 = d) (hh : S.h = wedgeBond w)
    (y : Fin N → ℝ) (hy : y ≠ 0) :
    (∀ p : ℝ, 0 < p → p ≤ 2 →
      Tendsto (fun t : ℝ => log (∑' x : ℤ, |(x : ℝ)| ^ p * (bondOf S).ct (S.V.act y) t x) / log t)
        atTop (𝓝 (2 * p / 3))) ∧
    Tendsto (fun t : ℝ =>
        log (‖∫ u in (0 : ℝ)..t, (bondOf S).U u ((bondOf S).xv (S.V.act y))‖ ^ 2) / log t)
      atTop (𝓝 ((2 : ℝ) / 3)) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun k : ℝ => log (∫ w : ℝ, |w| ^ p ∂(bondOf S).Sk (S.V.act y) k)
        / log |k|) (𝓝[≠] 0) (𝓝 (min (3 * p / 2) 2))) := by
  obtain ⟨-, hU, hq⟩ := wedge_dual S w ha had hh
  obtain ⟨hx, -, hS, hc⟩ := hq (S.V.act y)
  have hT := Kpz.Main.transport_exponents S.two_le (S.V.act_herm y)
    (S.V.act_ne_zero S.cV_pos y hy) (S.V.trace_act y)
  simp only [hc, hS, hx, xv_swap, hU]
  exact hT

/-- lem:wedge-dual, consequence: **thm:superlinear** (infinite diffusion constant) for the chain
with sites `∧^{d-1}ℂ^d` and bond `h^{(d-1)}`: `X₂(t) ≥ c₀|t| log|t|` for `|t| ≥ t₀`, for every
charge `π_V(y)`, `y ≠ 0`. -/
theorem wedge_dual_superlinear (S : Setting N n) [NeZero n] {d a : ℕ}
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 = d) (hh : S.h = wedgeBond w) :
    ∃ c₀ t₀ : ℝ, 0 < c₀ ∧ ∀ y : Fin N → ℝ, y ≠ 0 → ∀ t : ℝ, t₀ ≤ |t| →
      c₀ * |t| * Real.log |t| ≤ ∑' x : ℤ, (x : ℝ) ^ 2 * (bondOf S).ct (S.V.act y) t x := by
  obtain ⟨c₀, t₀, hc₀, h⟩ := Kpz.Main.superlinear (d := n) S.two_le
  refine ⟨c₀, t₀, hc₀, fun y hy t ht => ?_⟩
  obtain ⟨-, -, hq⟩ := wedge_dual S w ha had hh
  obtain ⟨-, -, -, hc⟩ := hq (S.V.act y)
  simp only [hc]
  exact h _ (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy) (S.V.trace_act y) t ht

lemma transpose_eq_map_star {κ : Type*} {M : Matrix κ κ ℂ} (hM : Mᴴ = M) : Mᵀ = M.map star := by
  ext i j
  have h := congrFun (congrFun hM j) i
  rw [conjTranspose_apply] at h
  rw [transpose_apply, map_apply, ← h]

/-- lem:wedge-dual, **the charge**: with the unitary `U` and the bijection `e` of
`wedge_dual_unitary`, `U π_V(y) U^* = -ȳ` (read in the basis `e`), and the chain with sites
`∧^{d-1}ℂ^d`, bond `h^{(d-1)}` and charge `π_V(y)` has the `χ`, the measures `I_k`, `S_k` and the
correlations `c_t(x)` of the permutation chain with the colour charge `-ȳ` (`wedge_dual` and the
global `U(d)` invariance of the permutation chain, `Kpz.Setting.Ik_conj`). -/
theorem wedge_dual_colour (S : Setting N n) [NeZero n] {d a : ℕ} (D : Rep S.𝔤 (Fin d))
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 = d)
    (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (hh : S.h = wedgeBond w) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n ≃ Fin d), U * Uᴴ = 1 ∧ ∀ y : Fin N → ℝ,
      U * S.V.act y * Uᴴ = -((D.act y).map star).submatrix e e ∧
      chi (S.V.act y) = chi (-((D.act y).map star).submatrix e e) ∧
      (∀ k, (bondOf S).Ik (S.V.act y) k = Ik (-((D.act y).map star).submatrix e e) k) ∧
      (∀ k, (bondOf S).Sk (S.V.act y) k = Sk (-((D.act y).map star).submatrix e e) k) ∧
      ∀ t x, (bondOf S).ct (S.V.act y) t x = ct (-((D.act y).map star).submatrix e e) t x := by
  obtain ⟨U, e, hU, hUM, -⟩ := wedge_dual_unitary w had
  obtain ⟨-, -, hq⟩ := wedge_dual S w ha had hh
  have hc : ∀ y, U * S.V.act y * Uᴴ = -((D.act y).map star).submatrix e e := by
    intro y
    rw [wedge_act D w hV y, hUM, D.trace_act y, zero_smul, zero_sub,
      transpose_eq_map_star (D.act_herm y)]
    rfl
  refine ⟨U, e, hU, fun y => ⟨hc y, by rw [← hc y, chi_conj hU], fun k => ?_, fun k => ?_,
    fun t x => ?_⟩⟩
  · rw [(hq _).2.1 k, ← hc y, Ik_conj hU]
  · rw [(hq _).2.2.1 k, ← hc y, Sk_conj hU]
  · rw [(hq _).2.2.2 t x, ← hc y, ct_conj hU]

/-! ### The group form and the automorphism `γ = Ad U` -/

/-- For `g ∈ SU(d)`, `adj(g)ᵀ = ḡ`. -/
lemma adjugate_transpose_of_SU {d : ℕ} {g : Matrix (Fin d) (Fin d) ℂ}
    (hg : g ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) : (adjugate g)ᵀ = g.map star := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hg
  obtain ⟨hu, hdet⟩ := hg
  have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hadj : adjugate g = gᴴ := by
    calc adjugate g = (gᴴ * g) * adjugate g := by
          rw [← star_eq_conjTranspose, h1, Matrix.one_mul]
      _ = gᴴ := by rw [Matrix.mul_assoc, mul_adjugate, hdet, one_smul, Matrix.mul_one]
  rw [hadj]
  ext i j
  simp [conjTranspose_apply]

/-- lem:wedge-dual, **the group form**: with one unitary `U` and the bijection `e` of the basis,
`U (∧^{d-1} g) U^* = ḡ` for every `g ∈ SU(d)`, and `U π_V(Y) U^* = Tr Y - Yᵀ` for every
`Y ∈ 𝔤𝔩(d)` (its derivative at `g = 1`). -/
theorem wedge_dual_SU {d a : ℕ} (w : Fin n ≃ WIdx d a) (had : a + 1 = d) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n ≃ Fin d), U * Uᴴ = 1 ∧
      (∀ M : Matrix (Fin d) (Fin d) ℂ,
        U * wedgeOf w M * Uᴴ = (trace M • (1 : Matrix (Fin d) (Fin d) ℂ) - Mᵀ).submatrix e e) ∧
      ∀ g ∈ Matrix.specialUnitaryGroup (Fin d) ℂ,
        U * wedgeGrp w g * Uᴴ = (g.map star).submatrix e e := by
  obtain ⟨U, e, hU, hM, hg⟩ := wedge_dual_unitary w had
  exact ⟨U, e, hU, hM, fun g hg' => by rw [hg, adjugate_transpose_of_SU hg']⟩

open scoped Matrix.Norms.Frobenius in
/-- `e^{i(-\overline{M})} = \overline{e^{iM}}`, read in a bijection `e` of the bases. -/
lemma expI_neg_map_star {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι']
    (e : κ ≃ ι') (M : Matrix ι' ι' ℂ) :
    Kpz.Singlet.expI (-(M.map star).submatrix e e) 1
      = ((Kpz.Singlet.expI M 1).map star).submatrix e e := by
  have h1 : ∀ X : Matrix ι' ι' ℂ, (NormedSpace.exp X).map star = NormedSpace.exp (X.map star) := by
    intro X
    have hX : ∀ Y : Matrix ι' ι' ℂ, Y.map star = Yᴴᵀ := fun Y => by ext; simp
    rw [hX, hX, Matrix.exp_transpose, Matrix.exp_conjTranspose]
  have h2 : ∀ X : Matrix ι' ι' ℂ,
      (NormedSpace.exp X).submatrix e e = NormedSpace.exp (X.submatrix e e) := by
    intro X
    have h := NormedSpace.map_exp (reindexAlgEquiv ℂ ℂ e.symm)
      (reindexAlgEquiv ℂ ℂ e.symm).toLinearMap.continuous_of_finiteDimensional X
    rw [reindexAlgEquiv_apply, reindexAlgEquiv_apply, reindex_apply, reindex_apply,
      Equiv.symm_symm] at h
    exact h
  unfold Kpz.Singlet.expI
  rw [h1, h2]
  congr 1
  ext i j
  simp [Matrix.smul_apply]

/-- **The group form for the group `Γ` of the setting** (generated by the `e^{iπ(θ)}`): if
`U π_A(θ) U^* = -\overline{π_D(θ)}` for every `θ`, then `U π_A(γ) U^* = \overline{π_D(γ)}` for
every `γ ∈ Γ`. -/
lemma grp_conj_bar {𝔤 : LieAlg N} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Rep 𝔤 ι) (D : Rep 𝔤 κ) {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) (e : ι ≃ κ)
    (hA : ∀ θ, U * A.act θ * Uᴴ = -((D.act θ).map star).submatrix e e)
    (γ : FreeGroup (Fin N → ℝ)) :
    U * A.grp γ * Uᴴ = ((D.grp γ).map star).submatrix e e := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hof : ∀ θ, U * A.grp (FreeGroup.of θ) * Uᴴ
      = ((D.grp (FreeGroup.of θ)).map star).submatrix e e := by
    intro θ
    rw [Rep.grp_of, Rep.grp_of, expI_conj hU, hA θ, expI_neg_map_star]
  have hstar : ∀ X : Matrix κ κ ℂ,
      ((X.map star).submatrix e e)ᴴ = ((Xᴴ).map star).submatrix e e := by
    intro X; ext i j; simp
  induction γ with
  | one =>
    rw [map_one, map_one, Matrix.mul_one, hU]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  | of θ => exact hof θ
  | inv_of θ _ =>
    rw [Rep.grp_inv, Rep.grp_inv, ← hstar, ← hof θ]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  | mul x y hx hy =>
    rw [map_mul, map_mul]
    have h : U * (A.grp x * A.grp y) * Uᴴ = (U * A.grp x * Uᴴ) * (U * A.grp y * Uᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul]
    rw [h, hx, hy, Matrix.submatrix_mul_equiv]
    congr 1
    ext i j
    simp [Matrix.mul_apply]

/-- lem:wedge-dual, **the unitary `U` and the automorphism `γ` acting as `Ad U` on every site**
(`γ = Kpz.Setting.Gam`). For `a = d - 1`, with the unitary `U` and the bijection `e` of the
basis (`V = ∧^{d-1}ℂ^d` is identified with `ℂ^n` by its basis `e_I`):
`U (∧^{d-1} g) U^* = ḡ` for `g ∈ SU(d)`, `U π_V(γ) U^* = \overline{π_D(γ)}` for every `γ` in the
group of the setting, `U π_V(y) U^* = -ȳ`; `γ` preserves the inner product of `ℋ` (hence `τ`),
maps every `𝒜_Λ` onto itself, commutes with the translations, maps the bond
`h^{(d-1)} = P - 1` to `P - 1` (`Ad(U ⊗ U)`), commutes with the dynamics of the chain, which is
the dynamics `U_t` of the permutation chain, and maps the charge `π_V(y)_x` and its current to
the colour charge `(-ȳ)_x` of the permutation chain and its current. -/
theorem wedge_dual_gauge (S : Setting N n) [NeZero n] {d a : ℕ} (D : Rep S.𝔤 (Fin d))
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 = d)
    (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (hh : S.h = wedgeBond w) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n ≃ Fin d) (hU : U * Uᴴ = 1),
      (∀ g ∈ Matrix.specialUnitaryGroup (Fin d) ℂ,
        U * wedgeGrp w g * Uᴴ = (g.map star).submatrix e e) ∧
      (∀ γ, U * S.V.grp γ * Uᴴ = ((D.grp γ).map star).submatrix e e) ∧
      (∀ y, U * S.V.act y * Uᴴ = -((D.act y).map star).submatrix e e) ∧
      (∀ v v' : Hs n, ⟪Gam hU v, Gam hU v'⟫_ℂ = ⟪v, v'⟫_ℂ) ∧
      (∀ (Λ : Set ℤ) (v : Hs n), v ∈ HL Λ → Gam hU v ∈ HL Λ) ∧
      (∀ (Λ : Set ℤ) (v : Hs n), v ∈ HL Λ → ∃ v' ∈ HL Λ, Gam hU v' = v) ∧
      (∀ (m : ℤ) (v : Hs n), Gam hU (Sh m v) = Sh m (Gam hU v)) ∧
      (bondOf S).h = (swapBond n).h + ((-1 : ℝ) : ℂ) • 1 ∧
      (tp U : Matrix (Cfg n 2) (Cfg n 2) ℂ) * (bondOf S).h * tp Uᴴ = (bondOf S).h ∧
      (∀ (t : ℝ) (v : Hs n), (bondOf S).U t v = (swapBond n).U t v ∧
        Gam hU ((bondOf S).U t v) = (bondOf S).U t (Gam hU v)) ∧
      ∀ (y : Fin N → ℝ) (x : ℤ),
        Gam hU (qv (S.V.act y) x) = qv (-((D.act y).map star).submatrix e e) x ∧
        Gam hU ((bondOf S).jv (S.V.act y) x)
          = (swapBond n).jv (-((D.act y).map star).submatrix e e) x := by
  obtain ⟨U, e, hU, hM, hg⟩ := wedge_dual_unitary w had
  have hc : ∀ y, U * S.V.act y * Uᴴ = -((D.act y).map star).submatrix e e := by
    intro y
    rw [wedge_act D w hV y, hM, D.trace_act y, zero_smul, zero_sub,
      transpose_eq_map_star (D.act_herm y)]
    rfl
  have hb := bondOf_dual S w ha had hh
  have hbU : (tp U : Matrix (Cfg n 2) (Cfg n 2) ℂ) * (bondOf S).h * tp Uᴴ = (bondOf S).h := by
    rw [hb, Matrix.mul_add, Matrix.add_mul, conj_tp_swap_h hU, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← tp_conjTranspose, tp_unitary hU]
  obtain ⟨-, hU_eq, -⟩ := wedge_dual S w ha had hh
  refine ⟨U, e, hU, fun g hg' => by rw [hg, adjugate_transpose_of_SU hg'],
    grp_conj_bar S.V D hU e hc, hc, inner_Gam hU, fun Λ v hv => Gam_mem_HL hU hv,
    fun Λ v hv => ⟨_, Gam_mem_HL (unit_inv hU) hv, Gam_Gam_inv hU v⟩, Gam_Sh hU, hb, hbU,
    fun t v => ⟨by rw [hU_eq t], Bond.Gam_U hU hbU t v⟩, fun y x => ⟨?_, ?_⟩⟩
  · rw [Gam_qv hU, hc y]
  · rw [Bond.jv_eq_of_shift hb, jv_swap, Gam_jv hU, hc y, jv_swap]

/-! ### Consequences for the results of Part I -/

/-- lem:wedge-dual, consequence: **cor:current-zero** for the chain with sites `∧^{d-1}ℂ^d`,
bond `h^{(d-1)}` and charge `π_V(y)`, `y ≠ 0`: `limsup_{v ↓ 0} I_0([-v,v])/v = ∞`. -/
theorem wedge_dual_current_zero (S : Setting N n) [NeZero n] {d a : ℕ}
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 = d) (hh : S.h = wedgeBond w)
    (y : Fin N → ℝ) (hy : y ≠ 0) :
    limsup (fun v : ℝ =>
        ENNReal.ofReal (Kpz.Transport.psi ((bondOf S).Ik (S.V.act y) 0) v / v)) (𝓝[>] 0) = ⊤ := by
  obtain ⟨-, -, hq⟩ := wedge_dual S w ha had hh
  rw [(hq (S.V.act y)).2.1 0]
  exact Kpz.Main.current_zero S.two_le (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy)
    (S.V.trace_act y)

/-- lem:wedge-dual, **the measured transfer in finite volume** (thm:transfer-moments): the
interval Hamiltonians of the bond `h^{(d-1)}` are those of the permutation chain minus a real
scalar, so the law of the charge transferred through the middle bond of the open chain
`[1-N, N]` is the law `finiteTransferLaw` of the permutation chain with charge `π_V(y)`, for
every `N` and `t`; these laws converge weakly to `Kpz.Experiment.transferLaw`, the law of
`Kpz.Experiment.transfer_moments`. -/
theorem wedge_dual_transfer_law (S : Setting N n) [NeZero n] {d a : ℕ}
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 = d) (hh : S.h = wedgeBond w)
    (y : Fin N → ℝ) (hy : y ≠ 0) :
    (∀ (M : ℕ) (t : ℝ), Kpz.Experiment.bondTransferLaw (bondOf S) (S.V.act_herm y) M t
      = Kpz.Experiment.finiteTransferLaw (S.V.act_herm y) M t) ∧
    ∀ (t : ℝ) (ht : 0 ≤ t) (f : ℝ →ᵇ ℝ),
      Tendsto (fun M : ℕ => ∫ x, f x ∂(Kpz.Experiment.bondTransferLaw (bondOf S)
          (S.V.act_herm y) M t))
        atTop (𝓝 (∫ x, f x ∂(Kpz.Experiment.transferLaw (S.V.act_herm y)
          (S.V.act_ne_zero S.cV_pos y hy) (S.V.trace_act y) t ht : Measure ℝ))) := by
  have hb := bondOf_dual S w ha had hh
  have heq : ∀ (M : ℕ) (t : ℝ), Kpz.Experiment.bondTransferLaw (bondOf S) (S.V.act_herm y) M t
      = Kpz.Experiment.finiteTransferLaw (S.V.act_herm y) M t := fun M t => by
    rw [Kpz.Experiment.bondTransferLaw_eq_of_shift hb, Kpz.Experiment.bondTransferLaw_swap]
  refine ⟨heq, fun t ht f => ?_⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (Kpz.Experiment.finiteTransfer_tendsto (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy)
      (S.V.trace_act y) t ht) f
  simp only [heq]
  exact h

/-- lem:wedge-dual, consequence: **thm:wall (ii)** for the chain with sites `∧^{d-1}ℂ^d`, bond
`h^{(d-1)}` and charge `π_V(y)`, `y ≠ 0`: the polarization `𝒫_μ(t)` transferred by the wall
product state of the chain is that of the permutation chain with charge `π_V(y)`, so for every
`C` there are `C'` and `t₀` with
`e^{-C'√(log t)} ≤ 𝒫_μ(t)/(μ χ X_1(t)) ≤ e^{C'√(log t)}` for `t ≥ t₀` and `0 < |μ| ≤ C/√t`. -/
theorem wedge_dual_wall_strength (S : Setting N n) [NeZero n] {d a : ℕ}
    (w : Fin n ≃ WIdx d a) (ha : 1 ≤ a) (had : a + 1 = d) (hh : S.h = wedgeBond w)
    (y : Fin N → ℝ) (hy : y ≠ 0) (C : ℝ) :
    ∃ C' t₀ : ℝ, 0 ≤ C' ∧ 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ μ : ℝ, μ ≠ 0 →
      |μ| ≤ C / Real.sqrt t →
      0 < chi (S.V.act y) * ∑' x : ℤ, |(x : ℝ)| * (bondOf S).ct (S.V.act y) t x ∧
      0 < Kpz.Experiment.polarization (bondOf S) (S.V.act y) t μ / μ ∧
      exp (-(C' * Real.sqrt (Real.log t))) ≤
        Kpz.Experiment.polarization (bondOf S) (S.V.act y) t μ /
          (μ * (chi (S.V.act y) * ∑' x : ℤ, |(x : ℝ)| * (bondOf S).ct (S.V.act y) t x)) ∧
      Kpz.Experiment.polarization (bondOf S) (S.V.act y) t μ /
          (μ * (chi (S.V.act y) * ∑' x : ℤ, |(x : ℝ)| * (bondOf S).ct (S.V.act y) t x)) ≤
        exp (C' * Real.sqrt (Real.log t)) := by
  have hb := bondOf_dual S w ha had hh
  obtain ⟨-, -, hq⟩ := wedge_dual S w ha had hh
  have hP : ∀ t μ, Kpz.Experiment.polarization (bondOf S) (S.V.act y) t μ
      = Kpz.Experiment.wallTransfer (S.V.act y) t μ := fun t μ => by
    unfold Kpz.Experiment.wallTransfer Kpz.Experiment.polarization
    rw [Bond.Nt_eq_of_shift hb]
  simp only [hP, (hq (S.V.act y)).2.2.2]
  exact Kpz.Experiment.wall_strength S.two_le (S.V.act_herm y)
    (S.V.act_ne_zero S.cV_pos y hy) (S.V.trace_act y) C

end Kpz.LaxFamily
