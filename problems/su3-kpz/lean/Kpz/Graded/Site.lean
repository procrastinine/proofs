import Kpz.Graded.FreshEntries
import Kpz.Rows.Finite.Commute
import Kpz.Rows.Finite.RowK

/-!
# Action of a graded row at the first site

The partial trace over the register intertwines commutators with
block diagonal charges. Thus each off-diagonal matrix unit is an
eigenvector, and differences of diagonal units follow by a commutator.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily
open Kpz.Rows.Finite (ptrA_aux_mul ptrA_siteHom_mul ptrA_mul_siteHom)

namespace Kpz.Graded

variable {d : ℕ} {odd : Fin d → Prop} [DecidablePred odd] (s : ℕ)

def siteMap {α : Type} [Fintype α] [DecidableEq α] (G : Gate α d) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun Y := ptrAL (G.Rᴴ * siteHom α (Fin d) Y * G.R)
  map_add' X Y := by rw [map_add, mul_add, add_mul, map_add]
  map_smul' c X := by simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

lemma siteMap_apply {α : Type} [Fintype α] [DecidableEq α] (G : Gate α d) (Y : Matrix (Fin d) (Fin d) ℂ) :
    siteMap G Y = ptrA (G.Rᴴ * siteHom α (Fin d) Y * G.R) := rfl

lemma siteMap_comm {x : Matrix (Fin d) (Fin d) ℂ} (hx : Block odd x) (Y : Matrix (Fin d) (Fin d) ℂ) :
    siteMap (gate odd s s) (x * Y - Y * x) =
      x * siteMap (gate odd s s) Y - siteMap (gate odd s s) Y * x := by
  let G := gate odd s s
  let X := both odd s x
  have h : G.R * X = X * G.R := (gate_comm s hx s).eq
  have h' : G.Rᴴ * X = X * G.Rᴴ := by
    calc _ = G.Rᴴ * X * (G.R * G.Rᴴ) := by rw [G.unit_right, mul_one]
      _ = _ := by rw [← mul_assoc, mul_assoc G.Rᴴ, ← h, ← mul_assoc, G.unit_left, one_mul]
  let S := siteHom (Sec odd s) (Fin d)
  have he : S (x * Y - Y * x) = X * S Y - S Y * X := by
    simp only [S, X, both, map_mul, map_sub, add_mul, mul_add, aux_site_comm]
    abel
  change ptrAL (G.Rᴴ * S _ * G.R) = x * ptrA (G.Rᴴ * S Y * G.R) - ptrA (G.Rᴴ * S Y * G.R) * x
  rw [he, mul_sub, sub_mul, ← mul_assoc, h', mul_assoc, mul_assoc X, mul_assoc G.Rᴴ (S Y),
    mul_assoc G.Rᴴ (S Y * X), mul_assoc (S Y) X, ← h, ← mul_assoc (S Y) G.R X, ← mul_assoc G.Rᴴ (S Y * G.R) X, map_sub]
  simp only [X, both, add_mul, mul_add, map_add, ptrAL_apply, ptrA_aux_mul,
    ptrA_siteHom_mul, ptrA_mul_siteHom]
  abel

lemma single_weight {i j : Fin d} (hij : i ≠ j) (M : Matrix (Fin d) (Fin d) ℂ)
    (hi : single i i 1 * M - M * single i i 1 = M)
    (hj : single j j 1 * M - M * single j j 1 = -M) :
    M = M i j • single i j (1 : ℂ) := by
  ext a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b; simp
    · have e := congrFun (congrFun hj i) b
      rw [Matrix.sub_apply, single_mul_apply_of_ne _ _ _ _ _ hij,
        mul_single_apply_of_ne _ _ _ _ _ hb, Matrix.neg_apply] at e
      simp [Ne.symm hb, show M i b = 0 by linear_combination e]
  · have e := congrFun (congrFun hi a) b
    rw [Matrix.sub_apply, single_mul_apply_of_ne _ _ _ _ _ ha] at e
    rw [Matrix.smul_apply, single_apply_of_row_ne (Ne.symm ha), smul_zero]
    by_cases hb : b = i
    · subst b; rw [mul_single_apply_same, mul_one] at e
      linear_combination -e / 2
    · rw [mul_single_apply_of_ne _ _ _ _ _ hb, sub_zero] at e
      exact e.symm

lemma siteMap_off {i j : Fin d} (hij : i ≠ j) :
    siteMap (gate odd s s) (single i j 1) =
      siteMap (gate odd s s) (single i j 1) i j • single i j (1 : ℂ) := by
  apply single_weight hij
  · rw [← siteMap_comm s (block_single (a := i) Iff.rfl), single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij.symm, sub_zero, one_mul]
  · rw [← siteMap_comm s (block_single (a := j) Iff.rfl), single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij.symm, zero_sub, one_mul, map_neg]

lemma siteMap_entry {α : Type} [Fintype α] [DecidableEq α] (G : Gate α d) (i j : Fin d) :
    siteMap G (single i j 1) i j = ntr ((ent G.R i i)ᴴ * ent G.R j j) := by
  change ntr (ent (G.Rᴴ * siteHom α (Fin d) (single i j 1) * G.R) i j) = _
  rw [mul_assoc, ent_mul, sum_eq_single i]
  · rw [ent_conjTranspose, ent_mul, sum_eq_single j]
    · rw [ent_site, single_apply_same, one_smul, one_mul]
    · intro a _ ha
      rw [ent_site, single_apply_of_col_ne _ _ ha.symm, zero_smul, zero_mul]
    · simp
  · intro a _ ha
    rw [ent_mul, sum_eq_zero, mul_zero]
    intro b _
    rw [ent_site, single_apply_of_row_ne ha.symm, zero_smul, zero_mul]
  · simp

lemma siteMap_eigen {c : ℂ} {a : Fin d} (ha : ¬odd a)
    (he : ∀ i j, ¬odd i → ¬odd j → i ≠ j → siteMap (gate odd s s) (single i j 1) i j = c)
    {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (ht : trace q = 0) :
    siteMap (gate odd s s) q = c • q := by
  let F := siteMap (gate odd s s)
  let D := F - c • LinearMap.id
  have hF {i j : Fin d} (hi : ¬odd i) (hj : ¬odd j) (h : i ≠ j) :
      F (single i j 1) = c • single i j (1 : ℂ) := by
    unfold F; rw [siteMap_off s h, he i j hi hj h]
  have hD (i : Fin d) (hi : ¬odd i) : D (single i i 1) = D (single a a 1) := by
    by_cases h : a = i
    · subst i; rfl
    have e := siteMap_comm s (block_single (a := i) (b := a) (show odd i ↔ odd a by simp [hi, ha]))
      (single a i 1)
    rw [single_mul_single_same, single_mul_single_same, one_mul, map_sub, hF ha hi h,
      mul_smul_comm, smul_mul_assoc, single_mul_single_same, single_mul_single_same, one_mul] at e
    change F _ - c • _ = F _ - c • _
    simp only [LinearMap.id_apply, F]
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    simpa only [add_comm, add_left_comm, add_assoc] using e
  have hd : D q = 0 := by
    have heq : ∀ i j, D (single i j (q i j)) =
        if i = j then q i i • D (single a a 1) else 0 := by
      intro i j
      by_cases h : q i j = 0
      · by_cases hij : i = j
        · subst j; simp [h]
        · simp [h, hij]
      obtain ⟨hi, hj⟩ := hq i j h
      rw [show single i j (q i j) = q i j • single i j (1 : ℂ) by
        rw [smul_single, smul_eq_mul, mul_one], map_smul]
      by_cases hij : i = j
      · subst j; rw [hD i hi, ite_eq_left rfl]
      · rw [ite_eq_right hij]
        change q i j • (F _ - c • _) = 0
        rw [hF hi hj hij, LinearMap.id_apply, sub_self, smul_zero]
    rw [matrix_eq_sum_single q, map_sum]
    simp only [map_sum, heq, sum_ite_eq, mem_univ, ite_true, ← sum_smul]
    change trace q • _ = _
    rw [ht, zero_smul]
  exact sub_eq_zero.mp hd

end Kpz.Graded
