import Kpz.Graded.DriftBound
import Kpz.Graded.Swap
import Kpz.Graded.SiteGap
import Kpz.Rows.Symmetry

/-!
# Multiplication by a bond in the finite row

At the first site the diagonalized one-site map is exact. A bond can
be moved across the channel on either side at a cost of at most 2/s
times the Hilbert–Schmidt norm of the input.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.LaxFamily
open Kpz.Rows.Finite (ptrA_mul_siteHom)

namespace Kpz.Graded

variable {d L : ℕ} {α : Type} [Fintype α] [DecidableEq α]

lemma ptrA_thA (j : Fin L) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ptrA (thA j X) = loc j (ptrA X) := by
  ext a b
  simp only [ptrA, thA_apply, thF, loc]
  split_ifs <;> simp

lemma first_site (G : Gate α d) (hL : 1 ≤ L) (q : Matrix (Fin d) (Fin d) ℂ) :
    G.TcU (loc (⟨0,hL⟩ : Fin L) q) = loc ⟨0,hL⟩ (siteMap G q) := by
  let i : Fin L := ⟨0,hL⟩
  let X := siteHom α (Cfg d L) (loc i q)
  have h : ∀ k, 1 ≤ k → k ≤ L → (G.Uk k)ᴴ * X * G.Uk k =
      (G.Rg i)ᴴ * X * G.Rg i := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [G.Uk_succ hL, Gate.Uk, mul_one]
    | succ k hk ih =>
      intro hkL
      let j : Fin L := ⟨k,hkL⟩
      have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i,j] at this; omega
      have hc : X * G.Rg j = G.Rg j * X := (G.commute_siteHom_Rg (fun a b => loc_comm hij q _)).1.eq
      rw [G.Uk_succ hkL, conjTranspose_mul, mul_assoc, mul_assoc, ← mul_assoc X, hc,
        mul_assoc (G.Rg j), ← mul_assoc (G.Rg j)ᴴ, (G.Rg_unitary j).1, one_mul, ← mul_assoc]
      exact ih (by omega)
  rw [Gate.TcU, ← G.Uk_eq_Ug, h L hL le_rfl, siteMap_apply, ← ptrA_thA, map_mul, map_mul,
    thA_conjTranspose, thA_site]
  rfl

variable [NeZero d] (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ) [Nonempty (Sec odd s)]

lemma row_right {o : ℕ} (hL : o + 2 ≤ L) (hs : 1 ≤ s) (b : ℤ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    let T := (gate odd s s).TcU (r := L)
    let H := padL d b L o 2 (bond odd).h
    hn (T (Y * H) - T Y * H) ≤ (2 / s : ℝ) * hn Y := by
  let G := gate odd s s
  let H := padL d b L o 2 (bond odd).h
  let S := siteHom (Sec odd s) (Cfg d L)
  let X := G.Ugᴴ * S Y
  have hX : hn X = Real.sqrt (Fintype.card (Sec odd s)) * hn Y := by
    unfold X S; rw [hn_mul_unitary_left G.Ug_unitary.2, hn_siteHom]
  have e : G.TcU (Y * H) - G.TcU Y * H = ptrA (X * (S H * G.Ug - G.Ug * S H)) := by
    unfold X S Gate.TcU
    rw [map_mul, ← ptrA_mul_siteHom, ← ptrAL_apply, ← ptrAL_apply, ← ptrAL_apply,
      ← map_sub, mul_sub]
    simp only [mul_assoc]
  dsimp only
  rw [e]
  apply le_of_mul_le_mul_left _ (Gate.sqrt_card_pos (α := Sec odd s))
  exact (Gate.hn_ptrA_le _).trans ((drift_row odd s hL hs b X).trans_eq (by rw [hX, mul_left_comm]))

lemma hn_star {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : hn Xᴴ = hn X := by
  apply (sq_eq_sq₀ (hn_nonneg _) (hn_nonneg _)).mp
  rw [hn_sq, hn_sq, conjTranspose_conjTranspose, trace_mul_comm]

lemma row_left {o : ℕ} (hL : o + 2 ≤ L) (hs : 1 ≤ s) (b : ℤ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    let T := (gate odd s s).TcU (r := L)
    let H := padL d b L o 2 (bond odd).h
    hn (T (H * Y) - H * T Y) ≤ (2 / s : ℝ) * hn Y := by
  dsimp only
  rw [← hn_star, conjTranspose_sub, ← Gate.TcU_conjTranspose', conjTranspose_mul, conjTranspose_mul,
    ← Gate.TcU_conjTranspose', (placed_unitary odd hL b).1]
  exact (row_right odd s hL hs b Yᴴ).trans_eq (by rw [hn_star])

end Kpz.Graded
