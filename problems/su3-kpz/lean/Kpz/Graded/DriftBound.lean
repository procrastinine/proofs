import Kpz.Graded.Row

/-!
# A uniform commutator estimate for the graded row

The scalar multiple of the gate in its rapidity derivative drops out of
the two-site identity. The remaining terms are unitary matrices times
the normalization factor. All other sites act by isometries.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.LaxFamily

namespace Kpz.Graded

variable {d L : ℕ} [NeZero d] (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ)

lemma hn_sub_le {α : Type} [Fintype α] [DecidableEq α] (X Y : Matrix α α ℂ) :
    hn (X - Y) ≤ hn X + hn Y := by
  rw [sub_eq_add_neg]
  exact (hn_add_le _ _).trans_eq (congrArg (hn X + ·) (hn_neg _))

omit [NeZero d] in
lemma sign_th_unitary (j : Fin L) : thA j (signM odd s) * (thA j (signM odd s))ᴴ = 1 := by
  rw [← thA_conjTranspose, signM_star, ← map_mul, signM_sq, map_one]

lemma nc_le (hs : 1 ≤ s) : ‖nc s s‖ ≤ (s : ℝ)⁻¹ := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [nc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (inv_le_inv₀ (by have := wt_pos s s; positivity) hs').mpr
    ((Real.le_sqrt (by positivity) (wt_pos _ _).le).mpr (wt_self hs).1)

abbrev Joint (α : Type) (d L : ℕ) := Matrix (α × Cfg d L) (α × Cfg d L) ℂ

lemma drift_pair {o : ℕ} (hL : o + 2 ≤ L) (hs : 1 ≤ s) (b : ℤ)
    (X : Joint (Sec odd s) d L) :
    let G := gate odd s s
    let H := siteHom (Sec odd s) (Cfg d L) ((bond odd).bondF b L (b + o))
    let U := G.Rg (⟨o + 1, hL⟩ : Fin L) * G.Rg ⟨o, by omega⟩
    hn (X * (H * U - U * H)) ≤ (2 / s : ℝ) * hn X := by
  let G := gate odd s s
  let i : Fin L := ⟨o, by omega⟩
  let j : Fin L := ⟨o+1, hL⟩
  have e := G.drift_frame (bond odd) rfl (sutherland odd s s) b hL
  have hD (k : Fin L) : thA k (gateD odd s s) =
      nc s s • thA k (signM odd s) - ((s * (wt s s)⁻¹ : ℝ) : ℂ) • G.Rg k := by
    rw [gateD, map_sub, map_smul, map_smul]; rfl
  have e' : G.Rg j * thA i (gateD odd s s) - thA j (gateD odd s s) * G.Rg i =
      nc s s • (G.Rg j * thA i (signM odd s) - thA j (signM odd s) * G.Rg i) := by
    rw [hD, hD, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_sub]
    abel
  dsimp only
  have he := congrArg (fun Z => hn (X * Z)) e
  rw [mul_smul_comm, hn_smul, Complex.norm_I, one_mul, e', mul_smul_comm, hn_smul,
    Complex.ofReal_neg, Complex.ofReal_one, norm_neg, norm_one, one_mul,
    mul_smul_comm, hn_smul] at he
  rw [he, div_eq_mul_inv, mul_sub, ← mul_assoc X (G.Rg j), ← mul_assoc X (thA j _)]
  refine (mul_le_mul_of_nonneg_left (hn_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [hn_mul_unitary_right (sign_th_unitary odd s i), hn_mul_unitary_right (G.Rg_unitary j).2,
    hn_mul_unitary_right (G.Rg_unitary i).2, hn_mul_unitary_right (sign_th_unitary odd s j)]
  nlinarith [mul_le_mul_of_nonneg_right (nc_le s hs) (hn_nonneg X)]

lemma drift_row {o : ℕ} (hL : o + 2 ≤ L) (hs : 1 ≤ s) (b : ℤ)
    (X : Joint (Sec odd s) d L) :
    let G := gate odd s s
    let H := siteHom (Sec odd s) (Cfg d L) (padL d b L o 2 (bond odd).h)
    hn (X * (H * G.Ug - G.Ug * H)) ≤ (2 / s : ℝ) * hn X := by
  let G := gate odd s s
  let H := siteHom (Sec odd s) (Cfg d L) ((bond odd).bondF b L (b + o))
  have hu (j : Fin L) (h : j.val ≠ o) (h' : j.val ≠ o+1) : Commute H (G.Rg j) :=
    (G.comm_bond_Rg (bond odd) b o j h h').1
  have h : ∀ k : ℕ, o + 2 ≤ k → k ≤ L → ∀ Y : Joint (Sec odd s) d L,
      hn (Y * (H * G.Uk k - G.Uk k * H)) ≤ (2 / s : ℝ) * hn Y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _ Y
      have h0 : Commute H (G.Uk o) :=
        (G.commute_Uk o (fun j hj => G.comm_bond_Rg (bond odd) b o j (by omega) (by omega))).1
      rw [G.Uk_succ hL, G.Uk_succ (by omega), ← mul_assoc (G.Rg _) (G.Rg _) (G.Uk o), mul_assoc _ (G.Uk o) H, ← h0.eq,
        ← mul_assoc H _ (G.Uk o), ← mul_assoc _ H (G.Uk o), ← sub_mul, ← mul_assoc Y, hn_mul_unitary_right (G.Uk_unitary o).2]
      exact drift_pair odd s hL hs b Y
    | succ k hk ih =>
      intro hkL Y
      let j : Fin L := ⟨k, hkL⟩
      rw [G.Uk_succ hkL, ← mul_assoc H, (hu j (by simp [j]; omega) (by simp [j]; omega)).eq,
        mul_assoc, mul_assoc (G.Rg j), ← mul_sub, ← mul_assoc]
      exact (ih (by omega) (Y * G.Rg j)).trans_eq (by rw [hn_mul_unitary_right (G.Rg_unitary j).2])
  dsimp only
  rw [← Gate.bondF_eq_padL (bond odd) b hL, ← G.Uk_eq_Ug]
  exact h L hL le_rfl X

end Kpz.Graded
