import Kpz.LaxFamily.ExistsDefs
import Kpz.LaxFamily.Perm
import Kpz.LaxFamily.Wedge
import Kpz.LaxFamily.WedgeRep

/-!
# Proof of `PermLaxFamilyExists` and `WedgeLaxFamilyExists`

The settings are built from an orthonormal basis of the traceless Hermitian `d × d` matrices
(`exists_isSuBasis`): the Lie algebra `su(d)` and its defining representation (`suLieAlg`,
`suRep`), the defining site with the swap bond (`fundSetting`), and the exterior-power site with
the bond `h^{(a)}` (`wedgeSetting`). The number of generators is `d² - 1` by `IsDefiningSU.card`.
The Lax families come from `permLaxFamily` and `wedgeLaxFamily`.
-/

noncomputable section

namespace Kpz.LaxFamily

/-- For an orthonormal basis `T` of the traceless Hermitian `d × d` matrices, `N = d² - 1`. -/
lemma IsSuBasis.card_eq {N d : ℕ} {T : Fin N → Matrix (Fin d) (Fin d) ℂ} (hT : IsSuBasis T)
    (hd : 2 ≤ d) : N = d ^ 2 - 1 := by
  have h := (fund_isDefiningSU hd (suRep_isDefiningRep hT hd)).card
  have h' : N + 1 = d ^ 2 := by
    exact_mod_cast (show (N : ℝ) + 1 = (d : ℝ) ^ 2 by linarith)
  exact Nat.eq_sub_of_add_eq h'

theorem permLaxFamilyExists : PermLaxFamilyExists := by
  intro d hd
  obtain ⟨N, T, hT⟩ := exists_isSuBasis d
  obtain rfl := hT.card_eq hd
  have hS := fund_isDefiningSU hd (suRep_isDefiningRep hT hd)
  exact ⟨fundSetting (suLieAlg hT hd) (suRep hT hd) hd, hS, rfl, exists_diag hT hd,
    fun y hy => permLaxFamily d _ _ hS rfl y hy⟩

theorem wedgeLaxFamilyExists : WedgeLaxFamilyExists := by
  intro d a ha had
  have hd : 2 ≤ d := by omega
  obtain ⟨N, T, hT⟩ := exists_isSuBasis d
  obtain rfl := hT.card_eq hd
  have hD := suRep_isDefiningRep hT hd
  let w : Fin (d.choose a) ≃ WIdx d a :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])).symm
  exact ⟨wedgeSetting w (suRep hT hd) hd ha had hD, suRep hT hd, w, hD, fun b => rfl, rfl,
    exists_diag hT hd,
    fun y hy => wedgeLaxFamily d a _ _ _ (suRep hT hd) w ha had hD (fun b => rfl) rfl y hy⟩

end Kpz.LaxFamily
