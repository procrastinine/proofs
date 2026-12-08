import Kpz.LaxFamily.PermCoherent
import Kpz.LaxFamily.PermInterchange
import Kpz.LaxFamily.PermSectors
import Kpz.LaxFamily.ChargeConj

/-!
# The permutation chain is a two-eigenvalue Lax family

The permutation chain as the first example of def:lax-family (after its definition): for the defining
representation of `SU(d)`, `d ≥ 2`, with the swap bond `h = P` and a nonzero real charge,
`Aux_s = Sym^s ℂ^d` with `κ_X = 2`, `c_s = s/d - (s-1)/2`, `W_s = (s+1)²/4` is a two-eigenvalue Lax
family, with `κ = 1` and `γ_s = s(s+d)/(d+1)`. The conditions are proved in

* (R1), (R2), (R8): `Kpz.LaxFamily.PermLax`;
* (R3): `Kpz.LaxFamily.PermInterchange`;
* (R4): `Kpz.LaxFamily.PermCoherent`;
* (R5): `Kpz.LaxFamily.PermSectors`;
* (R6): `Kpz.LaxFamily.PermReal` for a diagonal charge, and `Kpz.LaxFamily.ChargeConj` for the
  reduction of a general charge to a diagonal one (`exists_conj_diag`, `IsLaxFamily.of_conj`);
* (R7): `Kpz.LaxFamily.PermFresh`.
-/

noncomputable section

namespace Kpz.LaxFamily

open Kpz.Lax

/-- **The permutation chain is a two-eigenvalue Lax family** (the permutation-chain example after def:lax-family). -/
theorem permLaxFamily : PermLaxFamily := by
  intro d N S hS hP y hy
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exact absurd (funext fun b => Fin.elim0 b) hy
    · exact h
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  obtain ⟨γ, y', hyy, hdiag, -⟩ := exists_conj_diag S.V hS.2.2 S.cV_pos.ne' S.V hy
  refine ⟨fun s => SymIdx d s, inferInstance, inferInstance, permData S hS,
    IsLaxFamily.of_conj γ hyy
      ⟨by show (0 : ℝ) < 2; norm_num, perm_R1 hS, perm_R2 hS hP, perm_R3 hS, perm_R4 hS hN,
        perm_R5 hS, perm_R6 hS hN hP y' hdiag, perm_R7 hS hN, perm_R8 hS hN⟩,
    fun s => Kpz.Inputs.symIdx_card S.two_le s, rfl, fun _ => rfl, fun _ => rfl,
    permData_κ hS hN, permData_γ hS hN⟩

end Kpz.LaxFamily
