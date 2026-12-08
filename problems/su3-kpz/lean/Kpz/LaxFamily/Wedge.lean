import Kpz.LaxFamily.WedgeSutherland
import Kpz.LaxFamily.WedgeInterchange
import Kpz.LaxFamily.WedgeReal
import Kpz.LaxFamily.WedgeCoherent
import Kpz.LaxFamily.WedgeSectors
import Kpz.LaxFamily.ChargeConj

/-!
# Exterior-power sites form a two-eigenvalue Lax family

thm:wedge: for `V = ∧^a ℂ^d`, `1 ≤ a ≤ d - 1`, with the bond `h^{(a)}` of
eq:wedge-bond and a nonzero real charge, the auxiliary spaces `Sym^s ℂ^d` with
`Z_s = X^{𝔤𝔩} - (s-a)/2` satisfy (R1)–(R8) with `κ_X = 2`, `W_s = (s+a)²/4`,
`κ = κ_a = a(d-a)/(d-1)` and `γ_s = s(s+d)/((d+1)κ_a)`.

The proof assembles: (R1) `wedge_R1` and (R2) `wedge_R2` (lem:wedge-sutherland), (R3) `wedge_R3`
(lem:wedge-interchange), (R4) `wedge_R4` (lem:wedge-coherent), (R5) `wedge_R5`
(lem:wedge-sector), (R6) `wedge_R6` for a charge diagonal on `ℂ^d` with the reduction of a
general charge by `SU(d)` invariance (`exists_conj_diag`, `IsLaxFamily.of_conj`), (R7) `wedge_R7` (lem:wedge-fresh) and (R8) `wedge_R8`.
-/

noncomputable section

open Kpz.Lax

namespace Kpz.LaxFamily

/-- **Exterior-power sites form a two-eigenvalue Lax family** (thm:wedge). -/
theorem wedgeLaxFamily : WedgeLaxFamily := by
  intro d a N n S D w ha had hD hV hh y hy
  have hd : 2 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ, y', hyy, hdiag, -⟩ :=
    exists_conj_diag D hD.2.2 (fundSetting S.𝔤 D hd).cV_pos.ne' S.V hy
  refine ⟨fun s => SymIdx d s, inferInstance, inferInstance, wedgeData D hd hD a,
    IsLaxFamily.of_conj γ hyy
      ⟨by show (0 : ℝ) < 2; norm_num, wedge_R1 D hd hD w hV, wedge_R2 D hd hD w hV hh (by omega),
        wedge_R3 D hd hD w hV, wedge_R4 D hd hD w hV ha had, wedge_R5 D hd hD w hV ha had,
        wedge_R6 D hd hD w hV hh (by omega) y' hdiag, wedge_R7 D hd hD w hV ha had,
        wedge_R8 D hd hD w hV ha had⟩,
    fun s => Kpz.Inputs.symIdx_card hd s, rfl, fun _ => rfl, fun _ => rfl,
    wedge_κ D hd hD w hV ha had, fun s => wedge_γ D hd hD w hV ha had s⟩

end Kpz.LaxFamily
