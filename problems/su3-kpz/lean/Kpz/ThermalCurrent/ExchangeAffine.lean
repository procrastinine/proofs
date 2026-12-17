import Kpz.ThermalCurrent.AffineTransport
import Kpz.ThermalCurrent.ExchangeTransport

/-!
# Passing bonds on the defining and exterior-power representations

The local test may be checked on a single direction when invariance
is given. Transport then holds for the image of every nonzero
traceless Hermitian generator, even when it is different from the
one used in the test.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {F : LaxData S ι}
  {a z : ℝ} {v y : Fin N → ℝ}

variable {n m : ℕ} {G : LieAlg N} {q : One d} {σ : ℝ} {D : Rep G (Fin d)}

theorem defining_transport_of_test [NeZero d] {η : Bond d} {k : Two d}
    (hd : 2 ≤ d) (hD : IsDefiningRep D) (he : η.h = toCfg k)
    (hi : Invariant D k) (hy : y ≠ 0) (hσ : σ ≠ 0) (hk : Test D k σ (D.act y))
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) :
    ThreeHalves η q β := by
  let S := fundSetting G D hd
  have hS : IsDefiningSU S := hD
  obtain ⟨v,hv⟩ := Profile.Scatter.exists_site_charge hS hh ht
  rw [← hv] at hn ⊢
  refine (defining_thermal hS rfl).transport_of_test hy ?_ he hi hy hσ hk hn β
  change Test S.V S.h (2/2) (S.V.act y)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact defining_test hS rfl y

theorem exterior_transport_of_test [NeZero n] {η : Bond n} {k : Two n}
    (w : Fin n ≃ WIdx d m) (ha : 1 ≤ m) (had : m+1 ≤ d) (hD : IsDefiningRep D)
    (he : η.h = toCfg k) (hi : Invariant (wedgeRep w D (by omega) hD) k)
    (hy : y ≠ 0) (hσ : σ ≠ 0)
    (hk : Test (wedgeRep w D (by omega) hD) k σ ((wedgeRep w D (by omega) hD).act y))
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) :
    ThreeHalves η (wedgeOf w q) β := by
  have hd : 2 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨v,hv⟩ := Profile.Scatter.exists_site_charge (fund_isDefiningSU hd hD) hh ht
  have hv' : v ≠ 0 := fun h => hn (by rw [← hv,h,Rep.act_zero])
  let W := wedgeSetting w D hd ha had hD
  have hW : ∀ b, W.V.T b = wedgeOf w (D.T b) := fun b => rfl
  have eq : W.V.act v = wedgeOf w q := (wedge_act (S := W) D w hW v).trans (congrArg _ hv)
  rw [← eq]
  have hf := exterior_thermal (W:=W) D hd hD w ha had hW rfl
  refine hf.transport_of_test hy ?_ he hi hy hσ hk (W.V.act_ne_zero W.cV_pos _ hv') β
  change Test W.V W.h (2/2) (W.V.act y)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact exterior_test (S:=W) D w ha had hD hW rfl y

end Kpz.ThermalCurrent
