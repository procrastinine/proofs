import Kpz.ThermalCurrent.VertexPrefix
import Kpz.ThermalCurrent.VertexFamily

/-!
# A single bond through a sweep

Only two consecutive gates contribute to the commutator with a
nearest-neighbor bond. The Sutherland identity bounds that local
commutator uniformly in the length of the containing interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {c : ℂ} {H : Fin N → Matrix α α ℂ}
    {ε : ℝ} {P : Obs d n} {X : Joint γ d n}

variable [NeZero d] [Nonempty α] {η : Bond d}

theorem bond_change (R : Gate α d) {x : ℕ} (hx : x+2 ≤ n)
    (hb : ‖adM (siteHom α _ (padL d 0 n x 2 η.h))
      (R.Rg ⟨x+1, hx⟩ * R.Rg ⟨x, by omega⟩)‖ ≤ ε) :
    ‖R.Ugᴴ * siteHom α _ (padL d 0 n x 2 η.h) * R.Ug -
      siteHom α _ (padL d 0 n x 2 η.h)‖ ≤ ε := by
  let M := siteHom α _ (padL d 0 n x 2 η.h)
  have hc (j : Fin n) (hj : j.val ≠ x) (hj' : j.val ≠ x+1) :
      Commute M (R.Rg j) ∧ Commute M (R.Rg j)ᴴ := by
    have h := R.comm_bond_Rg η 0 x j hj hj'
    rw [Bond.bondF,dite_eq_left (by omega), sub_zero,zero_add,Int.toNat_natCast] at h
    exact h
  have hp := R.commute_Uk x (x:=M) fun j hj => hc j (by omega) (by omega)
  rw [trim R hx (Y:=M) (fun i hi => (hc i (by omega) (by omega)).1)]
  refine (sandwich_ad (R.Uk_unitary _).1 _).trans ?_
  rw [R.Uk_succ hx,R.Uk_succ (show x < n by omega),← Matrix.mul_assoc,ad_mul,
    ad_eq_zero hp.1.eq,Matrix.mul_zero,add_zero]
  exact (norm_mul_le _ _).trans (by rw [norm_unitary (R.Uk_unitary _).1,mul_one]; exact hb)


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s)

omit [NeZero d] in
theorem suth_zero (h₂ : F.R2) :
    let D := (laxGate F h₁ s hs 0).R
    Complex.I • (emb23 S.h * (emb13 (κ := Fin d) D * emb12 (κ' := Fin d) D)
        - (emb13 (κ := Fin d) D * emb12 (κ' := Fin d) D) * emb23 S.h)
      = (scale F s : ℂ) • (emb12 (κ' := Fin d) D - emb13 (κ := Fin d) D) := by
  have he : F.R s 0 = (scale F s : ℂ) • F.L s 0 := by
    simp [scale,LaxData.R]
  dsimp only
  rw [laxGate_R,he,emb12_smul',emb13_smul',smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,← smul_sub,
    ← smul_sub,smul_comm Complex.I,smul_comm Complex.I,h₂ s hs 0,← smul_sub]

theorem lax_bond [Nonempty (ι s)] (he : η.h = toCfg S.h) (h₂ : F.R2)
    {x : ℕ} (hx : x+2 ≤ n) :
    let U := (laxGate F h₁ s hs 0).Ug (r:=n)
    let M := siteHom (ι s) _ (padL d 0 n x 2 η.h)
    ‖Uᴴ * M * U - M‖ ≤ 2 * scale F s := by
  let R := laxGate F h₁ s hs 0
  have hc : 0 ≤ scale F s := by unfold scale; positivity
  refine bond_change (η:=η) R hx ?_
  have ht := R.suth_frame η he (suth_zero F h₁ hs h₂) 0 hx
  rw [Bond.bondF,dite_eq_left (by omega), sub_zero,zero_add, Int.toNat_natCast] at ht
  have he' := congrArg norm ht
  rw [norm_smul,Complex.norm_I,one_mul,norm_smul,Complex.norm_of_nonneg hc] at he'
  refine he'.le.trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc).trans_eq ?_
  rw [norm_unitary (R.Rg_unitary _).1,norm_unitary (R.Rg_unitary _).1]
  ring

end Turn
end Kpz.ThermalCurrent
