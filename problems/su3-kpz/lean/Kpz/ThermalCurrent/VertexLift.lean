import Kpz.ThermalCurrent.VertexSpan

/-!
# Bounds for arbitrary register coefficients

A dual family extracts each coefficient of a physical multiplet
by a partial trace. This bounds errors on the entire multiplet by
errors on the individual physical generators, independently of the
number and dimensions of spectator registers.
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

variable [NeZero d] {D T : Fin N → Obs d n} {C : ℝ}

def Dual (D T : Fin N → Obs d n) := ∀ a b, ntr (T a * D b) = if a = b then 1 else 0

omit [NeZero d] in
theorem Dual.extract (ht : Dual D T) (B : Fin N → Matrix γ γ ℂ) (a : Fin N) :
    contract 1 (siteHom γ _ (T a) * (∑ b, auxHom γ _ (B b) * siteHom γ _ (D b))) = B a := by
  rw [Finset.mul_sum,map_sum]
  have he (b : Fin N) : contract (1 : Obs d n) (siteHom γ _ (T a) *
        (auxHom γ _ (B b) * siteHom γ _ (D b))) = (if a = b then 1 else (0:ℂ)) • B b := by
    rw [← Matrix.mul_assoc,← aux_site_comm,Matrix.mul_assoc,← map_mul,contract_left,
      contract_site,Matrix.one_mul,ht a b,mul_smul_comm,Matrix.mul_one]
  simp only [he]
  simp [ite_smul]

theorem Dual.bound (ht : Dual D T) (B : Fin N → Matrix γ γ ℂ) (a : Fin N) :
    ‖B a‖ ≤ ‖T a‖ * ‖∑ b, auxHom γ _ (B b) * siteHom γ _ (D b)‖ := by
  conv_lhs => rw [← ht.extract B a]
  exact (contract_norm zero_le_one ntr_one _).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_siteHom _ _) (norm_nonneg _)))

theorem Multiplet.scatter (ht : Dual D T) (hx : Multiplet D X)
    {δ : Fin N → ℝ} (hh : ∀ a, ∃ Y : Joint α d n, Multiplet D Y ∧
      ‖R.Ugᴴ * siteHom α _ (D a) * R.Ug - Y‖ ≤ δ a) :
    ∃ Y : Joint (α × γ) d n, Multiplet D Y ∧
      ‖through R X - Y‖ ≤ (∑ a, ‖T a‖ * δ a) * ‖X‖ := by
  obtain ⟨B,rfl⟩ := hx
  choose Y hy he using hh
  refine ⟨∑ a, auxHom (α × γ) _ (siteHom α γ (B a)) * eA2 γ (Y a),
    Multiplet.sum (fun a _ => ((hy a).lift γ).left _),?_⟩
  rw [through_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [through_tensor,← Matrix.mul_sub,← map_sub]
  have hb := (norm_register (ι:=Cfg d n) (siteHom α γ (B a))).trans
    ((norm_siteHom _ _).trans (ht.bound B a))
  refine (norm_mul_le _ _).trans ((mul_le_mul hb
    ((norm_eA2 _ _).trans (he a)) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

end Turn
end Kpz.ThermalCurrent
