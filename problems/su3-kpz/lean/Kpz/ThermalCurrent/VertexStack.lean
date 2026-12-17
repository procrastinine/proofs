import Kpz.ThermalCurrent.VertexSpectator

/-!
# Averaging one new register in a stack

The register coefficients have the same commutator bound after
tensoring with the identity on the old stack.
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

def through (R : Gate α d) (X : Joint γ d n) : Joint (α × γ) d n :=
  (eA2 γ R.Ug)ᴴ * eB2 α X * eA2 γ R.Ug

theorem through_add (R : Gate α d) (X Y : Joint γ d n) :
    through R (X+Y) = through R X + through R Y := by
  simp only [through,map_add, Matrix.mul_add, Matrix.add_mul]

theorem through_sub (R : Gate α d) (X Y : Joint γ d n) :
    through R (X-Y) = through R X - through R Y := by
  simp only [through,map_sub, Matrix.mul_sub, Matrix.sub_mul]

theorem through_sum {ι : Type} (R : Gate α d) (s : Finset ι) (X : ι → Joint γ d n) :
    through R (∑ a ∈ s, X a) = ∑ a ∈ s, through R (X a) := by
  simp only [through,map_sum,Finset.mul_sum,Finset.sum_mul]

theorem through_tensor (R : Gate α d) (B : Matrix γ γ ℂ) (Y : Obs d n) :
    through R (auxHom γ _ B * siteHom γ _ Y) =
      auxHom (α × γ) _ (siteHom α γ B) *
        eA2 γ (R.Ugᴴ * siteHom α _ Y * R.Ug) := by
  rw [through,map_mul,eB2_aux,eB2_site,← eA2_conjTranspose,← Matrix.mul_assoc,
    (commute_eA2 R.Ugᴴ B).eq,map_mul,map_mul,eA2_site]
  simp only [Matrix.mul_assoc]

theorem through_eq (R : Gate α d) (X : Joint γ d n) :
    path (fun i : Fin n => eA2 γ (R.Rg i)) univ (Real.pi/2) (eB2 α X) = through R X := by
  simp only [path,product,Fin.sort_univ,at_half,through,Gate.Ug,lI,map_list_prod,List.map_map,
    Function.comp_def]

theorem lift_valid {i : Fin n} (h : Valid (R.Rg i)) :
    Valid (eA2 γ (R.Rg i)) := by
  constructor
  · rw [← eA2_conjTranspose,h.1,map_neg]
  · rw [← eA2_conjTranspose,← map_mul,h.2,map_one]

theorem LinearGate.lift {Z : Fin n → Joint α d n} (h : LinearGate V H c Z) (γ : Type)
    [Fintype γ] [DecidableEq γ] :
    LinearGate V (fun a => auxHom α γ (H a)) c (fun i => eA2 γ (Z i)) := by
  intro i
  simp only [h i,map_add,map_smul,map_one,map_sum,map_mul,eA2_aux,eA2_site]

theorem lift_comm (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (a b : Fin N) :
    ‖adM (auxHom α γ (H a)) (auxHom α γ (H b))‖ ≤ ε := by
  rw [ad_apply,← map_mul,← map_mul,← map_sub]
  exact (norm_register _).trans (hc a b)


variable [NeZero d] [Nonempty α] [Nonempty γ]

theorem through_bound (R : Gate α d) (X : Joint γ d n) : ‖through R X‖ ≤ ‖X‖ := by
  have hu : (eA2 γ (R.Ug (r:=n)))ᴴ * eA2 γ R.Ug = 1 := by
    rw [← eA2_conjTranspose,← map_mul,R.Ug_unitary.1,map_one]
  exact (sandwich_norm hu (eB2 α X)).trans (norm_eB2 α X)

theorem through_change (h : LinearGate V H c (R.Rg (r:=n)))
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : Block.SpinInvariant V P)
    (hz : ∀ i : Fin n, Valid (R.Rg i)) (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (X : Joint γ d n) :
    ‖contract P (through R X) - siteHom α γ (contract P X)‖ ≤
      (3 * Real.pi / 2 * (cost V)^2 * (n:ℝ)^2 * ε) * ‖X‖ := by
  rw [← through_eq,← contract_eB2]
  exact ((h.lift γ).expectation hp hn hs (fun i => lift_valid (hz i)) hε
    (lift_comm hc) (fun _ => commute_eB2 X _)).trans
    (mul_le_mul_of_nonneg_left (norm_eB2 _ _) (by positivity))

end Turn
end Kpz.ThermalCurrent
