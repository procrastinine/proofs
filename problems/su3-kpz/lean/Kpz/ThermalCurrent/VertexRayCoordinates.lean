import Kpz.ThermalCurrent.VertexRootLevels

/-!
# The coordinate box for powers on the same ray

The grade of a tuple is its total number of steps. Although several
tuples can have the same grade, an edge of the tensor graph changes
a single coordinate by one. This gives the required estimates using
only the finite coordinate box of the smaller factor.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace SameRay

variable {L I : Type} [Fintype L] [Fintype I]
    {ω ρ : L → ℝ} {Γ : LongRoots I L}

variable {p : ℕ}


abbrev Box (I : Type) (p : ℕ) := I → Fin (p+1)

def width (I : Type) [Fintype I] (p : ℕ) := (p+1)^Fintype.card I + p * Fintype.card I

def level (z : Box I p) := ∑ i, (z i).val

def weight (Γ : LongRoots I L) (ω : L → ℝ) (z : Box I p) :=
  (p:ℝ) • ω - Γ.lower (fun i => (z i).val)

def shift (Γ : LongRoots I L) (ω ρ : L → ℝ) (z : Box I p) :=
  (rootCasimir ρ (weight Γ ω z) - rootCasimir ρ ((p:ℝ) • ω)) / 2

open scoped Classical in
def radius (Γ : LongRoots I L) (ω ρ : L → ℝ) (p : ℕ) :=
  ∑ z : Box I p, |shift Γ ω ρ z|

lemma positive (Γ : LongRoots I L) (ω ρ : L → ℝ) (p : ℕ) :
    0 ≤ radius Γ ω ρ p := by
  classical
  exact sum_nonneg (fun _ _ => abs_nonneg _)

lemma level_bound (z : Box I p) : level z ≤ width I p := by
  refine (sum_le_sum (s:=univ) (f:=fun i => (z i).val) (g:=fun _ => p)
    (fun i _ => Nat.le_of_lt_succ (z i).isLt)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul,mul_comm]
  exact Nat.le_add_left ..

lemma card {F : Type} [Fintype F] (e : F ↪ Box I p) : Fintype.card F ≤ width I p := by
  classical
  exact (Fintype.card_le_of_injective _ e.injective).trans (by
    change Fintype.card (I → Fin (p+1)) ≤ _
    rw [Fintype.card_fun,Fintype.card_fin]; exact Nat.le_add_right ..)

lemma step {x y : Box I p} {i : I}
    (he : UnitStep (fun l => (x l).val) (fun l => (y l).val) i) :
    level x = level y + 1 := by
  classical
  unfold level
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun l => (y l).val) (mem_univ i)]
  have he' : ∑ j ∈ univ.erase i, (x j).val = ∑ j ∈ univ.erase i, (y j).val :=
    sum_congr rfl fun j hj => he.2 j (mem_erase.mp hj).1
  rw [show (x i).val = (y i).val + 1 from he.1,he']
  omega

lemma direction (h : ∀ i, ω ⬝ᵥ Γ.γ i = 1) (z : Box I p) :
    ω ⬝ᵥ ((p:ℝ) • ω - weight Γ ω z) = (level z:ℝ) := by
  rw [weight,sub_sub_cancel]
  simp only [LongRoots.lower,dotProduct_sum,dotProduct_smul,h,smul_eq_mul,mul_one,level,
    Nat.cast_sum]

lemma deviation (h : ∀ i, ω ⬝ᵥ Γ.γ i = 1) (ρ : L → ℝ) (s p : ℕ)
    (z : Box I p) (C : ℝ) :
    |(rootCasimir ρ ((s:ℝ) • ω + weight Γ ω z)-C)/2 -
      ((rootCasimir ρ ((s:ℝ) • ω + (p:ℝ) • ω)-C)/2 - (s:ℝ)*level z)| ≤
      radius Γ ω ρ p := by
  classical
  have he := direction h z
  rw [dotProduct_sub] at he
  rw [rootCasimir_translate,rootCasimir_translate,← he,show
    (rootCasimir ρ ((s:ℝ) • ω) + 2*s*(ω ⬝ᵥ weight Γ ω z) +
      rootCasimir ρ (weight Γ ω z) - C)/2 -
      ((rootCasimir ρ ((s:ℝ) • ω) + 2*s*(ω ⬝ᵥ ((p:ℝ) • ω)) +
      rootCasimir ρ ((p:ℝ) • ω) - C)/2 -
      s*(ω ⬝ᵥ ((p:ℝ) • ω) - ω ⬝ᵥ weight Γ ω z)) = shift Γ ω ρ z by
      rw [shift]; ring]
  exact single_le_sum (s:=univ) (f:=fun x : Box I p => |shift Γ ω ρ x|)
    (fun _ _ => abs_nonneg _) (mem_univ z)

end SameRay
end Kpz.ThermalCurrent
