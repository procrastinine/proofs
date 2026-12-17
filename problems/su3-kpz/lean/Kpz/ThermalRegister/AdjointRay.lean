import Kpz.ThermalRegister.TopWedge
import Kpz.ThermalRegister.PositiveGrade
import Kpz.ThermalRegister.PowerConstruction

/-!
# Constructing an auxiliary ray without a fundamental realization

The top exterior power of the positive grade in the adjoint module
contains a highest line of weight (C_adj/2)ω. The coefficient is a
positive integer by the root string argument. This constructs all
multiples along a fixed arithmetic progression from the physical
root basis alone.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
variable [NeZero d] {B : Rep S.𝔤 (Fin N)} {A : Rep S.𝔤 (Fin n)}
  {U : RootBasis A L J} {M : One N} {v : Fin N → ℂ}

variable [Nonempty J]

lemma grade_index (H : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2) :
    ∃ r : ℕ, 0 < r ∧ (r:ℝ) = S.𝔤.Cadj/2 := by
  obtain ⟨i,hi,hn⟩ := hl
  have hv (j : J) :
      ∃ k : ℕ, (U.rootWeight j ⬝ᵥ ω)*(U.rootWeight j ⬝ᵥ U.rootWeight i) = k := by
    rw [dotProduct_comm _ ω]
    rcases hc j with hj|hj
    · exact ⟨0,by rw [hj,zero_mul,Nat.cast_zero]⟩
    rw [hj,one_mul,dotProduct_comm]
    exact grade_integral H hc i j hi hj hn
  choose k hk using hv
  have he := full_killing H hw ω (U.rootWeight i)
  rw [hi,mul_one,leviKilling] at he
  simp only [hk] at he
  have hm : ((∑ j, k j:ℕ):ℝ) = S.𝔤.Cadj/2 := by
    rw [Nat.cast_sum]
    linarith
  exact ⟨_,Nat.cast_pos (α:=ℝ) |>.mp (by rw [hm]; exact half_pos S.𝔤.Cadj_pos),hm⟩

theorem grade_wedge (H : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1) :
    Realizes U ((S.𝔤.Cadj/2) • ω) := by
  let B := adjointRep S
  let x := direction U ω
  have hb : IsAdjoint B := adjointRep_isAdjoint S
  have hx : A.act x = U.linearH ω := direction_act U H.positive.ne' ω
  have hW : B.act x * B.act x * B.act x = B.act x := by
    rw [adjoint_act hb]
    exact grade_cubic H.positive.ne' hx hc
  obtain ⟨m,F,Z,hn,hh,ha,hz⟩ :=
    top_wedge (posGrade_herm (B.act_herm x)) (posGrade_idem hW)
  let T := fun b => F (B.T b)
  have hT : HasBrackets S.𝔤 T := by
    intro b c
    change adM (F (B.T b)) (F (B.T c)) = _
    rw [ha,ad_apply,B.comm,map_smul,map_sum]
    simp only [map_smul,T]
  have hL (u : Fin N → ℂ) : ∑ b, u b • T b = F (B.lc u) := by
    simp only [T,B.lc_apply,map_sum,map_smul]
  refine power_of_action H.positive.ne' (fun b => hh _ (B.herm b)) hT hn ?_ ?_
  · intro a
    rw [hL,hz _ (posGrade_invariant hW (posGrade_cartan H.positive.ne' hx hb a)),
      posGrade_trace_cartan H hw hx hb]
    rfl
  intro j
  rw [hL,hz _ (posGrade_root H.positive.ne' hx hc hb j),
    posGrade_trace_root H.positive.ne' hx hb,zero_smul]

theorem adjoint_ray (H : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2) :
    ∃ r : ℕ, 0 < r ∧ (r:ℝ) = S.𝔤.Cadj/2 ∧
      ∀ s : ℕ, 1 ≤ s → Realizes U (((r*s:ℕ):ℝ) • ω) := by
  obtain ⟨r,hr,he⟩ := grade_index H hw hc hl
  refine ⟨r,hr,he,fun s hs => ?_⟩
  rw [Nat.cast_mul,he,mul_comm,← smul_smul]
  exact (grade_wedge H hw hc).powers H.positive.ne' s hs

theorem adjoint_realizations (H : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2) :
    ∃ f : ℕ → ℕ, BoundedGaps f ∧
      ∀ᶠ s : ℕ in Filter.atTop, Realizes U ((f s:ℝ) • ω) := by
  obtain ⟨r,hr,_,hp⟩ := adjoint_ray H hw hc hl
  refine ⟨_,BoundedGaps.multiples hr,?_⟩
  filter_upwards [Filter.eventually_ge_atTop r] with s hs
  exact hp _ ((Nat.le_div_iff_mul_le hr).mpr (by simpa using hs))

end Kpz.ThermalRegister.Casimir
