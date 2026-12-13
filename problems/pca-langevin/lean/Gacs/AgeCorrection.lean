import Gacs.ClassicalFlow
import Gacs.ReturnWeight

/-!
# A first-order correction on arbitrary strings

While there is a single difference, a clock either suppresses it or
commutes with the flip. This identifies the exact residual of the
Poisson approximation, including during a change of phase.
-/

open Finset

noncomputable section

namespace Gacs.Readout

variable {X Y I R : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype R]
  [DecidableEq I] [DecidableEq R]

def extend (B : X → Vec Y) : Vec X →ₗ[ℂ] Vec Y where
  toFun u := ∑ x, u x • B x
  map_add' u v := by simp [add_smul, sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, mul_smul]

@[simp] theorem extend_atom (B : X → Vec Y) (x : X) : extend B (atom x) = B x := by
  simp [extend, atom, Pi.single_apply]

namespace Model

variable (m : Model X I R) {r : ℝ}

def includeDiag : Vec X →ₗ[ℂ] State X I := extend plain

def tangent : Vec X →ₗ[ℂ] State X I := extend fun x => ∑ i, m.first i x

def dressed (h r : ℝ) : Vec X →ₗ[ℂ] State X I := includeDiag + (h/r) • m.tangent

def compatible := ∀ i j, j ∈ m.keep {i} → ∀ x,
  m.write j (m.flip i x) = m.flip i (m.write j x)

omit [Fintype I] in
@[simp] theorem include_atom (x : X) :
    includeDiag (I := I) (atom x) = plain x := extend_atom _ _

omit [DecidableEq R] in
@[simp] theorem tangent_atom (x : X) :
    m.tangent (atom x) = ∑ i, m.first i x := extend_atom _ _

omit [DecidableEq R] in
theorem read_dressed (h r : ℝ) (v : Vec X) :
    read (m.dressed h r v) = v := by
  rw [← atom_decomp v]
  simp only [map_sum,map_smul,dressed,LinearMap.add_apply,LinearMap.smul_apply,
    include_atom,tangent_atom,map_add,LinearMap.map_smul_of_tower,first_eq,map_sub,
    plain,read_atom]
  simp

omit [DecidableEq R] in
theorem ideal_embed (x : X) : m.ideal (plain x) = includeDiag (jumps m.write (atom x)) := by
  rw [plain,ideal_atom,jump,jumps_eq,map_sub,map_sum,LinearMap.map_smul_of_tower]
  simp only [m.all,include_atom,plain]

omit [DecidableEq R] in
theorem ideal_first (hr : m.Reads r) (hc : m.compatible) (x : X) (i : I) :
    m.ideal (m.first i x) =
      (∑ j ∈ m.keep {i}, (m.first i (m.write j x) - m.first i x)) -
        r • m.first i x := by
  have hj : (-Complex.I) • (m.jump ({i},m.flip i x) - m.jump ({i},x)) =
      ∑ j ∈ m.keep {i}, m.first i (m.write j x) := by
    simp only [jump, ← sum_sub_distrib,Finset.smul_sum,first_eq]
    apply sum_congr rfl
    intro j hj
    rw [hc i j hj]
  have hk : (Fintype.card R : ℝ) = ((m.keep {i}).card : ℝ) + r := by
    have h := hr.one i
    unfold loss at h
    linarith
  rw [first_eq, map_smul,map_sub,ideal_atom,ideal_atom,sub_sub_sub_comm,
    ← smul_sub,smul_sub,hj,smul_comm,← first_eq,hk,add_smul,
    sum_sub_distrib,sum_const,Nat.cast_smul_eq_nsmul]
  abel

/-- Clocks reading the single difference. Only ones that change a
spin contribute to this vector. -/
def activePart (x : X) : State X I :=
  ∑ i, ∑ j ∈ univ \ m.keep {i}, (m.first i (m.write j x) - m.first i x)

def remaining (x : X) : State X I :=
  ∑ i, (m.field (m.first i x) - (2:ℝ) • (plain (m.flip i x) - plain x))

theorem ideal_tangent (hr : m.Reads r) (hc : m.compatible) (x : X) :
    m.ideal (m.tangent (atom x)) =
      m.tangent (jumps m.write (atom x)) - m.activePart x - r • m.tangent (atom x) := by
  rw [tangent_atom,map_sum,jumps_atom,map_sum,activePart]
  simp only [map_sub,tangent_atom,← sum_sub_distrib,Finset.smul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i =>
    m.first i (m.write j x) - m.first i x),← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [m.ideal_first hr hc,← sum_sdiff (subset_univ (m.keep {i}))
    (f := fun j => m.first i (m.write j x) - m.first i x)]
  abel

omit [DecidableEq R] in
theorem field_tangent (x : X) : m.field (m.tangent (atom x)) =
    m.remaining x + (2:ℝ) • includeDiag (jumps m.flip (atom x)) := by
  rw [tangent_atom,map_sum,remaining,jumps_atom,map_sum,Finset.smul_sum]
  simp only [map_sub,include_atom,← sum_add_distrib,sub_add_cancel]

def error (h r : ℝ) : Vec X →ₗ[ℂ] State X I :=
  (m.dressed h r).comp (m.classical (2*h^2/r)) -
    (m.generator h).comp (m.dressed h r)

theorem error_atom (h : ℝ) (hr : m.Reads r) (hc : m.compatible) (x : X) :
    m.error h r (atom x) =
      (h/r) • m.activePart x - (h^2/r) • m.remaining x +
      (2*h^3/r^2) • m.tangent (jumps m.flip (atom x)) := by
  have hf : m.field (plain x) = m.tangent (atom x) := by
    rw [plain,field_atom,tangent_atom]
    rfl
  simp only [error,LinearMap.sub_apply,LinearMap.comp_apply,dressed,LinearMap.add_apply,
    LinearMap.smul_apply, classical, generator, map_add, LinearMap.map_smul_of_tower,include_atom,
    ideal_embed,hf,m.ideal_tangent hr hc,field_tangent]
  have hn := hr.positive.ne'
  rw [smul_sub, smul_smul (h/r) r, div_mul_cancel₀ _ hn]
  module

end Model

namespace Spins

variable {S : Type*} [Fintype S] [DecidableEq S] (s : Spins S I)

omit [Fintype I] [DecidableEq I] in
theorem compatible : s.model.compatible := by
  intro i j hj x
  have he : ∀ y ∈ s.inputs j, s.flip i x y = x y := by
    intro y hy
    have hh := (s.kept _ _).mp hj y hy
    simp only [mask_singleton, decide_eq_false_iff_not] at hh
    simp [flip,hh]
  have h₀ := s.local_rule _ _ _ he
  have h₁ := (s.kept _ _).mp hj _ (s.center _)
  simp only [mask_singleton,decide_eq_false_iff_not] at h₁
  change s.write j (s.flip i x) = s.flip i (s.write j x)
  funext y
  by_cases hy : y = j
  · subst y; simp only [write,Function.update_self,h₀]; simp [flip,h₁]
  · simp [write,flip,hy]

end Spins
end Gacs.Readout
