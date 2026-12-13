module

public import Squeezing.QuarticThermalRare
public import Squeezing.QuarticThermalProjectorRank
public import Squeezing.QuarticThermalShiftModel
public import Squeezing.QuarticThermalDefect

@[expose] public section

/-!
# The thermal probability of the symmetric subspace

For signed exchange admitting a favorable cut, the symmetric subspace
has exponentially little Gibbs weight. This estimate uses its dimension
and the energy of one trial state. No degree or total coupling bound
is required.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators ChainProjection HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}

theorem rotational_complement (N : ℕ) : Rotational (1 - projector N) :=
  rotational_sub (rotational_one N) (rotational_projector N)

theorem split_curved (l r : Edge → Fin N) (J : Edge → ℝ) :
    split l r J = curved (base l r J) (1-projector N) := by
  unfold split curved magnet
  simp only [mul_sub,sub_mul,add_mul,mul_one]
  abel

theorem split_levels (l r : Edge → Fin N) (J : Edge → ℝ) :
    Nonempty (Levels (base l r J) (1 - projector N)) :=
  levels (base_rotational _ _ _) (rotational_complement _)
    ((Commute.one_right _).sub_right (projector_base _ _ _).symm)

namespace Levels

section
variable {K : Op N} (s : Levels K (1 - projector N))

theorem split_cases (i : Fin (2^N)) :
    (s.b i = 0 ∧ projector N (s.B i) = s.B i) ∨
      (s.b i = 1 ∧ projector N (s.B i) = 0) := by
  have h : s.B i - projector N (s.B i) = (s.b i:ℂ) • s.B i := s.hb i
  by_cases hb : s.b i = 0
  · rw [hb,Complex.ofReal_zero,zero_smul,sub_eq_zero] at h
    exact Or.inl ⟨hb,h.symm⟩
  · have hp := congrArg (projector N) h
    rw [map_sub,projector_idempotent,sub_self,map_smul] at hp
    have hz := (smul_eq_zero.mp hp.symm).resolve_left (by simpa using hb)
    rw [hz,sub_zero] at h
    have hn : s.B i ≠ 0 := by simpa using s.B.toBasis.ne_zero i
    refine Or.inr ⟨Complex.ofReal_injective (smul_left_injective ℂ hn ?_),hz⟩
    simp only [Complex.ofReal_one,one_smul]
    exact h.symm

theorem split_interval (i : Fin (2^N)) : s.b i ∈ Set.Icc (0:ℝ) 1 := by
  rcases s.split_cases i with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]

theorem split_fixed (i : Fin (2^N)) (hi : s.b i < 1) : projector N (s.B i) = s.B i :=
  ((s.split_cases i).resolve_right (fun h => hi.ne h.1)).2

theorem split_count : (∑ i, if s.b i < 1 then (1:ℝ) else 0) ≤ (N:ℝ)+1 := by
  have ht := trace_eq (projector N)
  rw [LinearMap.trace_eq_sum_inner _ s.B] at ht
  have h := congrArg Complex.re ht
  rw [Complex.re_sum] at h
  change (basisTrace (projector N)).re = ∑ i, expval (projector N) (s.B i) at h
  have hp (i : Fin (2^N)) :
      expval (projector N) (s.B i) = if s.b i < 1 then (1:ℝ) else 0 := by
    rcases s.split_cases i with ⟨hb,he⟩|⟨hb,he⟩ <;>
      simp [expval,hb,he,inner_self_eq_norm_sq_to_K,s.B.norm_eq_one]
  simp_rw [hp] at h
  rw [←h]
  exact projector_trace _

end

variable (s : Levels (base l r J) (1 - projector N))

theorem split_rare (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) :
    s.mass β (fun i => s.b i < 1) ≤ ((N:ℝ)+1) * Real.exp (-β*((N:ℝ)/72)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right s.split_count (Real.exp_pos _).le)
  apply s.mass_cut hN (rotational_complement _) hcut s.split_interval _ hβ
  intro i hi
  apply le_trans _ (s.energy_floor (by omega) i (s.split_interval i).1)
  have hs : Exchange.Symmetric (fun x => s.B i x) := by
    have hg := projector_range (s.B i)
    rwa [s.split_fixed i hi] at hg
  have he : expval (HybridQuench.exchange l r J) (s.B i) = 0 := by
    rw [expval,exchange_kills_symmetric _ _ _ _ hs,inner_zero_right,Complex.zero_re]
  rw [he,add_zero]
  exact sub_le_self _ (by positivity)

theorem split_eigen (i : Fin (2^N)) :
    split l r J (s.B i) = (s.energy i:ℂ) • s.B i := by
  rw [split_curved]
  exact s.he i

def reference (i : Fin (2^N)) := s.E i + potential N 1 (s.m i)

def aligned (i : Fin (2^N)) := s.energy i + (if s.b i < 1 then (1/4:ℝ) else 0)

theorem reference_eigen (i : Fin (2^N)) :
    magnet l r J 1 (s.B i) = (s.reference i:ℂ) • s.B i :=
  profile_eigenbasis s.B s.E s.m s.hE s.hm (potential N 1) i

theorem shifted_eigen (i : Fin (2^N)) :
    shifted l r J (s.B i) = (s.aligned i:ℂ) • s.B i := by
  rw [shifted,add_apply,smul_apply,s.split_eigen,aligned,Complex.ofReal_add,add_smul]
  rcases s.split_cases i with ⟨hb,he⟩|⟨hb,he⟩ <;> simp [hb,he]

theorem reference_ge (i : Fin (2^N)) : s.energy i ≤ s.reference i := by
  unfold energy reference potential
  exact add_le_add_right (add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s.split_interval i).2 (sq_nonneg _)) (by positivity)) _) _

theorem aligned_ge (i : Fin (2^N)) : s.energy i ≤ s.aligned i := by
  unfold aligned
  split_ifs <;> linarith

theorem reference_eq (i : Fin (2^N)) (hi : ¬s.b i < 1) : s.reference i = s.energy i := by
  rw [reference,energy,le_antisymm (s.split_interval i).2 (le_of_not_gt hi)]

theorem aligned_eq (i : Fin (2^N)) (hi : ¬s.b i < 1) : s.aligned i = s.energy i := by
  rw [aligned,ite_eq_right hi,add_zero]

end Levels
end Squeezing.QuarticThermal
