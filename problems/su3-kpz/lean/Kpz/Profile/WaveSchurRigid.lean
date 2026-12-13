module

public import Kpz.Profile.WaveSchurTensor

/-!
# Uniqueness from the commutator and the two signs at infinity

If a contraction agrees with the sign operator plus a Hilbert–Schmidt
correction up to a multiplier, the two tails force the multiplier to vanish.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.ComplexKernel

open UniformColour.Certificate.Square.Circle
open HalfLine Axis

attribute [local instance] nontrivial_space
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩



section
variable {Z T K : Op Space} (hz : Z ∈ unitary (Op Space))
    (hshift : ∀ i : ℤ, Z (basis i) = basis (i+1)) (ht : T*Z = Z*T)

include hz hshift ht

private lemma same (i j : ℤ) : ‖T (basis i)‖ = ‖T (basis j)‖ := by
  have h (k : ℤ) : ‖T (basis (k+1))‖ = ‖T (basis k)‖ := by
    rw [← hshift,← mul_apply_eq_comp,ht,mul_apply_eq_comp,norm_map_of_mem_unitary hz]
  have he (k : ℤ) : ‖T (basis k)‖ = ‖T (basis 0)‖ := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [h,ih]
    | pred n ih => rw [← h,sub_add_cancel,ih]
  rw [he i,he j]

private lemma side_bound (C : Columns) (hk : ‖K‖ ≤ 1)
    (s : ℕ → ℤ) (hs : Function.Injective s)
    (he : ∀ n, T (basis (s n)) = K (basis (s n)) - C (s n)) (i : ℤ) :
    ‖T (basis i)‖ ≤ 1 := by
  have hl : Tendsto (fun n => ‖C (s n)‖^2) atTop (𝓝 0) :=
    ((Columns.sum_norm C).summable.comp_injective hs).tendsto_atTop_zero
  by_contra! hh
  have hp : 0 < ‖T (basis i)‖-1 := sub_pos.mpr hh
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (pow_pos hp 2))).exists
  have hu : ‖T (basis i)‖ ≤ 1+‖C (s n)‖ := by
    rw [same hz hshift ht i (s n),he n]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    have hb := K.le_of_opNorm_le hk (basis (s n))
    rwa [basis.orthonormal.norm_eq_one,one_mul] at hb
  change ‖C (s n)‖ ^ 2 < (‖T (basis i)‖ - 1)^2 at hn
  nlinarith [norm_nonneg (C (s n))]

omit ht in
theorem rigid (C : Columns) (hk : ‖K‖ ≤ 1)
    (he : bracket K Z = bracket (signOp + ideal.op C) Z) :
    K = signOp + ideal.op C := by
  let A := K - (signOp + ideal.op C)
  have hw : A*Z=Z*A := by
    unfold A
    rw [sub_mul,mul_sub,sub_eq_sub_iff_sub_eq_sub]
    exact he
  have hp : (A+1)*Z=Z*(A+1) := by rw [add_mul,mul_add,hw,one_mul,mul_one]
  have hm : (A-1)*Z=Z*(A-1) := by rw [sub_mul,mul_sub,hw,one_mul,mul_one]
  have h₁ (i : ℤ) : ‖A (basis i)+basis i‖ ≤ 1 := by
    change ‖(A+1) (basis i)‖ ≤ 1
    refine side_bound hz hshift hp C hk (fun n => (n:ℤ)) (fun _ _ h => by dsimp at h; omega) ?_ i
    intro n
    rw [_root_.add_apply,one_apply_eq_self]
    simp only [A,_root_.sub_apply,_root_.add_apply,sign_mode,ideal_basis,
      ite_eq_left (Int.natCast_nonneg _)]
    abel
  have h₂ (i : ℤ) : ‖A (basis i)-basis i‖ ≤ 1 := by
    change ‖(A-1) (basis i)‖ ≤ 1
    refine side_bound hz hshift hm C hk (fun n => -(n:ℤ)-1) (fun _ _ h => by dsimp at h; omega) ?_ i
    intro n
    simp only [A,_root_.sub_apply,_root_.add_apply,one_apply_eq_self,sign_mode,
      ideal_basis,ite_eq_right (show ¬(0:ℤ) ≤ -(n:ℤ)-1 by omega)]
    abel
  suffices ha : A = 0 from sub_eq_zero.mp ha
  apply ext_basis
  intro i
  rw [zero_apply,← norm_eq_zero]
  have hq := parallelogram_law_with_norm ℂ (A (basis i)) (basis i)
  rw [basis.orthonormal.norm_eq_one] at hq
  nlinarith [h₁ i,h₂ i,norm_nonneg (A (basis i)+basis i),norm_nonneg (A (basis i)-basis i)]

end
end Kpz.Profile.Schur.ComplexKernel
