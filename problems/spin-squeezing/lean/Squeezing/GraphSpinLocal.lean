module

public import Squeezing.GraphSpinVector
public import Squeezing.GraphSpinResolution
public import Squeezing.GibbsSymmetry

@[expose] public section

/-!
# Single-site spin operators have bandwidth one

Every local matrix is a combination of the identity and the three
Pauli matrices. The collective generators act on those three matrices
as a vector, so the selection rule applies to the individual
matrix blocks between spin sectors.
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators HybridCasimir SpinTraces CollectiveTraces OAT
open Complex (I)

variable {N l k : ℕ}

theorem site_bracket (A B : Single) (i : Fin N) :
    halfSpin N A*localOp B i - localOp B i*halfSpin N A =
      (1/2:ℂ) • localOp (localBracket A B) i := by
  rw [halfSpin,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,←GibbsSymmetry.scalar_sub,sumLocal,
    Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [same_bracket]
  · intro j _ hj
    exact sub_eq_zero.mpr (site_commute A B j i hj).eq
  simp

private theorem half_action (A B C : Single) (i : Fin N) (c : ℂ)
    (h : ∀ a b, localBracket A B a b = 2*c*C a b) :
    halfSpin N A*localOp B i - localOp B i*halfSpin N A = c • localOp C i := by
  rw [site_bracket]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,localOp_apply,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem parallel (A : Single) (i : Fin N) :
    halfSpin N A*localOp A i - localOp A i*halfSpin N A = 0 := by
  have he := half_action A A A i 0 (by simp [localBracket])
  rw [he]
  apply ContinuousLinearMap.ext
  intro x
  simp

theorem site_vector (i : Fin N) :
    Vector (jx N) (transverse N 1 0) (jz N) (localOp X i) (localOp Y i) (localOp Z i) := by
  rw [x_halfSpin,y_halfSpin,z_halfSpin]
  constructor
  · exact parallel X i
  · apply half_action
    intro a b
    cases a <;> cases b <;> simp [localBracket,X,Y,Z,sign] <;> ring
  · rw [←neg_smul]
    apply half_action
    intro a b
    cases a <;> cases b <;> simp [localBracket,X,Y,Z,sign] <;> ring_nf <;> norm_num [Complex.I_sq]
  · exact parallel Y i
  · apply half_action
    intro a b
    cases a <;> cases b <;> simp [localBracket,X,Y,Z,sign] <;> ring
  · rw [←neg_smul]
    apply half_action
    intro a b
    cases a <;> cases b <;> simp [localBracket,X,Y,Z,sign] <;> ring
  · exact parallel Z i
  · apply half_action
    intro a b
    cases a <;> cases b <;> simp [localBracket,X,Y,Z,sign] <;> ring_nf <;> norm_num [Complex.I_sq]
  · rw [←neg_smul]
    apply half_action
    intro a b
    cases a <;> cases b <;> simp [localBracket,X,Y,Z,sign] <;> ring

theorem local_decomposition (A : Single) (i : Fin N) :
    localOp A i = ((A true true+A false false)/2) • (1:Op N) +
      ((A true false+A false true)/2) • localOp X i +
      (I*(A true false-A false true)/2) • localOp Y i +
      ((A true true-A false false)/2) • localOp Z i := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  have hs := Function.update_eq_self i x
  simp only [add_apply,smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    localOp_apply,Fintype.sum_bool]
  change _ = _ * v x + _ + _ + _
  cases h : x i <;> rw [h] at hs <;>
    simp [X,Y,Z,sign,hs] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

private theorem separated (hl : 2*l ≤ N) (hk : 2*k ≤ N) (h : l+1 < k ∨ k+1 < l) :
    (value N l-value N k)/2-1+1 ≠ 0 ∧
    ((value N l-value N k)/2-1)*((value N l-value N k)/2-1+1)-value N k ≠ 0 := by
  have ha := spin_nonneg hl
  have hb := spin_nonneg hk
  have hh : 1 < spin N l-spin N k ∨ 1 < spin N k-spin N l := by
    unfold spin
    rcases h with h|h
    · left
      have hx : (l:ℝ)+1 < k := by exact_mod_cast h
      linarith
    right
    have hx : (k:ℝ)+1 < l := by exact_mod_cast h
    linarith
  constructor
  · have he : value N l ≠ value N k := fun h' => (show l ≠ k by omega) (value_inj hl hk h')
    exact fun h' => he (by linarith)
  rw [value,value,show ∀ x y : ℝ,
      ((x*(x+1)-y*(y+1))/2-1)*((x*(x+1)-y*(y+1))/2-1+1)-y*(y+1) =
        (x+y)*(x-y+1)*(x+y+2)*(x-y-1)/4 by intros; ring]
  rcases hh with hh|hh <;> apply div_ne_zero <;>
    repeat' first | apply mul_ne_zero | linarith

theorem restricted_vector (l k : ℕ) (i : Fin N) :
    Vector (jx N) (transverse N 1 0) (jz N)
      (P N l*localOp X i*P N k) (P N l*localOp Y i*P N k) (P N l*localOp Z i*P N k) := by
  have ht := Rotational.total_spin N
  exact (site_vector i).restrict
    (P_commute l ht.x).symm (P_commute l ht.y).symm (P_commute l ht.z).symm
    (P_commute k ht.x).symm (P_commute k ht.y).symm (P_commute k ht.z).symm

theorem P_pauli (i : Fin N) (h : l+1 < k ∨ k+1 < l) :
    P N l*localOp X i*P N k = 0 ∧ P N l*localOp Y i*P N k = 0 ∧
      P N l*localOp Z i*P N k = 0 := by
  by_cases hl : 2*l ≤ N
  · by_cases hk : 2*k ≤ N
    · have hv := restricted_vector l k i
      obtain ⟨hxy,hyz,hzx⟩ := spin_algebra N
      obtain ⟨ha,hb⟩ := separated hl hk h
      have hx : P N l*localOp X i*P N k = 0 := by
        apply hv.zero (a := (value N l:ℂ)) (b := (value N k:ℂ)) hxy hyz hzx
        · intro B hB
          change casimir N * B = _
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hB
          rcases hB with rfl|rfl|rfl <;> rw [←mul_assoc,←mul_assoc,casimir_P,
            GibbsSymmetry.scalar_mul,GibbsSymmetry.scalar_mul]
        · intro B hB
          change B * casimir N = _
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hB
          rcases hB with rfl|rfl|rfl <;> rw [mul_assoc,P_casimir,GibbsSymmetry.mul_scalar]
        · exact_mod_cast ha
        exact_mod_cast hb
      have hy := hv.zx
      have hz := hv.yx
      rw [hx,mul_zero,zero_mul,sub_zero] at hy hz
      exact ⟨hx,(smul_eq_zero.mp hy.symm).resolve_left Complex.I_ne_zero,
        (smul_eq_zero.mp (neg_eq_zero.mp hz.symm)).resolve_left Complex.I_ne_zero⟩
    simp [P_zero (not_le.mp hk)]
  simp [P_zero (not_le.mp hl)]

theorem P_local (A : Single) (i : Fin N) (h : l+1 < k ∨ k+1 < l) :
    P N l * localOp A i * P N k = 0 := by
  obtain ⟨hx,hy,hz⟩ := P_pauli i h
  have hz' (a : ℂ) : a • (0:Op N) = 0 := by ext v; simp
  rw [local_decomposition A i]
  simp only [mul_add,add_mul,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,mul_one,P_mul (show l ≠ k by omega),
    hx,hy,hz,hz',zero_add]

end Squeezing.GraphSpin
