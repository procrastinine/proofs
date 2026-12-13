module

public import Squeezing.GraphCostPure
public import Squeezing.GraphEnergyTorque

@[expose] public section

/-!
# The spin reflection for a nonuniform exchange graph

The product of all single-site X matrices acts by one sign on each
eigenspace of the collective X spin. Consequently any term commuting
with that spin preserves the reflection. A quadratic interaction between
like spin components preserves it bond by bond.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Exchange Mixed Parity HybridProduct ThermalTail ThermalQuench
  SpinTraces OAT GraphEnergy
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N}

theorem allX_ket (b : Config N) :
    allX N (ket b) = ((-1:ℂ)^(N-up b)) • ket b := by
  have h (i j : Bool) : basisPhase i (!j) = (sgn i:ℂ)*basisPhase i j := by
    cases i <;> cases j <;> norm_num [basisPhase,sgn]
  have he : (∏ i, sgn (b i)) = (-1:ℝ)^(N-up b) := by
    have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => b i = true)
    rw [Finset.card_univ,Fintype.card_fin] at hc
    unfold sgn up
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,one_pow,one_mul]
    congr 1
    omega
  apply PiLp.ext
  intro x
  change ket b (complement x) = (-1:ℂ)^(N-up b)*ket b x
  simp only [ket_coord,complement,h,Finset.prod_mul_distrib,←Complex.ofReal_prod,he,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,mul_assoc]
  rfl

theorem reflection_of_x (hX : Commute K (jx N)) (v : Space N) :
    allX N (K v) = K (allX N v) := by
  let U : Op N := (allX N).toLinearIsometry.toContinuousLinearMap
  suffices he : U*K = K*U from DFunLike.congr_fun he v
  obtain ⟨b,hb⟩ := ket_basis N
  apply basis_ext b
  intro i j
  rw [hb,hb]
  change ⟪ket i,allX N (K (ket j))⟫_ℂ = ⟪ket i,K (allX N (ket j))⟫_ℂ
  have hi := (allX N).inner_map_map (ket i) (K (ket j))
  rw [allX_ket,inner_smul_left,map_pow,map_neg,map_one] at hi
  have hs : (-1:ℂ)^(N-up i)*(-1)^(N-up i) = 1 := by
    rw [←mul_pow,neg_mul_neg,one_mul,one_pow]
  have ht := congrArg ((-1:ℂ)^(N-up i)*·) hi
  rw [←mul_assoc,hs,one_mul] at ht
  rw [ht,allX_ket,map_smul,inner_smul_right]
  by_cases hu : level i = level j
  · rw [level_count,level_count] at hu
    have hh : up i = up j := by
      exact_mod_cast (show (up i:ℝ) = up j by linarith only [hu])
    rw [hh]
  rw [off_level hX i j hu,mul_zero,mul_zero]

theorem rotational_reflection (hK : Rotational K) (v : Space N) :
    allX N (K v) = K (allX N v) := reflection_of_x hK.x v

theorem site_reflection {A : HybridCasimir.Single} {ε : ℂ} (h : ∀ b c, A (!b) (!c) = ε * A b c)
    (i : Fin N) (v : Space N) :
    allX N (site A i v) = ε • site A i (allX N v) := by
  have hu (x : Config N) (b : Bool) :
      Function.update (complement x) i (!b) = complement (Function.update x i b) := by
    funext j
    by_cases he : j=i <;> simp [he,complement,Function.update]
  have hl : allX N (localOp A i v) = ε • localOp A i (allX N v) := by
    apply PiLp.ext
    intro x
    change localOp A i v (complement x) = ε * localOp A i (allX N v) x
    have hh (b : Bool) : A (complement x i) (!b) *
        v (Function.update (complement x) i (!b)) = ε * (A (x i) b *
         allX N v (Function.update x i b)) := by
      rw [show complement x i = !(x i) from rfl,h,hu,mul_assoc]
      rfl
    rw [localOp_apply,localOp_apply,Fintype.sum_bool,Fintype.sum_bool,mul_add]
    exact (add_comm _ _).trans (congrArg₂ (·+·) (hh true) (hh false))
  rw [site,smul_apply,smul_apply,map_smul,hl,smul_comm]

theorem component_reflection {A : HybridCasimir.Single} {ε : ℂ} (h : ∀ b c, A (!b) (!c) = ε * A b c)
    (he : ε^2 = 1) (x : Mat N) (v : Space N) :
    allX N (component A x v) = component A x (allX N v) := by
  simp only [component,sum_apply,map_sum,smul_apply,map_smul,mul_apply_eq_comp,
    site_reflection h,smul_smul,←sq,he,one_smul]

theorem V_reflection (x y z : Mat N) (v : Space N) :
    allX N (V x y z v) = V x y z (allX N v) := by
  have hx : ∀ b c, X (!b) (!c) = (1:ℂ)*X b c := by
    intro b c; cases b <;> cases c <;> simp [X]
  have hy : ∀ b c, Y (!b) (!c) = (-1:ℂ)*Y b c := by
    intro b c; cases b <;> cases c <;> simp [Y,sign]
  have hz : ∀ b c, Z (!b) (!c) = (-1:ℂ)*Z b c := by
    intro b c; cases b <;> cases c <;> simp [Z,sign]
  simp only [V,add_apply,map_add,component_reflection hx (one_pow 2),
    component_reflection hy (by norm_num),component_reflection hz (by norm_num)]

theorem ideal_reflection (N : ℕ) (a : ℝ) (v : Space N) :
    allX N (ideal N a v) = ideal N a (allX N v) := by
  rw [ideal,sq,←PathQuench.transverse_z]
  simp only [smul_apply,map_smul,mul_apply_eq_comp,allX_transverse,map_neg,neg_neg]

theorem deficit_reflection (N : ℕ) (v : Space N) :
    allX N (deficit N v) = deficit N (allX N v) := by
  simp only [deficit,sub_apply,smul_apply,map_sub,map_smul,one_apply_eq_self,
    reflection_of_x (spin_invariant N).1]

theorem hamiltonian_reflection (hK : Rotational K) (x z : Mat N) (J a : ℝ) (v : Space N) :
    allX N ((K + ((J/2:ℝ):ℂ) • deficit N - ((1/2:ℝ):ℂ) • V x x z +
      ((a/(2*N):ℝ):ℂ) • jz N^2) v) =
      (K + ((J/2:ℝ):ℂ) • deficit N - ((1/2:ℝ):ℂ) • V x x z +
        ((a/(2*N):ℝ):ℂ) • jz N^2) (allX N v) := by
  rw [←ideal]
  rw [add_apply,add_apply,map_add,ideal_reflection]
  simp only [add_apply,sub_apply,smul_apply,map_add,map_sub,map_smul,
    rotational_reflection hK,V_reflection,deficit_reflection]

end Squeezing.GraphCost
