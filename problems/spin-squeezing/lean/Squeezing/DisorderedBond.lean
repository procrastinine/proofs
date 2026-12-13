module

public import Squeezing.DisorderedSpectrum
public import Squeezing.QuarticThermalSpectatorSpin

@[expose] public section

/-!
# Thermal statistics of one exchange dimer

The singlet has exchange defect two and charge zero. The three triplet
states have zero exchange defect. The traces below recover these data
from the site swap without choosing Clebsch–Gordan coefficients.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators Exchange HybridQuench HybridGibbs Conjecture QuarticThermal
open QuarticThermal.Spectator GuardHilbert
open scoped InnerProductSpace

def bond (J : ℝ) : Op 2 := (J:ℂ) • pair 0 1

def bondZ (J β : ℝ) := 3 + Real.exp (-β*(2*J))

theorem pair_rotational {N : ℕ} (i j : Fin N) : Rotational (pair i j) := by
  have h := Rotational.exchange (fun _ : Unit => i) (fun _ => j) (fun _ => 1)
  simpa [exchange,pair] using h

private theorem pair_twice (v : Space 2) :
    pair 0 1 (pair 0 1 v) = (2:ℂ) • pair 0 1 v := by
  let p := permutation (Equiv.swap (0 : Fin 2) 1)
  have hi : p (p v) = v := by
    apply PiLp.ext
    intro x
    change v (fun k => x (Equiv.swap (0:Fin 2) 1 (Equiv.swap 0 1 k))) = v x
    simp
  change (v - p v) - p (v-p v) = (2:ℂ) • (v-p v)
  rw [map_sub,hi]
  module

private theorem pair_charge (v : Space 2) : jz 2 (pair 0 1 v) = 0 := by
  apply PiLp.ext
  intro x
  change (∑ i, z x i) * (v x - v (fun i => x (Equiv.swap 0 1 i))) = 0
  rw [Fin.sum_univ_two]
  by_cases h : x 0 = x 1
  · have hx : (fun i => x (Equiv.swap 0 1 i)) = x := by
      funext i
      fin_cases i <;> simp [h]
    rw [hx,sub_self,mul_zero]
  · have hz : z x 0 + z x 1 = 0 := by
      unfold z
      cases h₁ : x 0 <;> cases h₂ : x 1 <;> simp [h₁,h₂] at h ⊢ <;> ring
    rw [hz,zero_mul]

private theorem pair_trace : (basisTrace (pair (0:Fin 2) 1)).re = 2 := by
  let p (x : Config 2) := fun i => x (Equiv.swap 0 1 i)
  have he (x : Config 2) : p x = x ↔ x 0 = x 1 := by
    constructor
    · intro h
      have hx := congrFun h 1
      simpa [p] using hx
    · intro h
      funext i
      fin_cases i <;> simp [p,h]
  have hdiag (x : Config 2) :
      pair 0 1 (EuclideanSpace.single x (1:ℂ)) x = if x 0 = x 1 then (0:ℂ) else 1 := by
    change EuclideanSpace.single x (1:ℂ) x - EuclideanSpace.single x (1:ℂ) (p x) = _
    by_cases h : x 0 = x 1
    · rw [(he x).mpr h,sub_self,ite_eq_left h]
    · simp [h,mt (he x).mp h]
  let e : Bool × Bool ≃ Config 2 :=
    { toFun := fun z => ![z.1,z.2]
      invFun := fun x => (x 0,x 1)
      left_inv := fun _ => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  unfold basisTrace
  simp_rw [hdiag]
  rw [←e.sum_comp,Fintype.sum_prod_type]
  have h₀ (z) : e z 0 = z.1 := rfl
  have h₁ (z) : e z 1 = z.2 := rfl
  norm_num [h₀,h₁,Fintype.sum_bool]

namespace LevelsBond

variable (t : Levels (pair (0:Fin 2) 1) (pair (0:Fin 2) 1))

theorem total : ∑ i, t.E i = 2 := by
  have he (i) : expval (pair 0 1) (t.B i) = t.E i :=
    level_expval _ _ _ (t.B.norm_eq_one i) (t.hE i)
  have ht := pair_trace
  rw [trace_eq,LinearMap.trace_eq_sum_inner _ t.B,Complex.re_sum] at ht
  change (∑ i, expval (pair 0 1) (t.B i)) = 2 at ht
  simpa only [he] using ht

theorem first : ∑ i, t.m i = 0 := by
  have h := flux t.d (fun _ => 1) (fun _ => 1)
  have he (i) : 1*(t.r i*1-(t.r i+2*t.m i)*1) = -2*t.m i := by ring
  simp only [he,sub_self,zero_mul,mul_zero,Finset.sum_const_zero,←Finset.mul_sum] at h
  linarith

theorem second : ∑ i, t.m i^2 = 2 := by
  rw [t.charge_trace (fun q => q^2)]
  have h := BinomialMoment.second 2
  norm_num at h
  linarith

theorem dichotomy (i) : t.E i = 0 ∨ t.E i = 2 ∧ t.m i = 0 := by
  have hv : t.B i ≠ 0 := by simpa using t.B.toBasis.ne_zero i
  have h := pair_twice (t.B i)
  rw [t.hE,map_smul,t.hE,smul_smul,smul_smul] at h
  have hs : (t.E i:ℂ)*(t.E i:ℂ) = (2:ℂ)*(t.E i:ℂ) := smul_left_injective ℂ hv h
  have hr : t.E i * t.E i = 2*t.E i := by exact_mod_cast hs
  by_cases hz : t.E i = 0
  · exact Or.inl hz
  have hc := pair_charge (t.B i)
  rw [t.hE,map_smul,t.hm,smul_smul] at hc
  have he := (smul_eq_zero.mp hc).resolve_right hv
  exact Or.inr ⟨mul_right_cancel₀ hz hr,by
    exact_mod_cast (mul_eq_zero.mp he).resolve_left (by simpa using hz)⟩

end LevelsBond

theorem bond_statistics (J : ℝ) : Statistics (bond J) (bondZ J) := by
  have hr := pair_rotational (0:Fin 2) 1
  obtain ⟨t⟩ := levels hr hr (Commute.refl _)
  let E i := J*t.E i
  refine ⟨t.B,E,t.m,?_,t.hm,?_⟩
  · intro i
    rw [bond,smul_apply,t.hE,smul_smul,←Complex.ofReal_mul]
  intro β
  let c := Real.exp (-β*(2*J))
  have hw (i) : weights E β i = 1 + ((c-1)/2)*t.E i := by
    rcases LevelsBond.dichotomy t i with h|⟨h,_⟩
    · simp [weights,E,h]
    · unfold weights E
      rw [h,mul_comm J]
      unfold c
      ring
  have hm (i) : weights E β i * t.m i = t.m i := by
    rcases LevelsBond.dichotomy t i with h|⟨_,h⟩ <;> simp [weights,E,h]
  have hs (i) : weights E β i * t.m i^2 = t.m i^2 := by
    rw [pow_two (t.m i),←mul_assoc,hm]
  refine ⟨?_,?_,?_⟩
  · simp_rw [hw,Finset.sum_add_distrib,←Finset.mul_sum,LevelsBond.total]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,bondZ,c]
    push_cast
    ring
  · simp_rw [hm,LevelsBond.first]
  · simp_rw [hs,LevelsBond.second]
    unfold bondZ
    push_cast
    linarith only [Real.exp_pos (-β*(2*J))]

end Squeezing.Disordered
