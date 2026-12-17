import Kpz.ThermalCurrent.ExchangeAffine

/-!
# The defining representation needs only invariance

The infinitesimal symmetry extends to all site matrices by completeness.
Products of two such infinitesimal actions then give every symmetrized
pair of matrix units. A single column of the bond, indexed by two
different colours, determines all its entries. Hence the only Hermitian
invariant interactions are real affine combinations of the swap.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.Setting Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} {G : LieAlg N} {D : Rep G (Fin d)} {k : Two d}

namespace Defining

theorem infinitesimal [NeZero d] (hD : IsDefiningRep D) (hi : Invariant D k)
    (X : One d) : Commute k (Yangian.total X) := by
  have h (b : Fin N) : Commute k (Yangian.total (D.T b)) := hi b
  rw [hD.isSuBasis.complete_one (NeZero.ne d) X,map_add,map_sum,map_smul]
  refine Commute.add_right (Commute.sum_right _ _ _ fun b _ => ?_)
    (Commute.smul_right ?_ _)
  · rw [map_smul]
    exact (h b).smul_right _
  · rw [total_apply,one_kronecker_one]
    exact (Commute.one_right k).add_right (Commute.one_right k)

theorem pair [NeZero d] (hD : IsDefiningRep D) (hi : Invariant D k)
    (X Y : One d) : Commute k (X ⊗ₖ Y + Y ⊗ₖ X) := by
  have he : X ⊗ₖ Y + Y ⊗ₖ X =
      Yangian.total X * Yangian.total Y - Yangian.total (X*Y) := by
    simp only [total_apply,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
    abel
  rw [he]
  exact ((infinitesimal hD hi X).mul_right (infinitesimal hD hi Y)).sub_right
    (infinitesimal hD hi _)

theorem column [NeZero d] (hD : IsDefiningRep D) (hi : Invariant D k)
    {a b : Fin d} (hab : a ≠ b) :
    k = k (b,a) (a,b) • swapM + k (a,b) (a,b) • 1 := by
  have hn : (a,b) ≠ (b,a) := fun h => hab (congrArg Prod.fst h)
  ext ⟨r,s⟩ ⟨i,j⟩
  have h := (pair hD hi (Matrix.single i a 1) (Matrix.single j b 1)).eq
  rw [single_kronecker_single,single_kronecker_single,one_mul,Matrix.mul_add,Matrix.add_mul] at h
  have hh := congrFun (congrFun h (r,s)) (a,b)
  rw [Matrix.add_apply,mul_single_apply_same,mul_one,
    mul_single_apply_of_ne _ _ _ _ _ hn,add_zero,Matrix.add_apply] at hh
  have he (l t : Fin d × Fin d) :
      (Matrix.single l t (1:ℂ) * k) (r,s) (a,b) =
        k t (a,b) • (if (r,s) = l then (1:ℂ) else 0) := by
    by_cases h : (r,s) = l
    · rw [h,single_mul_apply_same,one_mul,ite_eq_left rfl,smul_eq_mul,mul_one]
    rw [single_mul_apply_of_ne _ _ _ _ _ h,ite_eq_right h,smul_zero]
  rw [hh,he,he,add_comm,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [swapM,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]

theorem unique {a b : Fin d} (hab : a ≠ b) {x y z w : ℂ}
    (h : x • (swapM : Two d) + y • 1 = z • swapM + w • 1) :
    x = z ∧ y = w := by
  constructor
  · simpa [swapM,Matrix.one_apply,hab,hab.symm] using congrFun (congrFun h (b,a)) (a,b)
  · simpa [swapM,Matrix.one_apply,hab] using congrFun (congrFun h (a,b)) (a,b)

end Defining

theorem defining_invariant (hd : 2 ≤ d) (hD : IsDefiningRep D)
    (hi : Invariant D k) (hh : kᴴ = k) :
    ∃ a z : ℝ, k = (a:ℂ) • swapM + (z:ℂ) • 1 := by
  have : NeZero d := ⟨by omega⟩
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have he := Defining.column hD hi hab
  rw [he,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    swapM_herm,conjTranspose_one] at hh
  obtain ⟨h₁,h₂⟩ := Defining.unique hab hh
  refine ⟨(k (b,a) (a,b)).re,(k (a,b) (a,b)).re,?_⟩
  rw [Complex.conj_eq_iff_re.mp h₁,Complex.conj_eq_iff_re.mp h₂]
  exact he

variable [NeZero d] {η : Bond d} {q : One d}

/-- Every nonscalar nearest-neighbour Hamiltonian with the defining
SU(d) symmetry has the thermal laws for every traceless Hermitian spin
other than zero. There is no separate integrability hypothesis. -/
theorem defining_invariant_transport (hd : 2 ≤ d) (hD : IsDefiningRep D)
    (he : η.h = toCfg k) (hi : Invariant D k) (hne : ∀ z : ℂ, k ≠ z • 1)
    (hh : q.IsHermitian) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) :
    ThreeHalves η q β := by
  have hk : kᴴ = k := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg kᴴ = toCfg k
    rw [← toCfg_conjTranspose,← he,η.herm]
  obtain ⟨a,z,hz⟩ := defining_invariant hd hD hi hk
  have ha : a ≠ 0 := by
    intro h
    exact hne z (by simpa only [h,Complex.ofReal_zero,zero_smul,zero_add] using hz)
  let S := fundSetting G D hd
  have hS : IsDefiningSU S := hD
  obtain ⟨v,hv⟩ := Profile.Scatter.exists_site_charge hS hh ht
  rw [← hv] at hn ⊢
  have hv' : v ≠ 0 := fun h => hn (by rw [h,Rep.act_zero])
  rw [hz] at he
  apply (defining_thermal hS rfl).affine_transport hv' _ he ha hn β
  change Test S.V S.h (2/2) (S.V.act v)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact defining_test hS rfl v

end Kpz.ThermalCurrent
