module

public import Quench.Pairings.Overlap
public import Quench.Pairings.Action

/-!
# Following the eigenvalue to a vanishing loop weight
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Pairings

open Four Matrix Real Set FK.Network.Fourier
open scoped Classical

variable {n : ℕ} [NeZero n] {c d b : ℝ} {w : Half n → ℂ}

theorem project_eigen (h : (B n 0 c)ᵀ *ᵥ w = (b:ℂ) • w) :
    (kernel n c).map Complex.ofReal *ᵥ project w c = (b:ℂ) • project w c := by
  rw [mulVec_transpose] at h
  funext p
  have he : w ⬝ᵥ B n 0 c *ᵥ v p.val.1 p.val.2 c = ((b:ℂ) • project w c) p := by
    rw [dotProduct_mulVec,h,smul_dotProduct]
    rfl
  rw [← he,action,dotProduct_sum]
  simp only [mulVec,dotProduct_smul,smul_eq_mul]
  change (∑ q, (kernel n c p q:ℂ) * project w c q) = _
  simp only [kernel,Complex.ofReal_sum,sum_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,project]
  exact sum_congr rfl fun i _ => ite_eq_left (Finset.mem_univ (move p i))

theorem project_real (h : (B n 0 c)ᵀ *ᵥ w = (b:ℂ) • w)
    (hn : project w c (root n) ≠ 0) :
    ∃ x ≠ (0 : Live n → ℝ), kernel n c *ᵥ x = b • x :=
  real_part (fun h₀ => hn (congrFun h₀ _)) (project_eigen h)

theorem kernel_zero (n : ℕ) [NeZero n] : Perron.PositiveAt (kernel n 0) (candidate n (0,0)) := by
  obtain ⟨u,hu,h⟩ := untwisted_zero n
  have he : (B n 0 0)ᵀ *ᵥ embed u = (candidate n (0,0):ℂ) • embed u := by
    rw [B_zero,cos_zero,← transpose_map,B_symm]
    exact complexify h
  exact ⟨_,project_start hu,(Potts.complex_eigen_iff.mp (project_eigen he)).1⟩

theorem kernel_eigen (n : ℕ) [NeZero n] (hc : |c| < 1/2) :
    ∃ x ≠ (0 : Live n → ℝ), kernel n c *ᵥ x = candidate n (0,c) • x := by
  let U := Set.Ioo (-(1/2:ℝ)) (1/2)
  have hp : AnalyticOnNhd ℝ (polynomial n) U :=
    fun _ h => polynomial_analytic _ (abs_lt.mpr h)
  have h₀ : (0:ℝ) ∈ U := by unfold U; constructor <;> norm_num
  have hz : Set.EqOn (polynomial n) (fun _ => (0:ℝ)) U := by
    refine hp.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      isPreconnected_Ioo h₀ ?_
    filter_upwards [project_near n] with t ht
    obtain ⟨w,hw,he⟩ := ht
    obtain ⟨x,hx,h⟩ := project_real he hw
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨x,hx,by rw [sub_mulVec,smul_mulVec,one_mulVec,h,sub_self]⟩
  have h : polynomial n c = 0 := hz (abs_lt.mp hc)
  unfold polynomial at h
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he
  exact ⟨x,hx,he⟩

/-- For the purpose of selecting a root it suffices to follow one
positive eigenline on the open twist interval. -/
theorem kernel_positive (n : ℕ) [NeZero n] (hc : |c| < 1/2) :
    Perron.PositiveAt (kernel n c) (candidate n (0,c)) := by
  let X := Set.Ioo (-(1/2:ℝ)) (1/2)
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have he : ContinuousOn (fun t => candidate n (0,t)) X :=
    fun t ht => (candidate_twist_analytic n le_rfl (by positivity) (abs_lt.mpr ht)).continuousAt.continuousWithinAt
  refine Perron.positive_branch (M := fun p : X => kernel n p.val)
    (e := fun p => candidate n (0,p.val)) ?_
    (continuousOn_iff_continuous_domRestrict.mp he)
    (fun p => kernel_pos (abs_lt.mpr p.property))
    (fun p => kernel_linked _ (abs_lt.mpr p.property))
    (fun p => kernel_eigen _ (abs_lt.mpr p.property))
    (p₀ := ⟨0,by unfold X; constructor <;> norm_num⟩) (kernel_zero n) ⟨c,abs_lt.mp hc⟩
  intro i j
  have hk : Continuous (fun t => kernel n t i j) :=
    continuous_iff_continuousAt.mpr fun t => (kernel_analytic i j t).continuousAt
  exact hk.comp continuous_subtype_val

theorem compare (n : ℕ) [NeZero n] (hc : |c| < 1/2) (hd : |d| < 1/2)
    (h : ∀ i j, kernel n d i j ≤ kernel n c i j) :
    candidate n (0,d) ≤ candidate n (0,c) := by
  obtain ⟨x,hx,he⟩ := kernel_eigen n hd
  exact (le_abs_self _).trans ((kernel_positive n hc).bound (kernel_pos hd) h hx he)

theorem candidate_abs (n : ℕ) [NeZero n] (hc : |c| < 1/2) :
    candidate n (0,|c|) = candidate n (0,c) := by
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have hd : |-c| < 1/2 := by rwa [abs_neg]
  exact le_antisymm (compare n hc hd (by simp [kernel_neg])) (compare n hd hc (by simp [kernel_neg]))

end Quench.Bethe.Pairings
end
