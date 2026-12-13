module

public import Quench.Pairings.Weight

/-!
# The twisted eigenline has a nonzero overlap with the short chords near zero
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Pairings

open Four Matrix Real Set FK.Network.Fourier
open scoped Classical

variable {n : ℕ} [NeZero n] {c : ℝ} {w : Half n → ℂ}

def project (w : Half n → ℂ) (c : ℝ) (p : Live n) : ℂ :=
  w ⬝ᵥ v p.val.1 p.val.2 c

def embed {I : Type*} (u : I → ℝ) (i : I) : ℂ := u i

theorem project_root (w : Half n → ℂ) (c : ℝ) :
    project w c (root n) = project w 0 (root n) := by
  simp only [project,dotProduct,root_val,v_origin]

theorem project_start {u : Half n → ℝ} (hu : ∀ i, 0 < u i) (p : Live n) :
    0 < (project (embed u) 0 p).re := by
  simp only [project,dotProduct,Complex.re_sum]
  refine sum_pos' ?_ ⟨start n,mem_univ _,?_⟩
  · intro i _
    rcases v_zero p.val.1 p.val.2 i with h|h
    · simp [h]
    simpa [h,embed] using (hu i).le
  simpa [embed] using hu (start n)

theorem B_symm (n : ℕ) [NeZero n] (s : Bit) : (realB n 1 s)ᵀ = realB n 1 s := by
  have h := arrow_symm n s
  rw [arrowChain_eq,transpose_sub,transpose_smul,transpose_one,transpose_smul,
    sub_right_inj] at h
  exact (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)) h

theorem project_zero_ne (hw : w ≠ 0)
    (he : (B n 0 0)ᵀ *ᵥ w = (candidate n (0,0):ℂ) • w) :
    project w 0 (root n) ≠ 0 := by
  let : Nonempty (Half n) := ⟨start n⟩
  rw [B_zero,cos_zero,← transpose_map,B_symm] at he
  obtain ⟨u,hu,hu'⟩ := untwisted_zero n
  obtain ⟨b,hb⟩ := simple_complex (fun _ => (realB_linked n 1 zero_le_one).simple
    (realB_nonneg n 1 zero_le_one) hu hu') he
  have hne : b ≠ 0 := by rintro rfl; exact hw (hb.trans (zero_smul _ _))
  have h₀ : project (embed u) 0 (root n) ≠ 0 :=
    fun h => (project_start hu (root n)).ne' (congrArg Complex.re h)
  rw [hb, project, smul_dotProduct,smul_eq_mul]
  exact mul_ne_zero hne h₀

theorem B_continuous (i j : Half n) : Continuous (fun t : ℝ => B n 0 t i j) := by
  unfold B arrowMatrix seamPhase
  apply continuous_finsetSum
  intro k _
  split_ifs <;> fun_prop

theorem project_near (n : ℕ) [NeZero n] :
    ∀ᶠ c : ℝ in 𝓝 0, ∃ w : Half n → ℂ, project w c (root n) ≠ 0 ∧
      (B n 0 c)ᵀ *ᵥ w = (candidate n (0,c):ℂ) • w := by
  let P := fun w : Half n → ℂ => project w 0 (root n) = 0
  have hP : IsClosed {w | P w} := by
    apply isClosed_eq _ (continuous_const (y := (0 : ℂ)))
    unfold project dotProduct
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hclosed := Perron.closed_eigenvectors
    (M := fun p : ℝ × ℂ => (B n 0 p.1)ᵀ) (e := Prod.snd)
    (fun i j => (B_continuous j i).comp continuous_fst) continuous_snd hP
    (fun w h t _ => by unfold P project at *; rw [smul_dotProduct,h,smul_zero])
  have h₀ : |(0:ℝ)| < 1/2 := by norm_num
  have he : ContinuousAt (fun c : ℝ => (c,(candidate n (0,c):ℂ))) 0 :=
    continuousAt_id.prodMk (Complex.continuous_ofReal.continuousAt.comp
      (candidate_twist_analytic n le_rfl (by positivity) h₀).continuousAt)
  have hev := he.eventually (hclosed.isOpen_compl.eventually_mem (by
    rintro ⟨w,hw,hp,he⟩
    exact project_zero_ne hw he hp))
  filter_upwards [hev, isOpen_Ioo.mem_nhds (abs_lt.mp h₀)] with c h hc
  obtain ⟨w,hw,hw'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    (candidate_det n (γ := 0) le_rfl (by positivity) (abs_lt.mpr hc))
  rw [vecMul_sub,vecMul_smul,vecMul_one,sub_eq_zero,← mulVec_transpose] at hw'
  refine ⟨w,?_,hw'⟩
  rw [project_root]
  exact fun h' => h ⟨w,hw,h',hw'⟩

theorem project_colour {f : Spin n → ℝ} (h : ∀ x, 0 < f x) (c : ℝ) :
    0 < (project (embed (transform 0 *ᵥ f)) c (root n)).re := by
  have hp (y : Half n) (hy : ∀ j, vertical y.val j = 0) :
      0 < (transform 0 *ᵥ f) y := by
    obtain ⟨b,hb⟩ := compatible y.property
    have hv : vertical y.val = 0 := funext hy
    simp only [mulVec,dotProduct,transform,overlap,hv,phase_zero,one_mul,amplitude,
      zero_mul,sign_zero]
    refine sum_pos' (fun i _ => mul_nonneg (by split_ifs <;> norm_num) (h i).le)
      ⟨Four.join 0 b,mem_univ _,?_⟩
    simpa [hb] using h (Four.join 0 b)
  simp only [project,dotProduct,Complex.re_sum,embed,root_val,v_origin]
  refine sum_pos' ?_ ⟨start n,mem_univ _,?_⟩
  · intro y _
    split_ifs with hy
    · simpa using (hp y hy).le
    simp
  have hs : ∀ j, vertical (start n).val j = 0 := fun j => by
    change (0:Bit)+1+1 = 0
    rw [zero_add,bit_twice]
  simpa [hs] using hp (start n) hs

theorem half_vector (n : ℕ) [NeZero n] :
    ∃ (e : ℝ) (w : Half n → ℂ), IsLeast (realLevels (arrowChain n 1)) e ∧
      project w (1/2) (root n) ≠ 0 ∧
      (B n 0 (1/2))ᵀ *ᵥ w = (↑((2*(n:ℝ)-e)/2):ℂ) • w := by
  obtain ⟨a,b,ha,hb,ht⟩ := colour_levels n
  obtain ⟨a',b',ha',hb',_,ht'⟩ := arrow_levels n
  rw [colour_zero] at ha hb
  have ha₀ := ha.unique ha'
  subst a'
  have hb₀ := hb.unique hb'
  subst b'
  obtain ⟨f,hf,h⟩ := colour_positive ht
  refine ⟨b,embed (transform 0 *ᵥ f),ht',
    fun h => (project_colour hf (1/2)).ne' (congrArg Complex.re h),?_⟩
  rw [B_half,cos_zero,← transpose_map,B_symm]
  exact complexify (B_of_chain (from_colour h))
end Quench.Bethe.Pairings
end
