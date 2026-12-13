module

public import Mbl.Heisenberg.Rotation.Preparation

/-!
# The initial data in the spin basis
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

variable {b : Grid} {W T K Q : ℝ} {k : ℤ}

namespace Bare

def slope (Λ : Finset ℤ) (z : ℤ) (s : Config Λ) : ℝ :=
  if h : z ∈ Λ then Ising.spin ⟨z,h⟩ s / 2 else 0

/-- No basis change. Each field is diagonal and the entire exchange
is left for the rotations. The mesh has a single bin. -/
def data (b : Grid) (W : ℝ) : Data b where
  E k ω s := ω (b.x+k) * slope b.volume (b.x+k) s
  P k _ := (W⁻¹ : ℝ) • exchange b.volume (b.x+k)
  fault _ := ∅
  mesh _ _ := 0
  tag _ _ := 0

lemma reindex (hB : b.B = 1) {A : Type*} [AddCommMonoid A] (f : ℤ → A) :
    ∑ k ∈ b.cells, f (b.x+k) = ∑ z ∈ b.volume, f z := by
  refine sum_bij' (fun k _ => b.x+k) (fun z _ => z-b.x) ?_ ?_ ?_ ?_ (by intros; rfl)
  all_goals simp only [Grid.mem_volume,Grid.mem_cells,Grid.right,Grid.length,hB,one_mul]
  all_goals intros; omega

lemma cell_eq (hB : b.B = 1) (z : ℤ) : b.cell z = z-b.x := by
  simp [Grid.cell,hB]

lemma mem (hB : b.B = 1) (hk : k ∈ b.cells) : b.x+k ∈ b.around k R := by
  rw [Grid.mem_around,cell_eq hB,Grid.mem_volume,Grid.right,Grid.length,hB,one_mul]
  have := b.mem_cells.mp hk
  omega

lemma right_mem (hB : b.B = 1) (h : b.x+k+1 ∈ b.volume) :
    b.x+k+1 ∈ b.around k R := by
  rw [Grid.mem_around,cell_eq hB]
  exact ⟨h,by simp only [R]; omega,by simp only [R]; omega⟩

lemma diag_site {Λ : Finset ℤ} (z : ℤ) (u : ℝ) :
    realDiag (fun s => u * slope Λ z s) = ((u/2 : ℝ) : ℂ) • Z Λ z := by
  ext s t
  by_cases h : z ∈ Λ
  · by_cases he : s = t
    · subst t
      simp [Z,h,slope,Ising.siteZ,realDiag]
      ring
    · simp [Z,h,Ising.siteZ,realDiag,he]
  · simp [Z,h,slope,realDiag]

lemma energy_eq (hB : b.B = 1) (W : ℝ) (ω : Sample) (s : Config b.volume) :
    (data b W).diagonal ω s = ∑ z ∈ b.volume, ω z * slope b.volume z s :=
  reindex hB (fun z => ω z * slope b.volume z s)

lemma initial (hB : b.B = 1) (hW : 0 < W) (ω : Sample) :
    (data b W).Initial W ω := by
  refine ⟨1,one_mem _,Commute.one_left _,?_,?_⟩
  · have he : realDiag ((data b W).diagonal ω) =
        ∑ z ∈ b.volume, ((ω z/2 : ℝ):ℂ) • Z b.volume z := by
      simp_rw [← diag_site]
      ext s t
      by_cases h : s = t
      · subst t
        simp [realDiag,energy_eq hB,Matrix.sum_apply]
      · simp [realDiag,Matrix.sum_apply,h]
    have hp : (data b W).perturbation ω =
        ∑ z ∈ b.volume, (W⁻¹ : ℝ) • exchange b.volume z :=
      reindex hB (fun z => (W⁻¹ : ℝ) • exchange b.volume z)
    rw [coords,star_one,one_mul,mul_one,he,hp,H,Finset.smul_sum,add_comm,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [smul_add,← smul_assoc,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_mul]
    have hn : (W:ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    congr 2
    field_simp
  · intro Λ h
    simp only [map_one,coords,star_one,one_mul,mul_one]
    constructor
    · apply (exchange_supported Λ b.x).mono
      simp only [subset_iff,mem_insert,mem_singleton,mem_Icc,R,hB]
      omega
    · apply (exchange_supported Λ b.right).mono
      simp only [subset_iff,mem_insert,mem_singleton,mem_Icc,R,hB]
      omega

lemma dist_slope {Λ : Finset ℤ} (s t : Config Λ) (z : ℤ) :
    |slope Λ z s - slope Λ z t| ≤ 1 := by
  unfold slope
  split
  · unfold Ising.spin
    split <;> split <;> norm_num
  · simp

lemma dist_one {Λ : Finset ℤ} {s t : Config Λ} (i : ↥Λ) (hi : s i ≠ t i) :
    |slope Λ i s - slope Λ i t| = 1 := by
  simp only [slope,i.property,↓reduceDIte,Ising.spin]
  cases hs : s i <;> cases ht : t i <;> first | exact (hi (hs.trans ht.symm)).elim | norm_num

lemma pivot (hB : b.B = 1) (W : ℝ) (hK : 0 ≤ K)
    (s t : Config b.volume) (i : ↥b.volume) (j k : ℤ) (hi : s i ≠ t i)
    (hs : ∀ u : ↥b.volume, s u ≠ t u → u.val ∈ b.span j k) :
    (data b W).Separates K s t i j k := by
  refine ⟨fun _ => i,measurable_const,fun ω _ => ⟨?_,?_⟩⟩
  · exact b.mem_around.mpr ⟨i.property,by dsimp; omega,by dsimp; omega⟩
  intro ω' _ _ _
  let S := b.span (j-2*R) (k+2*R)
  let f := fun z : ℤ => (ω z-ω' z) * (slope b.volume z s - slope b.volume z t)
  have hsubset : b.span j k ⊆ S := by
    intro z hz
    exact b.mem_span.mpr ⟨(b.mem_span.mp hz).1,by have := b.mem_span.mp hz; omega⟩
  have hsum : (data b W).gap s t ω - (data b W).gap s t ω' = ∑ z ∈ S, f z := by
    simp only [Data.gap,energy_eq hB,← sum_sub_distrib]
    rw [sum_subset (s₁ := S) (s₂ := b.volume)
      (fun z hz => (b.mem_span.mp hz).1) (f := f) (by
        intro z hz hz'
        have he : s ⟨z,hz⟩ = t ⟨z,hz⟩ := by
          by_contra hn
          exact hz' (hsubset (hs ⟨z,hz⟩ hn))
        simp only [f,slope,hz,↓reduceDIte,Ising.spin,he,sub_self,mul_zero])]
    exact sum_congr rfl (fun z _ => by unfold f; ring)
  have hd : |f i| = |ω i-ω' i| := by simp only [f,abs_mul,dist_one i hi,mul_one]
  have hf : |∑ z ∈ S.erase i.val, f z| ≤
      Real.exp K * ∑ z ∈ S.erase i.val, |ω z-ω' z| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    unfold f
    rw [mul_comm (Real.exp K),abs_mul]
    exact mul_le_mul_of_nonneg_left ((dist_slope s t z).trans (Real.one_le_exp_iff.mpr hK))
      (abs_nonneg _)
  rw [hsum]
  change Real.exp (-K) * |ω i - ω' i| ≤ |∑ z ∈ S, f z| +
    Real.exp K * ∑ z ∈ S.erase i.val, |ω z - ω' z|
  have hremove : ∑ z ∈ S, f z - ∑ z ∈ S.erase i.val, f z = f i :=
    sub_eq_iff_eq_add.mpr (add_sum_erase _ _ (hsubset (hs i hi))).symm
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))).trans
    (hd.ge.trans ((by rw [← hremove]; exact abs_sub _ _ : |f i| ≤ |∑ z ∈ S, f z| + |∑ z ∈ S.erase i.val, f z|).trans
      (add_le_add le_rfl hf)))

lemma abs_slope (Λ : Finset ℤ) (z : ℤ) (s : Config Λ) : |slope Λ z s| ≤ 1 := by
  unfold slope
  split
  · unfold Ising.spin
    split <;> norm_num
  · simp

/-- The full energy of the exchange is paid in the initial error. In
particular we may use Q = log W without testing any field events. -/
theorem prepared (hB : b.B = 1) (hW : 0 < W) (hK : 0 ≤ K) (hQ : Q ≤ Real.log W) :
    Prepared (data b W) W T K Q where
  initial ω _ := initial hB hW ω
  fault_local k _ := by
    let _ : MeasurableSpace Sample := localSpace field (b.around k R)
    exact (MeasurableSet.empty : MeasurableSet (∅ : Set Sample))
  fault_bound _ _ V _ := by
    change disorder.real (∅ ∩ V) ≤ _
    rw [Set.empty_inter,measureReal_empty]
    positivity
  mesh_measurable _ _ := measurable_const
  mesh_count _ _ _ := by simp only [data,Nat.cast_zero]; exact Real.exp_pos _
  tag_local _ _ := measurable_const
  tag_count _ _ _ := by simp only [data,Nat.cast_zero]; exact Real.exp_pos _
  E_local k hk s := by
    let _ : MeasurableSpace Sample := localSpace field (b.around k R)
    have hm : Measurable (fun ω : Sample => ω (b.x+k)) := by
      intro E hE
      exact site_le_local (σ := field) (s := (b.around k R : Set ℤ))
        (i := b.x+k) (mem hB hk) _ ⟨E,hE,rfl⟩
    exact hm.mul_const _
  P_local _ _ := measurable_const
  E_support k hk ω := by
    simp only [data,diag_site]
    exact ((Z_supported b.volume _).mono (singleton_subset_iff.mpr (mem hB hk))).smul _
  P_support k hk ω := by
    have hs : Supported (b.around k R) (exchange b.volume (b.x+k)) := by
      by_cases h : b.x+k+1 ∈ b.volume
      · exact (exchange_supported _ _).mono (insert_subset (mem hB hk)
          (singleton_subset_iff.mpr (right_mem hB h)))
      · rw [exchange,dite_eq_right (fun e => h e.2)]
        exact Supported.zero _
    simpa only [data,← Complex.coe_smul] using hs.smul (W⁻¹:ℝ)
  P_selfAdjoint k _ _ := by
    simp only [data, IsSelfAdjoint, star_smul, star_trivial]
    exact congrArg (fun X : Op b.volume => (W⁻¹:ℝ) • X) (exchange_selfAdjoint _ _)
  P_commute k _ _ := by
    apply Commute.smul_left
    by_cases he : b.x+k = b.right
    · rw [exchange,dite_eq_right (fun e => by
        have := (b.mem_volume.mp e.2).2
        omega)]
      exact Commute.zero_left _
    exact exchange_commute_left _ he
  P_bound k _ _ _ := by
    simp only [data,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hW]
    refine (mul_le_of_le_one_right (by positivity) (exchange_norm_le _ _)).trans ?_
    rw [Real.exp_neg]
    exact (inv_le_inv₀ hW (Real.exp_pos _)).mpr ((Real.le_log_iff_exp_le hW).mp hQ)
  regularity k hk ω ω' _ _ _ h hh hx := by
    constructor
    · intro s
      simp only [data,← sub_mul,abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (abs_slope _ _ _)).trans ?_
      exact (hx _ (mem hB hk)).trans (le_mul_of_one_le_left hh (Real.one_le_exp_iff.mpr hK))
    · simp only [data,sub_self,norm_zero]
      positivity
  pivot := pivot hB W hK

end Bare

end Rotation

end Mbl.Heisenberg
