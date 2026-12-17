import Kpz.ThermalDefect.Last

/-!
# Geometric convergence of boundary partition functions

The bulk and the end interaction vary independently in norm balls. A
positive lower bound is only needed for the last physical bond, so the
interaction at the other end can be any complex matrix.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect


variable {d n k l : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Nonempty α] [Nonempty γ]
    {η : Bond d} {β D : ℝ}


lemma contact_herm (η : Bond d) : (contact η)ᴴ = contact η := by
  change (reindex (Equiv.prodComm (Fin d) (Fin d)) (Equiv.prodComm (Fin d) (Fin d))
    (reindex (cfgEquiv d).symm (cfgEquiv d).symm η.h))ᴴ = _
  rw [conjTranspose_reindex,conjTranspose_reindex,η.herm]
  rfl

variable {K M : ℝ} {X : Joint α d (n+1)} {A : Term α d}

lemma value_pos (h : Xᴴ = X) (η : Bond d) (β : ℝ) :
    0 < (value η β X).re ∧ (value η β X).im = 0 := by
  have h₀ := free_herm (n:=n) (α:=α) η
  have h₁ : (free η α n + X)ᴴ = free η α n + X := by rw [conjTranspose_add,h₀,h]
  have hp := partition_pos _ β h₁
  have hq := partition_pos _ β h₀
  have e {G : Joint α d (n+1)} (hg : Gᴴ = G) :
      partition G β = ((partition G β).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact partition_im _ β hg
  rw [value,e h₁,e h₀,← Complex.ofReal_div,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_pos hp hq,rfl⟩

lemma value_lower {i : Fin (n+1)} (hk : ‖η.h‖ ≤ K) (β : ℝ) (hx : OnSite i X)
    (hb : ‖X‖ ≤ D) (hh : Xᴴ = X) :
    (cost K β D)⁻¹ ≤ (value η β X).re := by
  have h₀ := free_herm (n:=n) (α:=α) η
  have h₁ : (free η α n + X)ᴴ = free η α n + X := by rw [conjTranspose_add,h₀,hh]
  have h₂ := (norm_nonneg _).trans hb
  have hp := ratio_norm η i X 0 (-β) hx (zero_onSite _) h₂ hb (norm_zero.trans_le h₂) n
  rw [← relative_eq,add_zero] at hp
  have ht := (norm_gibbs_le _ _ β h₁).trans (hp.trans (local_cost hk β D))
  rw [Auxiliary.normalizer,← inv_div,← value,norm_inv] at ht
  obtain ⟨hpos,hi⟩ := value_pos hh η β
  have hv : value η β X = ((value η β X).re : ℂ) := Complex.ext rfl hi
  rw [hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at ht
  exact (inv_le_comm₀ (cost_pos K β D) hpos).mpr ht

lemma single_pos (h : Aᴴ = A) (η : Bond d) (β : ℝ) (n : ℕ) :
    0 < (single η β A n).re ∧ (single η β A n).im = 0 :=
  value_pos (by rw [← thA_conjTranspose,h]) η β

lemma single_lower (hk : ‖η.h‖ ≤ K) (β : ℝ) (hb : ‖A‖ ≤ D) (h : Aᴴ = A) (n : ℕ) :
    (cost K β D)⁻¹ ≤ (single η β A n).re :=
  value_lower hk β (term_on _ A) ((term_norm _ _).trans hb)
    (by rw [← thA_conjTranspose,h])

lemma step_error (L : Buffer M) (hk : ‖η.h‖ ≤ K) (hm : correctionBound η (β/2) ≤ M)
    (hb : ‖A‖ ≤ K) (hl : 4*l+2 ≤ n) :
    ‖single η β A (n+1) - single η β A n‖ ≤
      loss L K β K * cost K β K * L.q⁻¹^l := by
  have hf := (term_norm (Fin.last n) (contact η)).trans ((contact_norm η).trans hk)
  have h := separation L hk hm (term_on 0 A) (term_on (Fin.last n) (contact η))
    ((term_norm _ _).trans hb) hf hl
  rw [← step_identity] at h
  change ‖single η β A (n+1) * edge η β n - single η β A n * edge η β n‖ ≤ _ at h
  rw [← sub_mul,norm_mul] at h
  have hp : (cost K β K)⁻¹ ≤ ‖edge η β n‖ :=
    (value_lower hk β (term_on _ _) hf
      (by rw [← thA_conjTranspose,contact_herm])).trans (Complex.re_le_norm _)
  have he := (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans h
  rw [← div_eq_mul_inv,div_le_iff₀ (cost_pos _ _ _),mul_right_comm] at he
  exact he


/-- All constants are independent of the dimensions of the site and the register. -/
theorem uniform_steps (K β : ℝ) (hK : 0 ≤ K) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      (η : Bond d) (A : Term α d), ‖η.h‖ ≤ K → ‖A‖ ≤ K →
      ‖single η β A (n+1) - single η β A n‖ ≤ C * r^n := by
  let M := 2 * Real.exp (2 * (4 * |β/2| * K) * Real.exp (4 * |β/2| * K))
  have hm : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by positivity))
  obtain ⟨L⟩ := buffer_exists hm
  let r := Real.sqrt (Real.sqrt L.q⁻¹)
  have hq := L.qpos
  have h : r^4 = L.q⁻¹ := by
    rw [show (4:ℕ) = 2 * 2 by decide,pow_mul]
    unfold r
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    by_contra! he
    have hg := one_le_pow₀ he (n:=4)
    rw [h] at hg
    exact (inv_lt_one_of_one_lt₀ L.rate).not_ge hg
  let D := loss L K β K * cost K β K
  have hd : 0 < D := mul_pos (loss_pos _ _ _ _) (cost_pos _ _ _)
  refine ⟨D/r^5,r,by positivity,hr,hr',?_⟩
  intro n hn d _ α _ _ _ η A hk ha
  have hp : correctionBound η (β/2) ≤ M := by
    unfold M correctionBound localityFactor
    gcongr
  let l := (n-2)/4
  refine (step_error L hk hp ha (by unfold l; omega : 4*l+2 ≤ n)).trans ?_
  change D * L.q⁻¹^l ≤ _
  rw [← h,← pow_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le
    (by unfold l; omega)) hd.le

def limit (η : Bond d) (β : ℝ) (A : Term α d) : ℂ :=
  limUnder atTop (single η β A)

theorem single_limit (η : Bond d) (β : ℝ) (A : Term α d) :
    Tendsto (single η β A) atTop (𝓝 (limit η β A)) := by
  let K := max ‖η.h‖ ‖A‖
  obtain ⟨C,r,_,_,hr,h⟩ := uniform_steps K β (le_max_of_le_left (norm_nonneg _))
  have hs (n : ℕ) :
      dist (single η β A (n+2)) (single η β A (n+1+2)) ≤ C*r^2 * r^n := by
    rw [dist_eq_norm, norm_sub_rev,mul_assoc,← pow_add,add_comm 2 n,Nat.add_right_comm n 1 2]
    exact h _ (by omega) _ _ (le_max_left _ _) (le_max_right _ _)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=fun n => single η β A (n+2)) r (C*r^2) hr hs)
  have he := (tendsto_add_atTop_iff_nat 2).mp ha
  rw [limit,he.limUnder_eq]
  exact he

theorem limit_bound (hk : ‖η.h‖ ≤ K) (hb : ‖A‖ ≤ D) (β : ℝ) :
    ‖limit η β A‖ ≤ cost K β D :=
  le_of_tendsto (single_limit η β A).norm (Eventually.of_forall fun _ =>
    value_bound hk β (term_on _ A) ((term_norm _ _).trans hb))

theorem limit_pos (η : Bond d) (β : ℝ) (h : Aᴴ = A) :
    0 < (limit η β A).re ∧ (limit η β A).im = 0 := by
  have ht := single_limit η β A
  constructor
  · exact (inv_pos.mpr (cost_pos ‖η.h‖ β ‖A‖)).trans_le
      (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (Eventually.of_forall fun n => single_lower le_rfl β le_rfl h n))
  · exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (single_pos h η β n).2.symm))

end Kpz.ThermalDefect
