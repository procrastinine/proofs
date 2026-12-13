module

public import Squeezing.HybridGibbs

@[expose] public section

/-!
# Two comparisons of Gibbs expectations

The first comparison changes a Hamiltonian only on a rare set of levels.
The second changes the temperature and uses the energy difference to
control every bounded observable.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Distance

open ChainOperators HybridGibbs GuardHilbert Conjecture
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def avg (U F : ι → ℝ) := (∑ i, U i*F i)/(∑ i, U i)

theorem positive {U : ι → ℝ} (hU : ∀ i, 0 < U i) : 0 < ∑ i, U i :=
  Finset.sum_pos (fun i _ => hU i) Finset.univ_nonempty

theorem avg_bound {U F : ι → ℝ} {M : ℝ} (hU : ∀ i, 0 < U i)
    (hf : ∀ i, |F i| ≤ M) : |avg U F| ≤ M := by
  rw [avg,abs_div,abs_of_pos (positive hU),div_le_iff₀ (positive hU),Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (hU i),mul_comm M]
  exact mul_le_mul_of_nonneg_left (hf i) (hU i).le

/-- Both the weights and the observable may change on the exceptional
set. The larger of the two unnormalized weights bounds its cost. -/
theorem rare {U V F G : ι → ℝ} {M : ℝ} (p : ι → Prop) [DecidablePred p]
    (hV : ∀ i, 0 < V i) (hw : ∀ i, V i ≤ U i)
    (hf : ∀ i, |F i| ≤ M) (hg : ∀ i, |G i| ≤ M)
    (he : ∀ i, ¬p i → V i = U i ∧ F i = G i) :
    |avg U F - avg V G| ≤ 2*M*((∑ i, if p i then U i else 0)/(∑ i, U i)) := by
  let a := avg V G
  have ha : |a| ≤ M := avg_bound hV hg
  have hu := positive (fun i => (hV i).trans_le (hw i))
  have hv : a * (∑ i, V i) = ∑ i, V i*G i := div_mul_cancel₀ _ (positive hV).ne'
  let z (i : ι) := U i*F i - V i*G i - a*(U i - V i)
  have hz : avg U F - a = (∑ i, z i)/(∑ i, U i) := by
    unfold z
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      Finset.sum_sub_distrib,mul_sub,hv]
    unfold avg
    field_simp
    ring
  have hp (i : ι) : |z i| ≤ 2*M*(if p i then U i else 0) := by
    have h := hV i
    have h' := h.trans_le (hw i)
    by_cases hi : p i
    · rw [ite_eq_left hi]
      have h₁ : |U i*F i| ≤ U i*M := by
        rw [abs_mul,abs_of_pos h']
        exact mul_le_mul_of_nonneg_left (hf i) h'.le
      have h₂ : |V i*G i| ≤ V i*M := by
        rw [abs_mul,abs_of_pos h]
        exact mul_le_mul_of_nonneg_left (hg i) h.le
      have h₃ : |a*(U i - V i)| ≤ M*(U i - V i) := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hw i))]
        exact mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (hw i))
      apply (abs_sub _ _).trans
      apply (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans
      exact le_of_eq (by ring)
    · simp [z,hi,(he i hi).1,(he i hi).2]
  change |avg U F - a| ≤ _
  rw [hz,abs_div,abs_of_pos hu,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hu.le
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hp i)

omit [Fintype ι] [Nonempty ι] in
private theorem scalar_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) :
    (x-y)^2 ≤ (x+y) * ((x-y)*(Real.log x - Real.log y)) := by
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at hu
  have hg : x-y ≤ x*(Real.log x - Real.log y) := by linarith only [hu]
  have hr := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h)
  have hd : 0 ≤ y*((x-y)*(Real.log x - Real.log y)) :=
    mul_nonneg hy.le (mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.log_le_log hy h)))
  linarith only [hr,hd]

omit [Fintype ι] [Nonempty ι] in
theorem scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)^2 ≤ (x+y) * ((x-y)*(Real.log x - Real.log y)) := by
  rcases le_total y x with h|h
  · exact scalar_one hx hy h
  · linarith only [scalar_one hy hx h]

omit [Fintype ι] [Nonempty ι] in
private theorem young {x y f M : ℝ} (hx : 0 < x) (hy : 0 < y) (hf : |f| ≤ M) (d : ℝ) :
    2*d*((x-y)*f) ≤ d^2/2*(x+y) + 2*M^2*((x-y)*(Real.log x - Real.log y)) := by
  have hs := scalar hx hy
  have h₁ := mul_le_mul_of_nonneg_left hs (sq_nonneg M)
  have h₂ := pow_le_pow_left₀ (abs_nonneg f) hf 2
  rw [sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (x-y))
  apply (mul_le_mul_iff_left₀ (add_pos hx hy)).mp
  linarith only [h₁,h₃,sq_nonneg (d*(x+y)-2*(x-y)*f)]

omit [Nonempty ι] in
theorem symm_entropy {U V F : ι → ℝ} {M : ℝ} (hU : ∀ i, 0 < U i)
    (hV : ∀ i, 0 < V i) (hu : ∑ i,U i = 1) (hv : ∑ i,V i = 1)
    (hf : ∀ i, |F i| ≤ M) :
    (∑ i, (U i - V i)*F i)^2 ≤
      2*M^2 * ∑ i, (U i - V i)*(Real.log (U i) - Real.log (V i)) := by
  let d := ∑ i, (U i - V i)*F i
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => young (hU i) (hV i) (hf i) d)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ←Finset.mul_sum,Finset.sum_add_distrib,hu,hv] at h
  unfold d at h
  linarith only [h]

def boltzmann (E : ι → ℝ) (β : ℝ) (i : ι) := Real.exp (-β*E i)

def partition (E : ι → ℝ) (β : ℝ) := ∑ i, boltzmann E β i

def law (E : ι → ℝ) (β : ℝ) (i : ι) := boltzmann E β i / partition E β

theorem partition_pos (E : ι → ℝ) (β : ℝ) : 0 < partition E β :=
  positive (fun _ => Real.exp_pos _)

theorem law_pos (E : ι → ℝ) (β : ℝ) (i : ι) : 0 < law E β i :=
  div_pos (Real.exp_pos _) (partition_pos E β)

theorem sum_law (E : ι → ℝ) (β : ℝ) : ∑ i, law E β i = 1 := by
  unfold law
  rw [←Finset.sum_div]
  exact div_self (partition_pos E β).ne'

theorem log_law (E : ι → ℝ) (β : ℝ) (i : ι) :
    Real.log (law E β i) = -β*E i - Real.log (partition E β) := by
  rw [law,boltzmann,Real.log_div (Real.exp_pos _).ne' (partition_pos E β).ne',Real.log_exp]

omit [Nonempty ι] in
theorem diff_avg (E F : ι → ℝ) (β γ : ℝ) :
    ∑ i, (law E β i - law E γ i)*F i =
      avg (boltzmann E β) F - avg (boltzmann E γ) F := by
  simp only [sub_mul,Finset.sum_sub_distrib,law,div_mul_eq_mul_div,
    ←Finset.sum_div,partition,avg]

/-- Energy controls all bounded expectations at different temperatures,
even when no heat-capacity estimate is available. -/
theorem temperature {E F : ι → ℝ} {M : ℝ} (hf : ∀ i, |F i| ≤ M) (β γ : ℝ) :
    (avg (boltzmann E β) F - avg (boltzmann E γ) F)^2 ≤ 2*M^2 * |γ-β| *
      |avg (boltzmann E β) E - avg (boltzmann E γ) E| := by
  have h := symm_entropy (law_pos E β) (law_pos E γ) (sum_law E β) (sum_law E γ) hf
  have he (i : ι) :
      (law E β i-law E γ i)*(Real.log (law E β i)-Real.log (law E γ i)) =
        (γ-β)*((law E β i-law E γ i)*E i) +
        (Real.log (partition E γ)-Real.log (partition E β))*(law E β i-law E γ i) := by
    rw [log_law,log_law]
    ring
  simp_rw [he] at h
  rw [diff_avg,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,diff_avg,
    Finset.sum_sub_distrib,sum_law,sum_law,sub_self,mul_zero,add_zero] at h
  apply h.trans
  rw [mul_assoc _ |γ-β|,←abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

variable {N : ℕ}

theorem gibbs_temperature (H A : Op N) (hH : H.toLinearMap.IsSymmetric)
    {M : ℝ} (hA : ∀ v : Space N, ‖v‖=1 → |expval A v| ≤ M) (β γ : ℝ) :
    (gibbs H A β - gibbs H A γ)^2 ≤
      2*M^2 * |γ-β| * |gibbs H H β - gibbs H H γ| := by
  obtain ⟨B,E,hE⟩ := eigenbasis H hH
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [gibbs_diagonal H A β B E hE,gibbs_diagonal H A γ B E hE,
    gibbs_diagonal H H β B E hE,gibbs_diagonal H H γ B E hE]
  simp_rw [level_expval _ _ _ (B.norm_eq_one _) (hE _)]
  exact temperature (E := E) (F := fun i => expval A (B i))
    (fun i => hA _ (B.norm_eq_one i)) β γ

theorem norm_bound (A : Op N) (v : Space N) (hv : ‖v‖=1) : |expval A v| ≤ ‖A‖ := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm v (A v)).trans
  rw [hv,one_mul]
  simpa only [hv,mul_one] using A.le_opNorm v

end Squeezing.QuarticThermal.Distance
