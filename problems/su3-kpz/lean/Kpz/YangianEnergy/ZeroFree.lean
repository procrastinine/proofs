module

public import Kpz.YangianEnergy.HalfDisk
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A zero-free disk from approximate factorization

Normalize the partition functions to take value one at the origin.
If splitting a ring into two rings of nearly equal sizes costs an
exponentially small absolute error, the normalized partition functions
stay above any prescribed exponential lower bound on a sufficiently
small complex disk. Induction on the size needs continuity only for
a finite initial interval of ring sizes.
-/
@[expose] public section
noncomputable section

open Filter Set Topology Metric

namespace Kpz.Yangian.Thermodynamic



def Small (F : ℕ → ℂ → ℂ) :=
  ∃ R q : ℝ, 0 < R ∧ 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop,
    ∀ z : ℂ, ‖z‖ < R → ‖F n z‖ ≤ q^n

def Regular (P : ℕ → ℂ → ℂ) :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop,
    ∀ z : ℂ, ‖z‖ < R → a^n ≤ ‖P n z‖

def defect (P : ℕ → ℂ → ℂ) (e n : ℕ) (z : ℂ) :=
  P (2*n+e) z - P n z * P (n+e) z

lemma cube_above {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ a < b^3 := by
  let b := (a+3)/4
  have hp : 0 < b := by unfold b; positivity
  have hb : a < 3*b - 2 := by unfold b; linarith
  refine ⟨b,hp,by unfold b; linarith,?_⟩
  nlinarith [mul_nonneg (sq_nonneg (b-1)) (show 0 ≤ b+2 by positivity)]

private lemma split_step {P : ℕ → ℂ} {b : ℝ} {N : ℕ}
    (hb : 0 < b) (hb' : b < 1) (hn : 1 ≤ N)
    (hbase : ∀ n ∈ Icc N (2*N), 2*b^n ≤ ‖P n‖)
    (hstep : ∀ n, N ≤ n → ∀ e : ℕ, e ≤ 1 →
      ‖P (2*n+e) - P n * P (n+e)‖ ≤ (b^3)^n) :
    ∀ k, N ≤ k → 2*b^k ≤ ‖P k‖ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hs : k ≤ 2*N
    · exact hbase k ⟨hk,hs⟩
    let n := k/2
    let e := k%2
    have h₁ : N ≤ n := by unfold n; omega
    have h₂ : e ≤ 1 := by unfold e; omega
    have h₃ : k = 2*n+e := by unfold n e; omega
    have hl := ih n (by omega) h₁
    have hr := ih (n+e) (by omega) (by omega)
    have ht : 4*b^k ≤ ‖P n * P (n+e)‖ := by
      rw [norm_mul, show k = n+(n+e) by omega, pow_add]
      exact (show 4 * (b^n * b^(n+e)) = 2*b^n * (2*b^(n+e)) by ring).le.trans
        (mul_le_mul hl hr (by positivity) (norm_nonneg _))
    have he : ‖P k - P n * P (n+e)‖ ≤ b^k := by
      rw [h₃]
      refine (hstep n h₁ e h₂).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hb.le hb'.le (by omega)
    have hu := norm_le_norm_sub_add (P n * P (n+e)) (P k)
    rw [norm_sub_rev] at hu
    linarith [pow_pos hb k]

theorem regular_of_split {P : ℕ → ℂ → ℂ}
    (hc : ∀ᶠ n in atTop, ContinuousAt (P n) 0 ∧ P n 0 = 1)
    (hs : ∀ e, e ≤ 1 → Small (defect P e)) : Regular P := by
  intro a ha ha'
  obtain ⟨R,q,hR,hq,hq',h₀⟩ := hs 0 (by omega)
  obtain ⟨T,r,hT,hr,hr',h₁⟩ := hs 1 le_rfl
  obtain ⟨b,hb,hb',hb₃⟩ := cube_above
    (ha.trans_le (le_max_left a (max q r))) (max_lt ha' (max_lt hq' hr'))
  have h₄ := max_lt_iff.mp hb₃
  obtain ⟨h₅,h₆⟩ := max_lt_iff.mp h₄.2
  have ht : Tendsto (fun n : ℕ => 2*b^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hc.and (h₀.and (h₁.and (ht.eventually (gt_mem_nhds one_pos))))))
  have hbase : ∀ᶠ z in 𝓝 (0:ℂ), ∀ n ∈ Icc N (2*N), 2*b^n ≤ ‖P n z‖ := by
    refine (eventually_all_finite (finite_Icc _ _)).mpr ?_
    intro n hn
    obtain ⟨_,⟨hu,hv⟩,_,_,he⟩ := hN n hn.1
    have hh : 2*b^n < ‖P n 0‖ := by rw [hv,norm_one]; exact he
    exact (hu.norm.eventually (lt_mem_nhds hh)).mono fun _ h => le_of_lt h
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hbase
  refine ⟨min ε (min R T),lt_min hε (lt_min hR hT),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  obtain ⟨hz,hw⟩ := lt_min_iff.mp hz
  have hbz := he (y := z) (by simpa using hz)
  have hab : a ≤ b := h₄.1.le.trans (by
    simpa using pow_le_pow_of_le_one hb.le hb'.le (show 1 ≤ 3 by omega))
  refine (pow_le_pow_left₀ ha.le hab _).trans ((le_mul_of_one_le_left (pow_pos hb n).le
    (by norm_num : (1:ℝ) ≤ 2)).trans (split_step (P := fun k => P k z) hb hb'
      (hN N le_rfl).1 hbz ?_ n hn))
  intro k hk e he'
  obtain ⟨_,_,hf,hg,_⟩ := hN k hk
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact (hf z (lt_min_iff.mp hw).1).trans (pow_le_pow_left₀ hq.le h₅.le _)
  exact (hg z (lt_min_iff.mp hw).2).trans (pow_le_pow_left₀ hr.le h₆.le _)

end Kpz.Yangian.Thermodynamic
