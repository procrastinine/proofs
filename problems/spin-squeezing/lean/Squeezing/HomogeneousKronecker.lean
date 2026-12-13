module

public import Squeezing.HomogeneousWaiting
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# A continuous-time Kronecker theorem for finite lists

An exact integer relation among the frequencies must annihilate the
target phases. This condition also suffices for arbitrarily late
positive-time approximation, including when there are degeneracies.
-/

noncomputable section
namespace Squeezing.Homogeneous

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {E F : ι → ℝ} {ε : ℝ}

def Spans (E F : ι → ℝ) : Prop :=
  ∀ n : ι → ℤ, dot n E = 0 → dot n F = 0

def Compatible (E F : ι → ℝ) : Prop :=
  ∀ n : ι → ℤ, dot n E = 0 → phase (dot n F) = 1

def Recurs (E F : ι → ℝ) : Prop :=
  ∀ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, L < t ∧ ∀ i, ‖phase (t*E i)-phase (F i)‖ < ε

theorem Spans.compatible (h : Spans E F) : Compatible E F := by
  intro n hn
  rw [h n hn,phase_zero]

theorem dot_scale (n : ι → ℤ) (X : ι → ℝ) (a : ℝ) :
    dot n (fun i => a*X i) = a*dot n X := by
  rw [dot,dot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Spans.scale (h : Spans E F) (a : ℝ) : Spans E (fun i => a*F i) := by
  intro n hn
  rw [dot_scale,h n hn,mul_zero]

theorem dot_phase (n : ι → ℤ) (X : ι → ℝ) :
    phase (dot n X) = ∏ i, phase (X i)^(n i) := by
  simp only [phase,dot,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Finset.sum_mul,mul_assoc,Complex.exp_sum,Complex.exp_int_mul]

theorem Compatible.gap (h : Compatible E F) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ PhaseGap M E F δ := by
  classical
  let I := ι → Set.Icc (-(M:ℤ)) M
  let n (k : I) (i : ι) := (k i).val
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k : I, phase (dot (n k) F) ≠ 1 → δ ≤ |dot (n k) E| := by
    apply eventually_all.mpr
    intro k
    by_cases hk : phase (dot (n k) F) = 1
    · exact Eventually.of_forall fun _ hn => False.elim (hn hk)
    have hp := abs_pos.mpr (mt (h (n k)) hk)
    exact ((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds).mono fun _ hu _ => hu.le
  obtain ⟨δ,hδ,hg⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and hh).exists
  exact ⟨δ,hδ,fun m hm => hg (fun i => ⟨m i,abs_le.mp (hm i)⟩)⟩

theorem accurate (ι : Type*) [Fintype ι] (hε : 0 < ε) (hh : ε ≤ 1) :
    ∀ᶠ M in atTop, (1-ε^2/4)^M < 1/(2*count ι M) := by
  let r := 1-ε^2/4
  have hr : 0 ≤ r := by unfold r; nlinarith
  have hs : r < 1 := by unfold r; nlinarith
  let d := Fintype.card ι
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d hr hs).const_mul
    (2*(2:ℝ)^d)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one,eventually_ge_atTop 1] with M hu hM
  have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [lt_div_iff₀' (by unfold count; positivity)]
  calc
    _ ≤ 2*(2*M:ℝ)^d * r^M := by
      change 2*((M:ℝ)+1)^d * r^M ≤ _
      gcongr
      linarith only [h₁]
    _ = 2*(2:ℝ)^d * ((M:ℝ)^d*r^M) := by rw [mul_pow]; ring
    _ < 1 := hu

theorem Compatible.positive (h : Compatible E F) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, ‖phase (t*E i)-phase (F i)‖ < ε := by
  have hp := lt_min hε zero_lt_one
  obtain ⟨M,hM⟩ := (accurate ι hp (min_le_right _ _)).exists
  obtain ⟨δ,hδ,hg⟩ := h.gap M
  obtain ⟨t,ht,hx⟩ := quantitative_phase hg hδ hp hM
    (show 8*count ι M ≤ 8*count ι M/δ*δ by rw [div_mul_cancel₀ _ hδ.ne'])
  exact ⟨t,ht.1,fun i => (hx i).trans_le (min_le_left _ _)⟩

theorem Compatible.recurs (h : Compatible E F) : Recurs E F := by
  intro L ε hε
  let G i := F i-L*E i
  have hg : Compatible E G := by
    intro n hn
    have he : dot n G = dot n F - L*dot n E := by
      unfold G dot
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [he,hn,mul_zero,sub_zero,h n hn]
  obtain ⟨t,ht,hx⟩ := hg.positive hε
  refine ⟨L+t,by linarith,fun i => ?_⟩
  rw [phase_distance,show (L+t)*E i - F i = t*E i-G i by unfold G; ring,←phase_distance]
  exact hx i

theorem Recurs.compatible (h : Recurs E F) : Compatible E F := by
  intro n hn
  choose t _ ht using fun k : ℕ => h 0 (1/((k:ℝ)+1)) (by positivity)
  have hv (i : ι) : Tendsto (fun k => phase (t k*E i)) atTop (𝓝 (phase (F i))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (ht k i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun k => ∏ i, phase (t k*E i)^(n i)) atTop
      (𝓝 (∏ i, phase (F i)^(n i))) :=
    tendsto_finsetProd _ (fun i _ => (hv i).zpow₀ (n i) (Or.inl (Complex.exp_ne_zero _)))
  rw [dot_phase]
  apply tendsto_nhds_unique hu
  apply tendsto_const_nhds.congr'
  filter_upwards with k
  rw [←dot_phase n (fun i => t k*E i),dot_scale,hn,mul_zero,phase_zero]

theorem kronecker : Recurs E F ↔ Compatible E F :=
  ⟨Recurs.compatible,Compatible.recurs⟩

theorem Spans.recurs (h : Spans E F) : Recurs E F := h.compatible.recurs

end Squeezing.Homogeneous
