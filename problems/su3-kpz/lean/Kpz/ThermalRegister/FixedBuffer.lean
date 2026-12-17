import Kpz.ThermalRegister.RootBuffer

/-!
# Thermal buffers at a fixed register size

A finite tracial hitting time suffices for exponential decay, with
a constant that may depend on the size. This deals with finite
exceptions to the uniform tensor estimates.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

open Real Kpz.Experiment Kpz.Singlet Kpz.ThermalTransport

variable [NeZero d] [Nonempty α] {η : Bond d} {β M : ℝ} {R : Gate α d} {s : ℕ}

theorem raise_buffer {K K' : ℝ} {p p' : ℕ} {f : ℕ → ℝ}
    (h : BufferDecay K p s f) (hs : 1 ≤ s) (hK : 0 < K) (hk : K ≤ K') (hp : p ≤ p') :
    BufferDecay K' p' s f := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl : 0 < log (2*(s:ℝ)) := log_pos (by linarith)
  have hK' := hK.trans_le hk
  intro k
  refine (h k).trans ?_
  have h₁ : 1 ≤ (s:ℝ)+(k+1) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  gcongr

theorem finite_decay {J : Type} [Fintype J] [Nonempty J] (w : J → ℕ → ℝ)
    (h : ∀ i, ∃ c H : ℝ, 0 < c ∧ 0 < H ∧
      ∀ k, w i k ≤ H * exp (-c*((k:ℝ)+1))) :
    ∃ c H : ℝ, 0 < c ∧ 0 < H ∧
      ∀ i k, w i k ≤ H * exp (-c*((k:ℝ)+1)) := by
  choose c H hc hH hw using h
  obtain ⟨i,_,hi⟩ := exists_min_image univ c univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ H univ_nonempty
  refine ⟨c i,H j,hc i,hH j,fun l k => (hw l k).trans ?_⟩
  have := hH l
  have := hH j
  exact mul_le_mul (hj l (mem_univ _)) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (hi l (mem_univ _))) (by positivity)))
    (exp_pos _).le (hH j).le

theorem fixed_buffer (η : Bond d) (β : ℝ)
    (hs : 1 ≤ s) (hr : Rotates R A S.V) (hsk : R.Rᴴ = -R.R)
    (h : Absorbs (A:=A) Sec R M) :
    ∃ K : ℝ, 0 < K ∧ BufferDecay K 1 s (weightedStep η β R) ∧
      BufferDecay K 1 s (reverseWeight η β R) := by
  obtain ⟨hM,m,hz,hp,ht,hb⟩ := h
  have ha := absorbs_of_supersolution Sec R (D:=S.V.T) (fun b => (hr b).eq) m hz hp ht hb
  have hc₀ : 0 < log 2 / 2 := div_pos (log_pos (by norm_num)) (by norm_num)
  have hl₀ : 0 < 2*M+1 := by linarith
  let w (i : Bool × α × α) (k : ℕ) :=
    let X := Matrix.single i.2.1 i.2.2 (1:ℂ)
    if i.1 then thermal η β (residual (registerSweep R X (k+1)))
      else thermal η β (residual (rightRegister R X (k+1)))
  have hw (i) : ∃ c H : ℝ, 0 < c ∧ 0 < H ∧
      ∀ k, w i k ≤ H * exp (-c*((k:ℝ)+1)) := by
    rcases i with ⟨b,a,a'⟩
    cases b
    · exact right_decay η β (suffix_of_skew R ha hsk) hc₀ hl₀ _
    exact register_decay η β ha hc₀ hl₀ _
  obtain ⟨c,H,hc,hH,hdec⟩ := finite_decay w hw
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl : 0 < log (2*(s:ℝ)) := log_pos (by linarith)
  let T := ((s:ℝ)^2 * log (2*s))⁻¹
  have hT : 0 < T := by unfold T; positivity
  have hT' : T*(s:ℝ)^2*log (2*s) = 1 := by
    unfold T
    rw [mul_assoc,inv_mul_cancel₀ (by positivity)]
  let K := max (cost η β H * (Fintype.card α:ℝ)^4) (T/c)
  have hK : 0 < K := lt_of_lt_of_le (div_pos hT hc) (le_max_right ..)
  have hlead (k : ℕ) :
      cost η β H * 1^2 * (Fintype.card α:ℝ)^4 * (k+1) * exp (-c*((k:ℝ)+1)/1) ≤
        K * (s+((k:ℝ)+1))^1 * exp (-(((k:ℝ)+1) / (K*s^2*log (2*s)))) := by
    have h₀ := exponential_bound hs' (by positivity : 0 ≤ (k:ℝ)+1) hc hT
      (show T / c ≤ K from le_max_right ..)
    rw [hT'] at h₀
    rw [one_pow,mul_one,pow_one]
    exact mul_le_mul (mul_le_mul (le_max_left ..) (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by positivity) hK.le) h₀ (exp_pos _).le (by positivity)
  have hsingle (x : Bool) (a b : α) (k : ℕ) :
      w (x,a,b) k ≤ H * (1 * Fintype.card α:ℝ)^2 * exp (-c*((k:ℝ)+1)/1) := by
    rw [div_one,one_mul]
    apply le_trans (hdec _ _)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hH.le (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α:=α))))
      (exp_pos _).le
  have hz' := stepCost_nonneg η β
  refine ⟨K,hK,fun k => ?_,fun k => ?_⟩
  · exact le_trans (step_sum (B:=1) hH.le hz' (le_add_of_nonneg_left zero_le_one)
      _ k (fun a b => hsingle true a b k)) (hlead k)
  rw [reverseWeight, reverseStep, ← one_mul (∑ _a, ∑ _b, _)]
  exact le_trans (step_sum (B:=1) hH.le zero_le_one (le_add_of_nonneg_right hz')
    _ k (fun a b => hsingle false a b k)) (hlead k)

end Kpz.ThermalRegister
