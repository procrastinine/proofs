import Kpz.Headline.TraceDyadicStep

/-!
# The first finite difference at two spatial momenta
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows

open Correlation Kpz.Transport

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {e c h x t M : ℝ} {C : Cutoff}


def splitSignal (C : Cutoff) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (h x e : ℝ) :=
  signal C G e (x+1/h) 0 * signal C (shiftedField G h) e (-1/h) 0

def gap (μ : Measure Ω) (C : Cutoff) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (h x e : ℝ) :=
  2*total μ (signal C G e x (-1)) - 2*total μ (splitSignal C G h x e)

private lemma offsets (hh : 0 < h) (hu : h ≤ 1/16) (he : 0 < e)
    (he' : e ≤ h) (hx : x ∈ Icc (0:ℝ) 5) :
    |x| ≤ 2/e ∧ |x+1/h| ≤ 2/e ∧ |-1/h| ≤ 2/e := by
  have hv : 5 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith)
  have hw : 2/h ≤ 2/e := by gcongr
  rw [abs_of_nonneg hx.1,abs_of_nonneg (add_nonneg hx.1 (by positivity)),abs_div,
    abs_neg,abs_one,abs_of_pos hh]
  rw [show 2/h = 2*(1/h) by ring] at hw
  exact ⟨by linarith [hx.2],by linarith [hx.2],by linarith⟩

variable [SFinite D.ν] (hf : Version D F G) (hi : Isometry D G Q)
  (hJ : ∀ᵐ k ∂brillouin, J.Good k) (hc : Regular C d) (hC : Derivatives C)
  (hd : 10^250 ≤ d) (hk : 0 ≤ c) (hM : 1 ≤ M) (hm : M ≤ 1/h)

include hf hi hJ hc hC hd hk hM hm

variable (hh₀ : 0 < h) (hd' : h ≤ 1/(16*(d:ℝ))) (hx : x ∈ Icc (0:ℝ) 5)
include hh₀ hd' hx

lemma JoinBound.initial (hj : JoinBound J C c h M x) :
    |gap D.ν C G h x h| ≤ 16*cost d c h M := by
  have hu : h ≤ 1/16 := hd'.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith [one hd]))
  have hh : h < 1/4 := by linarith
  obtain ⟨hx',ha,hb⟩ := offsets hh₀ hu hh₀ le_rfl hx
  let s : Slice h := ⟨h,x+1/h,0,0,hh₀,le_rfl,hh,ha,by norm_num,by norm_num⟩
  let t : Slice h := ⟨h,-1/h,0,h,hh₀,le_rfl,hh,hb,by norm_num,by
    rw [abs_of_pos hh₀]; linarith⟩
  let u : Slice h := ⟨h,x,-1,0,hh₀,le_rfl,hh,hx',by norm_num,by norm_num⟩
  obtain ⟨N,hn,hφ⟩ := hj
  have jk : 0 ≤ c*d*h := by positivity
  have H := s.two_compare J hf hc hC hd hh₀ hn hd' hi hJ hM hm jk t u hφ
  have hp : (s.penalty d+t.penalty d)+u.penalty d ≤ 3*(10^10*d*h) := by
    have h₁ := s.local_penalty hh₀ (by change h ≤ _; linarith) (by simp [s,hh₀.le]) d
    have h₂ := t.local_penalty hh₀ (by change h ≤ _; linarith)
      (by change |h| ≤ _; rw [abs_of_pos hh₀]) d
    have h₃ := u.local_penalty hh₀ (by change h ≤ _; linarith) (by simp [u,hh₀.le]) d
    linarith only [h₁,h₂,h₃]
  have hw := cost_local (one hd) hk hh₀ le_rfl (by linarith) hM hp
  simp only [rate,factor,div_self hh₀.ne',Real.one_rpow,mul_one,div_one] at hw
  rw [add_assoc (c*d*h)] at H
  have H' := H.trans hw
  simp only [Slice.classical,s,t,u,shift_zero] at H'
  unfold gap splitSignal
  rw [←mul_sub,abs_mul,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [H']

lemma gap_step (ht : StepBound J C c h M x (-1))
    (ha : StepBound J C c h M (x+1/h) 0) (hb : StepBound J C c h M (-1/h) 0)
    (e : ℝ) (he : 0 < e) (he' : 2*e ≤ h) :
    |gap D.ν C G h x (2*e) - gap D.ν C G h x e| ≤
      48*cost d c h M/factor h e := by
  have hu : h ≤ 1/16 := hd'.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith [one hd]))
  have hh : h < 1/4 := by linarith
  obtain ⟨hx',ha',hb'⟩ := offsets hh₀ hu he (by linarith) hx
  let a : Slice e := ⟨e,x+1/h,0,-h,he,le_rfl,by linarith,ha',by norm_num,by
    rw [abs_neg,abs_of_pos hh₀]; linarith⟩
  let b : Slice e := ⟨2*e,-1/h,0,h,by positivity,by linarith,he'.trans_lt hh,hb',
    by norm_num,by rw [abs_of_pos hh₀]; linarith⟩
  have h₁ := ht.cost_bound hf hi hJ hc hC hd hk hh hd' hM hm he he' hx' (by norm_num) none
  have h₂ := ha.cost_bound hf hi hJ hc hC hd hk hh hd' hM hm he he' ha' (by norm_num) (some b)
  let : SFinite (translate D h).ν := inferInstanceAs (SFinite D.ν)
  have h₃ := hb.cost_bound (hf.translate h) (hi.translate h) hJ hc hC hd hk hh hd' hM hm
    he he' hb' (by norm_num) (some a)
  simp only [Option.map_none,Option.getD_none,mul_one] at h₁
  simp only [Option.map_some,Option.getD_some,Slice.classical,a,b,shift_cancel,translate]
    at h₂ h₃
  rw [mul_comm (signal C (shiftedField G h) (2*e) (-1/h) 0),
    mul_comm (signal C (shiftedField G h) e (-1/h) 0)] at h₃
  unfold gap splitSignal
  rw [abs_le] at h₁ h₂ h₃ ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

end Comparison
end Kpz.Headline.Static
