import Kpz.Profile.WaveUniformClockLimit

/-!
# Approximating several translations by a single list

Each prescribed time can be realized as a sum of squared line
widths with arbitrarily small individual widths. Concatenating the
lists preserves every weighted sum in the rapidity exactly, while
the errors of the phase approximations add in the second norm.
-/

noncomputable section

open Filter MeasureTheory Kpz.Profile.Scatter

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ} {n : ℕ} {δ : ℝ}

lemma Close.mul_left {f g h : Ω → ℂ} (hc : Close μ f g δ)
    (hm : Measurable h) (hu : ∀ y, ‖h y‖ = 1) : Close μ (h*f) (h*g) δ := by
  have he : ∀ᵐ y ∂μ, ‖(f-g) y‖ = ‖(h*f-h*g) y‖ := by
    filter_upwards with y
    rw [← mul_sub,Pi.mul_apply,norm_mul,hu,one_mul]
  have hf : AEStronglyMeasurable (h*f-h*g) μ := by
    rw [← mul_sub]
    exact hm.aestronglyMeasurable.mul hc.finite.aestronglyMeasurable
  refine ⟨hc.finite.congr_norm hf he,?_⟩
  rw [← toReal_eLpNorm,← eLpNorm_congr_norm_ae hc.finite.aestronglyMeasurable hf he,toReal_eLpNorm]
  exact hc.bound

lemma Close.multiply {f g h j : Ω → ℂ} {ε : ℝ} (ha : Close μ f g δ) (hb : Close μ h j ε)
    (hf : Measurable f) (hu : ∀ y, ‖f y‖ = 1) (hj : Measurable j) (hv : ∀ y, ‖j y‖ = 1) :
    Close μ (f*h) (g*j) (δ+ε) := by
  have hh := ha.mul_left hj hv
  rw [mul_comm j f,mul_comm j g] at hh
  rw [add_comm]
  exact (hb.mul_left hf hu).trans hh

def request (D : Cut Ω) (A : List (ℝ × ℝ)) : Ω → ℂ :=
  (A.map (fun u => displacement D u.1 u.2)).prod

lemma request_unit (A : List (ℝ × ℝ)) (y : Ω) : ‖request D A y‖ = 1 := by
  induction A with
  | nil => simp [request]
  | cons a A ih =>
    change ‖displacement D a.1 a.2 y * request D A y‖ = 1
    rw [norm_mul,ih,mul_one]
    exact Complex.norm_exp_I_mul_ofReal _

lemma request_measurable (hm : ∀ b, Measurable (D.p b)) (A : List (ℝ × ℝ)) :
    Measurable (request D A) := by
  induction A with
  | nil => exact measurable_const
  | cons a A ih =>
    have h : Measurable (displacement D a.1 a.2) := by unfold displacement phase; fun_prop
    exact h.mul ih

def reading (n : ℕ) (A : List RowLabel) (g : ℝ → ℝ) :=
  (A.map fun i => i.r^2/((n:ℝ)+1) * g i.v).sum

def prescribed (S : List (ℝ × ℝ)) (g : ℝ → ℝ) := (S.map fun x => x.2 * g x.1).sum

lemma reading_one (n : ℕ) (A : List RowLabel) : reading n A (fun _ => 1) = duration n id A := by
  simp [reading,duration]

lemma list_mul (L : List ℝ) (a : ℝ) : L.sum * a = (L.map (· * a)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [add_mul,ih]

lemma Travels.reading {A : List RowLabel} {a t : ℝ} (h : Travels D F n a t δ A)
    (g : ℝ → ℝ) : reading n A g = t * g a := by
  rw [← h.length,duration,list_mul,RankOne.reading,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  simp only [Function.comp_apply,id_eq,(h.fixed _ hi).1]

structure Readings (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) (n : ℕ)
    (J : List (ℝ × ℝ)) (δ : ℝ) (A : List RowLabel) : Prop where
  narrow : ∀ i ∈ A, i.r ≤ δ ∧ ∃ u ∈ J, i.v = u.1
  cost : ∀ g : ℝ → ℝ, reading n A g = prescribed J g
  close : Close D.ν (signal F id A) (request D J) δ

theorem Origin.readings (h : Origin D F n) (hs : Stationary D F)
    (hm : ∀ b, Measurable (D.p b)) (hf : Regular D.ν F) (J : List (ℝ × ℝ))
    (ht : ∀ u ∈ J, 0 ≤ u.2) (hd : 0 < δ) :
    ∃ A, Readings D F n J δ A := by
  induction J generalizing δ with
  | nil =>
    refine ⟨[],by simp,fun g => rfl,?_⟩
    have he : signal F id [] - request D [] = 0 := sub_self (1 : Ω → ℂ)
    exact ⟨by rw [he]; exact MemLp.zero,by rw [he,lpNorm_zero]; exact hd.le⟩
  | cons u J ih =>
    have he := half_pos hd
    obtain ⟨A,hA⟩ := h.travels hs hm hf.measurable u.1 (ht u (by simp)) he
    obtain ⟨B,hB⟩ := ih (fun v hv => ht v (List.mem_cons_of_mem _ hv)) he
    refine ⟨A++B,⟨?_,?_,?_⟩⟩
    · intro i hi
      rcases List.mem_append.mp hi with h₁|h₂
      · exact ⟨(hA.fixed i h₁).2.trans (half_le_self hd.le),u,List.mem_cons_self,
          (hA.fixed i h₁).1⟩
      obtain ⟨hw,v,hv,he⟩ := hB.narrow i h₂
      exact ⟨hw.trans (half_le_self hd.le),v,List.mem_cons_of_mem _ hv,he⟩
    · intro g
      have hh : reading n (A++B) g = reading n A g + reading n B g := by simp [reading]
      rw [hh,hA.reading,hB.cost]
      rfl
    have ha : Close D.ν (signal F id A) (displacement D u.1 u.2) (δ/2) :=
      ⟨hA.finite,hA.bound⟩
    have hh := ha.multiply hB.close (signal_measurable hf.measurable _ _)
      (signal_unit hf.unit _ _) (request_measurable hm _) (request_unit _)
    rw [add_halves] at hh
    have hp : signal F id (A++B) = signal F id A * signal F id B := by
      funext y
      simp [signal]
    rw [hp]
    exact hh

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
