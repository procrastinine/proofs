import Kpz.Profile.WaveUniformClockRead

/-!
# Four pairs of translations

The positive and negative lists encode an arbitrary admissible
combination of central differences. Their clock sum is the
angular energy. Their clock difference is the signed offset.
-/

noncomputable section

open Real MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {w : Weights} {R H x b r : ℝ}

def forwardTime (b u x : ℝ) (m : ℕ) : ℝ × ℝ := (b+u/2,m*(1/u-x/2))

def backwardTime (b u x : ℝ) (m : ℕ) : ℝ × ℝ := (b-u/2,m*(1/u+x/2))

def advance (w : Weights) (b H x : ℝ) :=
  [forwardTime b (H*w.a) x w.m,backwardTime b (H*w.b) x w.m,
    forwardTime b (H*w.c) x w.k,backwardTime b (H*w.e) x w.k]

def retreat (w : Weights) (b H x : ℝ) :=
  [backwardTime b (H*w.a) x w.m,forwardTime b (H*w.b) x w.m,
    backwardTime b (H*w.c) x w.k,forwardTime b (H*w.e) x w.k]

lemma translation_ratio (D : Cut Ω) (b u x : ℝ) (m : ℕ) (y : Ω) :
    displacement D (b+u/2) (m*(1/u-x/2)) y /
      displacement D (b-u/2) (m*(1/u+x/2)) y = Clock.centre D b u x y ^ m := by
  unfold displacement Clock.centre phase
  rw [← Complex.exp_sub,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma request_ratio (D : Cut Ω) (w : Weights) (b H x : ℝ) :
    request D (advance w b H x) / request D (retreat w b H x) = w.combination D b H x := by
  funext y
  simp only [request,advance,retreat,forwardTime,backwardTime,Weights.combination,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Pi.div_apply,Pi.mul_apply,
    Pi.pow_apply,mul_one]
  rw [div_pow,div_pow,← translation_ratio,← translation_ratio,← translation_ratio,
    ← translation_ratio]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma confined_pair (hg : Geometry R H x) (hr : r ∈ Ioc (0:ℝ) 2) (b : ℝ) (m : ℕ) :
    (0 ≤ (forwardTime b (H*r) x m).2 ∧ |((forwardTime b (H*r) x m).1-b)*R| ≤ 1/4) ∧
    (0 ≤ (backwardTime b (H*r) x m).2 ∧ |((backwardTime b (H*r) x m).1-b)*R| ≤ 1/4) := by
  have hp := hg.radius
  have ht := hg.step
  have hx := hg.space.1
  have hs := hr.1
  have hz := (hg.angle hr).trans (by norm_num : (1:ℝ)/500 ≤ 1/4)
  have hh : H*r ≤ 1/10 := by
    have hl := mul_le_mul_of_nonneg_left hg.large ht.le
    linarith only [hl,hg.small,mul_le_mul_of_nonneg_left hr.2 ht.le]
  have hn : 0 ≤ 1/(H*r)-x/2 := by
    rw [sub_nonneg,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul hg.space.2 hh (by positivity) (by norm_num)]
  simp only [forwardTime,backwardTime,add_sub_cancel_left,sub_sub_cancel_left,
    neg_mul,abs_neg,div_mul_eq_mul_div]
  exact ⟨⟨mul_nonneg (Nat.cast_nonneg _) hn,hz⟩,⟨by positivity,hz⟩⟩

lemma confined (hg : Geometry R H x) (hw : w.valid) (b : ℝ) :
    Confined (advance w b H x) b R ∧ Confined (retreat w b H x) b R := by
  obtain ⟨_,ha,hb,hc,he⟩ := hw
  obtain ⟨ha₁,ha₂⟩ := confined_pair hg ha b w.m
  obtain ⟨hb₁,hb₂⟩ := confined_pair hg hb b w.m
  obtain ⟨hc₁,hc₂⟩ := confined_pair hg hc b w.k
  obtain ⟨he₁,he₂⟩ := confined_pair hg he b w.k
  constructor
  · intro u hu
    simp only [advance,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact ha₁
    · exact hb₂
    · exact hc₁
    exact he₂
  intro u hu
  simp only [retreat,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact ha₂
  · exact hb₁
  · exact hc₂
  exact he₁

lemma price_pair (hg : Geometry R H x) (hr : r ∈ Ioc (0:ℝ) 2) (b θ : ℝ) (m : ℕ) :
    (forwardTime b (H*r) x m).2 * clockDensity R θ ((forwardTime b (H*r) x m).1-b) =
      m*plus R H x θ r ∧
    (backwardTime b (H*r) x m).2 * clockDensity R θ ((backwardTime b (H*r) x m).1-b) =
      m*minus R H x θ r := by
  have ht := hg.step
  have hs := hr.1
  have hp := hg.radius
  have h₁ : 1/(H*r)-x/2 = (1-x/R*(H*r*R/2))/(H*r) := by field_simp
  have h₂ : 1/(H*r)+x/2 = (1-x/R*(-(H*r*R/2)))/(H*r) := by field_simp; ring
  simp only [forwardTime,backwardTime,clockDensity_formula,add_sub_cancel_left,sub_sub_cancel_left,
    neg_mul,div_mul_eq_mul_div,h₁,h₂,plus,minus,edge,branch]
  constructor <;> ring

theorem clocks (hg : Geometry R H x) (hw : w.valid) (b θ : ℝ) :
    measured (advance w b H x) b R θ + measured (retreat w b H x) b R θ =
      w.energy R H x θ ∧
    measured (advance w b H x) b R θ - measured (retreat w b H x) b R θ =
      w.offset R H x θ := by
  obtain ⟨_,ha,hb,hc,he⟩ := hw
  obtain ⟨ha₁,ha₂⟩ := price_pair hg ha b θ w.m
  obtain ⟨hb₁,hb₂⟩ := price_pair hg hb b θ w.m
  obtain ⟨hc₁,hc₂⟩ := price_pair hg hc b θ w.k
  obtain ⟨he₁,he₂⟩ := price_pair hg he b θ w.k
  simp only [measured,advance,retreat,prescribed,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,ha₁,ha₂,hb₁,hb₂,hc₁,hc₂,he₁,he₂,Weights.energy,
    Weights.offset,Weights.acted]
  constructor <;> ring

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
