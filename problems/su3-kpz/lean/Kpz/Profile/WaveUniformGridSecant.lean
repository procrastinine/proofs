import Kpz.Profile.WaveUniformGridMean
import Kpz.Profile.WaveUniformGridLong

/-!
# Cancellation of the drift between unequal steps

The long path ends at the fine rapidity. The other path ends
at the intermediate rapidity after spending the common part
of the time at zero. Their difference of expected logarithms
therefore depends on a difference of secants of one kernel.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}

open Kpz.Profile.UniformColour.Certificate.Segment Filter Set
open scoped Topology

variable {x : ℝ}


variable {S : Sampling n x} {A : ℝ}

def Levels (d x A : ℝ) : Prop :=
  let R := sharedRadius d
  let v := middleStep d
  ∀ z, |z| ≤ R → |secant R z (fineStep d) - secant R z v +
    x/2*(Certificate.kernel R z v - Certificate.kernel R z 0)| ≤ A

private lemma density_kernel (R θ a : ℝ) :
    clockDensity R θ a = (R*sin θ)^2*Certificate.kernel R (R*cos θ) a := by
  rw [clockDensity_formula,Certificate.kernel,show 2*cos θ*(a*R) = 2*(R*cos θ)*a by ring,
    show a*R = R*a by ring]
  ring

private lemma levels_bound {d : ℝ} {S : Sampling d x} (h : Levels d x A)
    (hd : Large d) (θ : ℝ) :
    let R := sharedRadius d
    let u := finishTime d x
    let t := (S.r:ℝ)*S.s
    |clockDensity R θ (fineStep d)*(u+t) -
      (clockDensity R θ (middleStep d)*u + clockDensity R θ 0*t)| ≤ R^2*A := by
  intro R u t
  let z := R*cos θ
  have hz : |z| ≤ R := by
    rw [show z = R*cos θ by rfl,abs_mul,abs_of_pos (shared_geometry hd).1]
    exact mul_le_of_le_one_right (shared_geometry hd).1.le (abs_cos_le_one _)
  have he : t = 1/fineStep d - finishTime d x := S.balance.symm
  rw [he,density_kernel,density_kernel,density_kernel]
  have h₁ := h z hz
  dsimp only [z,secant] at h₁
  have hp : (R*sin θ)^2 ≤ R^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one _)
  have h₂ := mul_le_mul hp h₁ (abs_nonneg _) (sq_nonneg _)
  rw [← abs_of_nonneg (sq_nonneg (R*sin θ)),← abs_mul] at h₂
  convert h₂ using 2
  unfold R u finishTime
  ring

lemma logMean_append (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n) (L M : List (Fin m)) :
    logMean hs w j (L++M) = logMean hs w j L + logMean hs w j M := by
  simp [logMean]

private lemma errors {p q r C P Q T t u δ B : ℝ}
    (hp : |p-C*P*(u+t)| ≤ δ*(u+t)) (hq : |q-C*Q*u| ≤ δ*u)
    (hr : |r-C*T*t| ≤ δ*t) (hc : |C| ≤ 1)
    (hb : |P*(u+t)-(Q*u+T*t)| ≤ B) :
    |p-(q+r)| ≤ B+(2*(u+t))*δ := by
  have he := (mul_le_of_le_one_left (abs_nonneg _) hc).trans hb
  rw [← abs_mul] at he
  rw [abs_le] at hp hq hr he ⊢
  constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2,hr.1,hr.2,he.1,he.2]

def meanError (d : ℝ) := 2*(1/fineStep d)*meanConstant d (sharedRadius d)

namespace Panel

variable (P : BoardAt D F n S δ)

abbrev upper := P.L++steps P.A S.r

abbrev lower := P.M++steps P.B S.r

omit [NeZero n] in
lemma order : (P.upper ++ P.lower).Nodup := P.used (below S)

theorem mean (hf : Regular D.ν F) (hp : ∀ t, Measurable (D.p t)) (hn : 1 < n)
    (hd : Large n) (ha : Levels n x A)
    (hs : ∀ i, Small (sharedRadius n) (P.s i)) (θ : ℝ) (j : Fin n) :
    |logMean hs (-Arc.arc θ) j P.upper - logMean hs (-Arc.arc θ) j P.lower| ≤
      sharedRadius n ^ 2 * A + meanError n * δ := by
  obtain ⟨hr,hv,hh⟩ := shared_geometry hd
  have h₁ : |fineStep n*sharedRadius n| ≤ 1/4 := by
    rw [abs_of_pos (mul_pos hd.fine.1 hr)]
    linarith only [hh,mul_le_mul_of_nonneg_right hv hr.le]
  have h₂ : |middleStep n*sharedRadius n| ≤ 1/4 := by
    rw [abs_of_pos (mul_pos (hd.fine.1.trans_le hv) hr)]
    linarith only [hh]
  have h₃ : |0*sharedRadius n| ≤ 1/4 := by norm_num
  have hl := Passage.steps P.A P.along hf hp (below S)
  have hu := P.lastA.append hl hf hp
  have ht := Passage.steps P.B P.across hf hp (below S)
  rw [lower,logMean_append _ _ _ P.M]
  refine (errors (hu.toLeg.drift hs hr hn j h₁ θ)
    (P.lastB.toLeg.drift hs hr hn j h₂ θ) (ht.toLeg.drift hs hr hn j h₃ θ)
    (rankSlope_le j) (levels_bound (S := S) ha hd θ)).trans_eq ?_
  rw [meanError,← S.balance]
  ring

end Panel

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
