module

public import Kpz.Profile.WaveUniformProjected
public import Kpz.Profile.WaveUniformColumn

/-!
# Transporting a nested pair of planes

Successive sites use orthonormal frames for the two images. The
choice of intermediate coordinates cancels from each quotient of
volumes. At the last site the projected vector can be read in any
orthonormal coordinates on the quotient.
-/

@[expose] public section

noncomputable section

open Real Matrix MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n k : ℕ}

abbrev PairFrame (n k : ℕ) := Matrix (Fin n) (Fin (k+1)) ℂ

def Carries (G : SquareMatrix n) (V W : PairFrame n k) : Prop :=
  Wᴴ * W = 1 ∧ (∃ B : SquareMatrix (k+1), G*V = W*B) ∧
    ∃ C : SquareMatrix k, G * lowerFrame V = lowerFrame W * C

lemma Carries.quotient_mul {G : SquareMatrix n} {V W : PairFrame n k}
    (h : Carries G V W) (F : SquareMatrix n) :
    quotient (F*G) V = quotient F W * quotient G V := by
  obtain ⟨hw,⟨B,hb⟩,C,hc⟩ := h
  rw [quotient,quotient,quotient,sqVolume_mul hw hb,
    sqVolume_mul (lowerFrame_iso hw) hc,mul_div_mul_comm]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {a t : ℝ}
  {V : Ξ → PairFrame n k} {G : Ξ → SquareMatrix n}

def weighted (V : Ξ → PairFrame n k) (a : ℝ) (G : Ξ → SquareMatrix n) (t : ℝ) (ξ : Ξ) :=
  exp (-2*a*t) * quotient (G ξ) (V ξ)

inductive Track (ν : Measure Ξ) (V : Ξ → PairFrame n k) (a : ℝ) :
    (Ξ → SquareMatrix n) → ℝ → Prop
  | start (hv : ∀ᵐ ξ ∂ν, (V ξ)ᴴ * V ξ = 1) : Track ν V a (fun _ => 1) 0
  | next {G : Ξ → SquareMatrix n} {t : ℝ} (prev : Track ν V a G t)
      (v : Ξ → Ray n) (W : Ξ → PairFrame n k) (z : ℂ)
      (hv : ∀ᵐ ξ ∂ν, (v ξ)ᴴ * v ξ = 1)
      (hw : ∀ᵐ ξ ∂ν, Carries (G ξ) (V ξ) (W ξ))
      (small : Fine n k z.re)
      (incoming : Coordinates ν (weighted V a G t)
        (fun ξ => coordinate (v ξ) (W ξ)) (fun ξ => mass (v ξ) (lowerFrame (W ξ))) n k) :
      Track ν V a (fun ξ => site (v ξ) z * G ξ) (t + clock n z.re)

lemma unit_volume {U : Matrix (Fin n) (Fin k) ℂ} (hu : Uᴴ * U = 1) :
    sqVolume 1 U = 1 := by rw [sqVolume,Matrix.one_mul,hu,det_one,Complex.one_re]

theorem Track.path (h : Track ν V a G t) : Path ν n k a (weighted V a G t) t ∧
    ∀ᵐ ξ ∂ν, 0 < sqVolume (G ξ) (lowerFrame (V ξ)) := by
  induction h with
  | start hv =>
    refine ⟨Path.start.equal ?_,?_⟩
    · filter_upwards [hv] with ξ hξ
      rw [weighted,quotient,unit_volume hξ,unit_volume (lowerFrame_iso hξ)]
      simp
    filter_upwards [hv] with ξ hξ
    rw [unit_volume (lowerFrame_iso hξ)]
    exact zero_lt_one
  | @next G t prev v W z hv hw hs hin ih =>
    refine ⟨(ih.1.next hin hs).equal ?_,?_⟩
    · filter_upwards [hv,hw] with ξ hv hw
      simp only [applyStep,weighted,hw.quotient_mul,site_quotient hv hw.1]
      rw [show -2*a*(t+clock n z.re) = -2*a*clock n z.re + -2*a*t by ring,
        Real.exp_add,sub_eq_add_neg,Real.exp_add]
      ring_nf
    filter_upwards [hv,hw,ih.2] with ξ hv hw hp
    obtain ⟨hW,_,C,hC⟩ := hw
    have hU := lowerFrame_iso hW
    rw [sqVolume_mul hU hC,site_volume hv hU]
    have hb := hs.1
    have he := mul_le_mul_of_nonneg_right (abs_le.mp hb).1
      (mass_nonneg (v ξ) (lowerFrame (W ξ)))
    have hd : 0 < 1 + tilt z.re * mass (v ξ) (lowerFrame (W ξ)) := by
      linarith only [he,mass_le hv hU]
    positivity

theorem Track.residual (h : Track ν V a G t) {y : Ξ → Fin n → ℂ}
    (hy : ∀ᵐ ξ ∂ν, Residual (G ξ * V ξ) (y ξ)) :
    Path ν n k a (fun ξ => exp (-2*a*t) * ∑ i, ‖y ξ i‖^2) t := by
  obtain ⟨hp,hh⟩ := h.path
  exact hp.equal ((hy.and hh).mono fun ξ he => congrArg _ (he.1.quotient he.2.ne'))

def Projected (V : Ξ → PairFrame n k) (a : ℝ) (G : Ξ → SquareMatrix n) (t : ℝ)
    (A : Ξ → SquareMatrix n) (j : Fin n) (ξ : Ξ) : Prop :=
  ∃ (y : Fin n → ℂ) (U : SquareMatrix n), Residual (G ξ * V ξ) y ∧ Uᴴ * U = 1 ∧
    ∀ i, A ξ i j = (exp (-a*t) : ℂ) * (U *ᵥ y) i

lemma vector_square {U : SquareMatrix n} (hU : Uᴴ * U = 1) (y : Fin n → ℂ) :
    (∑ i, ‖(U *ᵥ y) i‖^2) = ∑ i, ‖y i‖^2 := by
  let Y : SquareMatrix n := Matrix.of (fun i _ => y i)
  rcases isEmpty_or_nonempty (Fin n) with h|h
  · simp
  obtain ⟨j⟩ := h
  have he : ((U*Y)ᴴ*(U*Y)) = Yᴴ*Y := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hU,Matrix.mul_one]
  exact (gram_diagonal (U*Y) j).symm.trans
    ((congrArg (fun H : SquareMatrix n => (H j j).re) he).trans (gram_diagonal Y j))

theorem Track.column (h : Track ν V a G t) {A : Ξ → SquareMatrix n} {j : Fin n}
    (hp : ∀ᵐ ξ ∂ν, Projected V a G t A j ξ) :
    Path ν n k a (fun ξ => colLength (A ξ) j ^ 2) t := by
  obtain ⟨hp',hh⟩ := h.path
  apply hp'.equal
  filter_upwards [hp,hh] with ξ he hd
  obtain ⟨y,U,hy,hU,hc⟩ := he
  rw [weighted,hy.quotient hd.ne',colLength,gram_diagonal,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [hc,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
  rw [← Finset.mul_sum,vector_square hU,sq,← Real.exp_add]
  congr 2
  ring

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
