import Kpz.Profile.WaveSquareOrbitWord

/-!
# Right increments and reflection

Reversing the list and taking adjoints takes a left increment into a
right increment. The projection law needs no change, and the reversed
product is still an ordered word in distinct labels.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.OrbitWord

variable {n m : ℕ} {ι : Type} {L : List ι} {a : ι → Fin m → ℂ} {b : ι → ℂ}

lemma append (L M : List ι) (b : ι → ℂ) (p : ι → Plane (Fin n)) :
    run (L ++ M) b p = run L b p * run M b p := by
  simp [run]

lemma adjoint (L : List ι) (b : ι → ℂ) (p : ι → Plane (Fin n)) :
    (run L b p)ᴴ = run L.reverse (fun i => conj (b i)) p := by
  induction L with
  | nil => simp [run]
  | cons i L ih =>
    rw [List.reverse_cons,append]
    change (patch _ _ * run L b p)ᴴ = _ * (patch _ _ * 1)
    rw [conjTranspose_mul,ih,Rail.patch_star,Matrix.mul_one]

variable [NeZero n] [Fintype ι]

theorem right (hl : L.Nodup) (hb : ∀ j ∈ L, conj (b j) = -b j)
    (F : (Fin m → SquareMatrix n) → ℂ) (hc : Continuous F) :
    (∫ p, F (fun k => path L a p k * (run L b p)ᴴ) ∂ArrayLaw n ι) =
      ∫ p, F (path L (shift a b) p) ∂ArrayLaw n ι := by
  let c := fun i => conj (b i)
  let y := fun i k => conj (a i k)
  have hh (i) (hi : i ∈ L.reverse) : conj (c i) = -c i := by
    simp only [c,map_neg,hb i (List.mem_reverse.mp hi)]
  let G := fun (A : Fin m → SquareMatrix n) => F (fun i => (A i)ᴴ)
  have hg : Continuous G :=
    hc.comp (continuous_pi fun i => (continuous_apply i).matrix_conjTranspose)
  have he := left (a := y) (List.nodup_reverse.mpr hl) hh G hg
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    apply congrArg F
    funext k
    unfold inc path y c
    rw [← adjoint,← adjoint,conjTranspose_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose]
  apply integral_congr_ae
  filter_upwards with p
  apply congrArg F
  funext k
  unfold path shift y c
  rw [adjoint,List.reverse_reverse]
  simp only [map_sub,starRingEnd_self_apply]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.OrbitWord

