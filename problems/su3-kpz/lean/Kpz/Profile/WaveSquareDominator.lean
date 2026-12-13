import Kpz.Profile.WaveSegmentRough
import Kpz.Profile.WaveSquareUniformEdges
import Kpz.Profile.WaveSquareRemainder

/-!
# Common moment bounds for the two rectangles

Both the full loop and the loop with the old stretch removed have
physical rectangle laws. Their edge lengths are bounded by the same
number, so a product of two disk suprema suffices for each loop.
-/

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement

open Square Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {L : ℝ}

omit [NeZero n] in
private def loopBound (e : Bool) (L : ℝ) (A : Table n) :=
  (n^2*Table.size (500*L) (Table.edge e true A)) *
  (n^2*Table.size (500*L) (Table.edge (!e) false A))

omit [NeZero n] in
private lemma loopBound_pos (e : Bool) (L : ℝ) (A : Table n) :
    0 ≤ loopBound e L A :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (Table.size_pos _ _))
    (mul_nonneg (sq_nonneg _) (Table.size_pos _ _))

private lemma loopBound_le (e : Bool) (hL : 1 ≤ L) {A : Table n}
    (hA : A.Factorization) {z : ℂ} (hz : Annulus L z) :
    extreme (wave e A z) ≤ loopBound e L A := by
  have hf := max_le_iff.mp (rail_norm n (hA.ready e true) e hL hz.2.1)
  have hg := max_le_iff.mp (rail_norm n (hA.ready (!e) false) (!e) hL hz.2.2)
  rw [wave_in hA e hz.1,extreme,Matrix.mul_inv_rev,loopBound]
  refine max_le (norm_pair hf.1 hg.1) ?_
  rw [mul_comm]
  exact norm_pair hg.2 hf.2

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : I → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]

private lemma loopBound_moments (e : Bool) (hL : 1 ≤ L)
    {T : I → Bool → ℝ} (ht : ∀ i b, 0 ≤ T i b) (ht' : ∀ i b, T i b ≤ L)
    {A : I → Ω → Table n} (ha : ∀ i, MeasurePreserving (A i) (μ i) (timed n (T i))) :
    Windowed μ (fun i p => loopBound e L (A i p)) := by
  have he (a b : Bool) := uniform_edges n hL μ (fun i p => Table.edge a b (A i p))
    (fun i => ⟨T i a,ht i a,ht' i a,((actual n (ht i)).marginal (ht i) a b).comp (ha i)⟩)
  have hc := Windowed.constant μ ((n:ℝ)^2)
  exact (hc.mul (he e true)).mul (hc.mul (he (!e) false))

theorem dominator {I Ω : Type*} [MeasurableSpace Ω] (n : ℕ) [NeZero n]
    {L l : ℝ} (hL : 1 ≤ L) (hl : 0 ≤ l) (hl' : l ≤ L) (e : Bool)
    {r u y : I → ℝ} (hr : ∀ i, 0 < r i) (hr' : ∀ i, r i ≤ 1/(2000*L))
    (hu : ∀ i, 0 ≤ u i) (hy : ∀ i, 0 ≤ y i) (he : ∀ i, u i+(r i)^2+y i=l)
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (D : I → Ω → Draw n) (X : I → Ω → Edge n)
    (hd : ∀ i, MeasurePreserving (D i) (μ i) (drawLaw n ((r i)^2) (u i) (y i) l))
    (hx : ∀ i, MeasurePreserving (X i) (μ i) (axisLaw n 1))
    (hc : ∀ i p, (D i p).1 = stretch (r i) (X i p)) :
    ∃ M : I → Ω → ℝ, Windowed μ M ∧ ∀ i, ∀ᵐ p ∂μ i,
      Small e (D i p).2 (D i p).1 (X i p) (close e (plug e (D i p))) (r i) L (M i p) := by
  have hh (i : I) : 0 ≤ r i ^ 2 := sq_nonneg _
  have hf (i : I) : MeasurePreserving (plug e ∘ D i) (μ i) (pairLaw n l l) := by
    have hp := (plug_law (n:=n) e (hh i) (hu i) (hy i) l).comp (hd i)
    rwa [← add_assoc,he i] at hp
  let A := fun i p => close e (plug e (D i p))
  have ha : Windowed μ (fun i p => loopBound e L (A i p)) :=
    loopBound_moments (T:=fun _ _ => l) e hL (fun _ _ => hl) (fun _ _ => hl')
      (fun i => (square_law e hl).1.comp (hf i))
  choose V hv hv' using fun i => remainder_law n e (hh i) (hu i) (hy i) hl
  let B := fun i p => V i (D i p)
  let T := fun i => update (fun _ => l) e (u i + (r i)^2)
  have ht (i : I) : ∀ b, 0 ≤ T i b :=
    update_nonneg (T:=fun _ => l) (fun _ => hl) e (add_nonneg (hu i) (hh i))
  have ht' (i : I) (b : Bool) : T i b ≤ L := by
    unfold T update
    split
    · linarith only [he i,hy i,hl']
    exact hl'
  have hb : Windowed μ (fun i p => loopBound e L (B i p)) :=
    loopBound_moments e hL ht ht' (fun i => (hv i).comp (hd i))
  have hw := uniform_edges n hL μ (fun i p => (D i p).1)
    (fun i => ⟨_,hh i,by linarith only [he i,hy i,hu i,hl'],measurePreserving_fst.comp (hd i)⟩)
  have hs := (Windowed.fixed (I:=I) (axis_size n zero_le_one 0)).pull (a:=id) hx
  obtain ⟨c,hc₀,hc'⟩ := short_cost n e hL
  let M := fun i p => 1000000*L^2 + (n:ℝ)^2 + c*Table.size 0 (X i p) +
    (n:ℝ)^2*Table.size (500*L) (D i p).1 + loopBound e L (A i p) + loopBound e L (B i p)
  have hM : Windowed μ M := by
    have h₀ := Windowed.constant μ (1000000*L^2 + (n:ℝ)^2)
    exact (((h₀.add ((Windowed.constant μ c).mul hs)).add
      ((Windowed.constant μ ((n:ℝ)^2)).mul hw)).add ha).add hb
  refine ⟨M,hM,fun i => ?_⟩
  filter_upwards [(hd i).quasiMeasurePreserving.ae (fit_law n e (hh i) (hu i) (hy i) hl),
    (hd i).quasiMeasurePreserving.ae (hv' i),
    ((hv i).comp (hd i)).quasiMeasurePreserving.ae (actual n (ht i)).factored,
    (hx i).quasiMeasurePreserving.ae (axis_ready n zero_le_one)] with p hA hV hB hX
  have h₀ : 0 ≤ 1000000*L^2 := by positivity
  have h₁ : 0 ≤ (n:ℝ)^2 := sq_nonneg _
  have h₂ := mul_nonneg (zero_le_one.trans hc₀) (Table.size_pos 0 (X i p))
  have h₃ := mul_nonneg h₁ (Table.size_pos (500*L) (D i p).1)
  have h₄ := loopBound_pos e L (A i p)
  have h₅ := loopBound_pos e L (B i p)
  have hprice : c*Table.size 0 (X i p) ≤ M i p := by
    unfold M
    linarith only [h₀,h₁,h₃,h₄,h₅]
  obtain ⟨hj,hj'⟩ := hc' hX
  refine ⟨hA,hL,?_,?_,(hr i).le,?_,hj.trans hprice,?_,?_,?_,?_⟩
  · unfold M; linarith only [h₁,h₂,h₃,h₄,h₅]
  · unfold M; linarith only [h₀,h₂,h₃,h₄,h₅]
  · exact (hr' i).trans (one_div_le_one_div_of_le zero_lt_one
      (by linarith only [hL]) |>.trans_eq (one_div_one))
  · intro z hz
    rw [hc i p]
    refine (hj' (by linarith only [hz,hL]) (hr i) (hr' i)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprice (hh i)
  · intro z hz
    refine (max_le_iff.mp (rail_norm n hA.middle e hL hz)).2.trans ?_
    unfold M; linarith only [h₀,h₁,h₂,h₄,h₅]
  · intro z hz
    refine (loopBound_le e hL hA.factor hz).trans ?_
    change loopBound e L (A i p) ≤ _
    unfold M; linarith only [h₀,h₁,h₂,h₃,h₅]
  · intro z hz
    rw [hV z hz.1]
    refine (loopBound_le e hL hB hz).trans ?_
    change loopBound e L (B i p) ≤ _
    unfold M; linarith only [h₀,h₁,h₂,h₃,h₄]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement
