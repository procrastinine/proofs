module

public import Kpz.Profile.WaveUniformDriven
public import Kpz.Profile.WaveUniformFactors
public import Kpz.Profile.WaveSquareEntries

/-!
# A product with two nontrivial segments

For a rectangle there are just two centred quotient transports.
The negative segment is traversed in reverse, as is the endpoint
change of coordinates on the right. We may therefore use the same
cost estimate as for a polygonal path with additional segments.
-/

@[expose] public section

noncomputable section

open Matrix Real MeasureTheory Filter

namespace Kpz.Profile.UniformColour.Certificate.Angular

open Square.Rotation

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n m k : ℕ} {s t : ℝ}
  {A B : Ξ → SquareMatrix n} {F : Factor ν n}

lemma Restricted.congr (h : Restricted ν A s) (he : A =ᵐ[ν] B) : Restricted ν B s := by
  obtain ⟨t,P,f,d,ht,hf,hd,hl,hr,htail,hs⟩ := h
  refine ⟨t,P,f,d,ht,hf,hd,hl,hr,htail,?_⟩
  filter_upwards [hs,he] with ξ hξ he
  rwa [← he]

lemma ColumnSquare.congr (h : ColumnSquare ν A s) (he : A =ᵐ[ν] B) : ColumnSquare ν B s := by
  intro j
  have hh : (fun x => colLength (A x) j ^ 2) =ᵐ[ν] (fun x => colLength (B x) j ^ 2) :=
    he.mono fun x hx => by simp only [hx]
  exact ⟨(h j).1.congr hh,(integral_congr_ae hh).symm.trans_le (h j).2⟩

lemma Direct.congr (h : Direct ν A s k) (he : A =ᵐ[ν] B) : Direct ν B s k :=
  ⟨h.1.congr he,h.2.congr <| he.mono fun x hx => by simp only [hx]⟩

def Factor.reverse (F : Factor ν n) : Factor ν n :=
  ⟨fun ξ => (F.value ξ)⁻¹,QR.inverse_entries F.measurable,
    F.invertible.mono fun _ h => inverse_det h⟩

lemma Factor.twice (F : Factor ν n) : F.value =ᵐ[ν] F.reverse.reverse.value :=
  F.invertible.mono fun _ h => (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)).symm

lemma Frame.reverse (h : Frame F t) : Frame F.reverse t := by
  refine ⟨h.2.symm,?_⟩
  rcases h.1 with hf|hf
  · exact Or.inr (hf.congr F.twice)
  exact Or.inl (hf.congr (F.twice.mono fun x hx => congrArg Matrix.conjTranspose hx))

lemma Segment.reverse (h : Segment F t) : Segment F.reverse t := by
  obtain ⟨s,k,hs,ht,hk,hl,he⟩ := h
  refine ⟨s,k,hs,ht,hk,hl,?_⟩
  rcases he with h|h
  · exact Or.inr (h.congr F.twice)
  exact Or.inl h

def Factor.identity (ν : Measure Ξ) (n : ℕ) : Factor ν n :=
  ⟨fun _ => 1, fun _ _ => measurable_const,ae_of_all _ fun _ => by simp⟩

lemma Segment.identity (ν : Measure Ξ) [IsProbabilityMeasure ν] (n : ℕ) (ht : 0 ≤ t) :
    Segment (Factor.identity ν n) t := by
  refine ⟨0,1,le_rfl,by simpa using ht,le_rfl,by simp only [Nat.cast_one,one_mul]; exact le_add_of_nonneg_left (Nat.cast_nonneg _),
    Or.inl ?_⟩
  have hu (j : Fin n) : colLength (1 : SquareMatrix n) j = 1 := by simp [colLength]
  constructor <;> intro j <;> simp [Factor.identity,hu]

def Factor.padded (F H : Factor ν n) : Fin 8 → Factor ν n :=
  Fin.cons F (Fin.cons H (fun _ => Factor.identity ν n))

lemma Factor.pad_value (F H : Factor ν n) (x : Ξ) :
    (List.ofFn (fun i => ((F.padded H) i).value x)).prod = F.value x * H.value x := by
  simp [padded,List.ofFn_succ,Factor.identity]

lemma Transport.two [IsProbabilityMeasure ν] (hn : 0 ≤ t) {L M A B : Factor ν n}
    {Y : Ξ → SquareMatrix n} (hl : Frame L t) (hr : Frame M t)
    (ha : Segment A t) (hb : Segment B t)
    (h : ∀ᵐ x ∂ν, ∃ D : SquareMatrix n, Drift D s ∧
      Y x = L.value x * ((A.value x)⁻¹ * B.value x) * D * (M.value x)⁻¹) :
    Transport ν Y t s := by
  refine ⟨L,M.reverse,A.reverse.padded B,hl,hr.reverse,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa only [Factor.padded,Fin.cons_zero] using ha.reverse
    | succ i =>
      induction i using Fin.cases with
      | zero => simpa only [Factor.padded,Fin.cons_succ,Fin.cons_zero] using hb
      | succ i =>
        simpa only [Factor.padded,Fin.cons_succ] using Segment.identity ν n hn
  filter_upwards [h] with x hx
  obtain ⟨D,hd,he⟩ := hx
  refine ⟨D,hd,?_⟩
  rw [Factor.pad_value]
  exact he

lemma QR.coefficients {A : Ξ → Matrix (Fin n) (Fin m) ℂ} (h : Coefficients A) :
    Coefficients (fun x => QR.orth (A x)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => QR.orth_entries h.entry i j

lemma QR.transport_entries (ha : Coefficients A) (hb : Coefficients B) :
    Coefficients (fun x => QR.transport (A x) (B x)) :=
  (((QR.coefficients (ha.mul hb)).adjoint.mul ha).mul (QR.coefficients hb))

lemma Factor.coefficients (F : Factor ν n) : Coefficients F.value :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => F.measurable i j

namespace Partition

variable (P : Partition n m)

lemma entries (ha : Coefficients A) (t : ℝ) : Coefficients (fun x => P.centred (A x) t) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  change Measurable (fun x => P.centred (A x) t i j)
  simp only [P.centred_column,Groups.blocks,Matrix.of_apply]
  split
  · exact measurable_const.mul (ha.entry _ _)
  exact measurable_const

theorem part [IsProbabilityMeasure ν] (hn : 0 < n) (ht : 0 ≤ t) (he : 10*(n*t) ≤ m)
    (ha : Coefficients A) (hb : Coefficients B)
    (hd : ∀ᵐ x ∂ν, (A x).det ≠ 0 ∧ (B x).det ≠ 0)
    (h : Paths ν (fun x => QR.orth (B x)) A t)
    (h' : Paths ν (fun x => QR.orth (B x)) (fun x => (A x)⁻¹ᴴ) t) :
    ∃ F : Factor ν n, Segment F m ∧
      F.value = fun x => P.centred (QR.transport (A x) (B x)) t := by
  have hi : ∀ᵐ x ∂ν, (P.centred (QR.transport (A x) (B x)) t).det ≠ 0 := by
    filter_upwards [hd] with x hx
    refine det_mul_ne (P.toGroups.blocks_det ?_ (QR.transport_det hx.1 hx.2))
      (P.shift_drift hn (-t)).invertible
    exact P.toGroups.blocks_mono P.ordered (QR.transport_upper (det_mul_ne hx.1 hx.2))
  refine ⟨⟨_,(P.entries (QR.transport_entries ha hb) t).entry,hi⟩,
    ⟨n*t,P.k,by positivity,he,P.size,P.budget,Or.inl ?_⟩,rfl⟩
  rw [mul_comm (n:ℝ),mul_div_cancel_right₀ _ (by positivity)]
  exact (P.driven_transport h h' hd).direct ht

/-- Two orderings of the same full product determine the relative
motion between the intermediate corners. A single common pair of
flags is used at the initial and final ends. -/
theorem transport [IsProbabilityMeasure ν] (hn : 0 < n)
    (A B C D X Y : Factor ν n) (V : Ξ → SquareMatrix n)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (has : 10*(n*s) ≤ m) (hct : 10*(n*t) ≤ m)
    (hA : Paths ν (fun x => QR.orth (B.value x)) A.value s)
    (hA' : Paths ν (fun x => QR.orth (B.value x)) (fun x => (A.value x)⁻¹ᴴ) s)
    (hC : Paths ν (fun x => QR.orth (D.value x)) C.value t)
    (hC' : Paths ν (fun x => QR.orth (D.value x)) (fun x => (C.value x)⁻¹ᴴ) t)
    (hx : Frame X m) (hy : Frame Y m)
    (hX : ∀ᵐ x ∂ν, P.Normal (QR.orth (B.value x)) (QR.orth ((A.value x)ᴴ * V x)) (X.value x))
    (hY : ∀ᵐ x ∂ν, P.Normal (QR.orth (D.value x)) (QR.orth ((C.value x)ᴴ * V x)) (Y.value x))
    (hv : ∀ᵐ x ∂ν, (V x)ᴴ * V x = 1)
    (he : ∀ᵐ x ∂ν, A.value x * B.value x = C.value x * D.value x) :
    Transport ν (fun x => (C.value x)⁻¹ * A.value x) m (n*(s-t)) := by
  obtain ⟨L,hl,rL⟩ := P.part hn hs has A.coefficients B.coefficients
    (A.invertible.and B.invertible) hA hA'
  obtain ⟨R,hr,rR⟩ := P.part hn ht hct C.coefficients D.coefficients
    (C.invertible.and D.invertible) hC hC'
  refine Transport.two (by positivity) hy hx hr hl ?_
  filter_upwards [A.invertible,B.invertible,C.invertible,D.invertible,
    X.invertible,Y.invertible,hX,hY,hv,he] with x ha hb hc hd heX heY hx hy hv he
  refine ⟨_,P.shift_drift hn (s-t),?_⟩
  rw [P.toGroups.rectangle P.ordered ha hb hc hd he hv hx hy heX heY,
    P.centred_ratio (P.toGroups.blocks_mono P.ordered (QR.transport_upper (det_mul_ne hc hd)))
      (QR.transport_det hc hd) s t,rL,rR]
  simp only [Matrix.mul_assoc]

end Partition

end Kpz.Profile.UniformColour.Certificate.Angular
