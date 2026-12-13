import Kpz.Profile.WaveSquareFlagSizes

/-!
# Static projection estimates for the transported flags

The initial and final pairs of frames need only have product Haar
law separately. There is no independence assumption between ends
or between segments and frames.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n m a b j l r : ℕ} {w : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U V U' V' : Ω → Group n}

namespace Lattice

variable (P : Lattice n m w)

lemma quotient_bound (h : HaarPair μ U V) (i : Fin m) :
    ((i.val:ℝ)+1 ≤ 3 ∧ UnitBound μ (fun x => ‖P.X (U x) i * P.E (U x) (V x) i‖)) ∨
    Forward μ (fun x => ‖P.X (U x) i * P.E (U x) (V x) i‖)
      (2.01*w) (3.01*w) (0.99*(i.val+1:ℝ)*w) := by
  have he := P.strict (show i.val-1 < i.val+1 by omega)
  have hx := P.lt i
  have ht := h.direct (P.lower i) (P.upper i) (P.exclude i) hx.le he.le
  refine Or.inr ⟨_,_,_,?_,?_,P.ambient i,Nat.sub_pos_of_lt he,Nat.sub_pos_of_lt hx,
    _,_,frame_iso (Nat.sub_le _ _),frame_iso (Nat.sub_le _ _),ht⟩
  · rw [Nat.cast_sub he.le]
    exact P.active_width i
  · rw [Nat.cast_sub hx.le]
    exact P.width i

lemma lift_bound (h : HaarPair μ U V) (i : Fin m) :
    Backward μ (fun x => ‖P.L (U x) (V x) i‖)
      (0.99*w) (3.01*w) ((i.val+1:ℝ)*w) := by
  have he := P.strict (show i.val-1 < i.val+1 by omega)
  have hx := P.lt i
  have ht : IdentDistrib (fun x => ‖P.L (U x) (V x) i‖)
      (angle (Nat.sub_le _ (grid w (i.val-2))) (Nat.sub_le _ (grid w (i.val-1))) (fun A => ‖dual A‖)) μ
      (haar (grid w (i.val+1))) := by
    simp only [L,Matrix.l2_opNorm_conjTranspose]
    exact h.inverse (P.lower i) (P.upper i) (P.exclude i) hx.le he.le
  by_cases hi : i.val ≤ 2
  · refine Or.inl ⟨ht.aemeasurable_fst.aestronglyMeasurable,?_⟩
    filter_upwards [regular_ae h] with x hreg
    rw [Real.norm_of_nonneg (norm_nonneg _),P.lift_initial hreg i hi]
    exact P.E_norm hreg i
  refine Or.inr ⟨_,_,_,Nat.sub_pos_of_lt he,?_,?_,?_,Nat.sub_le _ _,
    _,_,frame_iso (Nat.sub_le _ _),frame_iso (Nat.sub_le _ _),ht⟩
  · rw [Nat.cast_sub he.le,Nat.cast_sub hx.le]
    linarith only [P.surplus (show i.val-2 < i.val-1 by omega)]
  · rw [Nat.cast_sub hx.le]
    exact P.width i
  · simpa using P.grid_high (i.val+1)

private lemma pair_forward (h : HaarPair μ U V) (i j : Fin m) (hij : i.val ≤ j.val) :
    Forward μ (fun x => ‖P.E (U x) (V x) i * P.E (U x) (V x) j‖)
      (2.01*w) (2.01*w) (0.99*(Nat.dist i.val j.val:ℝ)*w) := by
  have ha := P.strict (show i.val-1 < i.val+1 by omega)
  have hb := P.strict (show j.val-1 < j.val+1 by omega)
  have hc := P.grid_mono (show i.val+1 ≤ j.val+1 by omega)
  have hd := P.grid_mono (show i.val-1 ≤ j.val-1 by omega)
  have ht := h.pair (P.upper i) (P.upper j) (P.exclude i) (P.exclude j) ha.le hb.le hc hd
  refine ⟨_,_,_,?_,?_,P.room i j hij,Nat.sub_pos_of_lt hb,Nat.sub_pos_of_lt ha,
    _,_,frame_iso (Nat.sub_le_sub_right hc _),frame_iso (Nat.sub_le_sub_left hd _),ht⟩
  · rw [Nat.cast_sub hb.le]
    exact P.active_width j
  · rw [Nat.cast_sub ha.le]
    exact P.active_width i

lemma pair_bound (h : HaarPair μ U V) (i j : Fin m) :
    PairTest μ w i j (fun x => ‖P.E (U x) (V x) i * P.E (U x) (V x) j‖) := by
  have hf : Forward μ (fun x => ‖P.E (U x) (V x) i * P.E (U x) (V x) j‖)
      (2.01*w) (2.01*w) (0.99*(Nat.dist i.val j.val:ℝ)*w) := by
    rcases le_total i.val j.val with hij|hij
    · exact P.pair_forward h i j hij
    obtain ⟨p,q,D,hp,hq,hd,hp₀,hq₀,A,B,ha,hb,ht⟩ := P.pair_forward h j i hij
    rw [Nat.dist_comm] at hd
    refine ⟨p,q,D,hp,hq,hd,hp₀,hq₀,A,B,ha,hb,
      (IdentDistrib.of_ae_eq ht.aemeasurable_fst ?_).symm.trans ht⟩
    filter_upwards [regular_ae h] with x hreg
    rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,(P.E_planes hreg).hermitian,
      (P.E_planes hreg).hermitian]
  unfold PairTest
  split
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hf
    refine ⟨ht.aemeasurable_fst.aestronglyMeasurable,?_⟩
    filter_upwards [regular_ae h] with x hreg
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (P.E_norm hreg j)).trans (P.E_norm hreg i))
  exact hf

theorem flags {W : Ω → Operator n} {A : ℝ}
    {M N : Ω → Fin m → Operator n} {factor : Ω → Fin m → ℂ}
    (h : MeasurePreserving (fun x => (U x,V x)) μ ((haar n).prod (haar n)))
    (h' : MeasurePreserving (fun x => (U' x,V' x)) μ ((haar n).prod (haar n)))
    (hw : AEStronglyMeasurable (fun x => ‖W x‖) μ)
    (hv : ∀ᵐ x ∂μ, (P.split (U x) (V x) (U' x) (V' x) (M x) (N x) (factor x)).Valid (W x) A)
    (hf : ∀ i k, RankScale m k w → Control μ (16*k) (fun x => ‖M x i‖) (exp 2.3))
    (hs : ∀ i k, RankScale m k w → Control μ (16*k) (fun x => ‖N x i‖) (exp 2.3)) :
    Flags μ w A W (fun x => P.split (U x) (V x) (U' x) (V' x) (M x) (N x) (factor x)) :=
  ⟨hw,hv,P.first_bound h,P.second_bound h,P.quotient_bound h,P.lift_bound h',
    P.pair_bound h',P.pair_bound (HaarPair.flip h),hf,hs⟩


end Lattice

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
