module

public import Kpz.Profile.WaveSphereAnalytic

/-!
# Limiting factorization and potential on the grid

A fixed pair of limiting boundary products determines the two
outgoing factors. At the common spectral endpoint their product
recovers the field. Differentiation at zero gives a second
observable, the limit of the conserved discrete potential.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

open Steps

variable {n i j : ℕ} {u v : Vec n} {r : ℝ} (C : Clifford n)

namespace Boundary

variable (D : Boundary n)

def box (ha : D.a.ShortTo 15 i) (hb : D.b.ShortTo 15 j) : Frame.Rectangle C.I 15 where
  P := D.a.walk C i ha
  Q := D.b.walk C j hb
  R := D.right C i hb
  S := D.upper C j ha
  exchange := D.exchange C ha hb
  bottom := ⟨D.a.walk_real C ha,D.a.walk_special C (by norm_num) ha⟩
  left := ⟨D.b.walk_real C hb,D.b.walk_special C (by norm_num) hb⟩
  right := ⟨(D.col i).walk_real C _,(D.col i).walk_special C (by norm_num) _⟩
  top := ⟨(D.row j).walk_real C _,(D.row j).walk_special C (by norm_num) _⟩

/-- The fixed disk can be used as soon as the two prefixes have
short edges. A trivial rectangle fills in any exceptional levels. -/
def atVertex (i j : ℕ) : Frame.Rectangle C.I 15 := by
  classical
  exact if h : D.a.ShortTo 15 i ∧ D.b.ShortTo 15 j then D.box C h.1 h.2
    else D.box C (i := 0) (j := 0) (fun _ h => by omega) (fun _ h => by omega)

private lemma atVertex_eq (ha : D.a.ShortTo 15 i) (hb : D.b.ShortTo 15 j) :
    D.atVertex C i j = D.box C ha hb := by rw [atVertex,dite_eq_left ⟨ha,hb⟩]

end Boundary

namespace Dyadic

variable {n i j m l : ℕ} {γ s t s' t' S T L : ℝ}
  {C : Clifford n} {D : ℕ → Boundary n} {P Q : ℝ → ℂ → Mat C.I}

def region (C : Clifford n) (D : ℕ → Boundary n) (s t : ℝ) (m : ℕ) :=
  (D m).atVertex C (index m s) (index m t)

def current (C : Clifford n) (D : ℕ → Boundary n) (s t : ℝ) (m : ℕ) :=
  (D m).potential C (index m s) (index m t)

def potential (C : Clifford n) (D : ℕ → Boundary n) (s t : ℝ) :=
  limUnder atTop (current C D s t)

def sensitivity (L : ℝ) := 4*(1+16*(2*L)^7)

private lemma Good.prepare (hm : Good C D P Q 15 γ L S T m)
    (hg : 0 < γ) (hL : 1 ≤ L) (hp : Regular P γ L S) (hq : Regular Q γ L T)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    let U := region C D s t m
    U.Bounded (2*L) ∧ U.Approximates (P s) (Q t) (2*L*step m^γ) ∧
    U.P.potential U.R = current C D s t m ∧
    C.G (vertex D m s t) = Frame.field U.P U.R * C.G ((D m).a.x 0) := by
  intro U
  obtain ⟨ha,hA,h₁⟩ := hm.1.near (by norm_num) hg hL hp hs (neighboring m hs.1).1
  obtain ⟨hb,hB,h₂⟩ := hm.2.near (by norm_num) hg hL hq ht (neighboring m ht.1).1
  unfold U region
  rw [Boundary.atVertex_eq C _ ha hb]
  exact ⟨⟨hA,hB⟩,fun q h => ⟨h₁ q (h.trans (by norm_num)),h₂ q (h.trans (by norm_num))⟩,
    (D m).potential_eq C ha hb,(D m).output C ha hb⟩

private lemma tends {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {x : E}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ m in atTop, ‖f m-x‖ ≤ e m) :
    Tendsto f atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h he

section

variable (hg : 0 < γ) (hL : 1 ≤ L) (hp : Regular P γ L S) (hq : Regular Q γ L T)
  (hstart : ∀ x y, (D x).a.x 0 = (D y).a.x 0)
  (hfit : ∀ᶠ m in atTop, Good C D P Q 15 γ L S T m)

include hg hL hp hq hstart hfit

/-- At every point both the map and the conserved potential are
reconstructed from the same normalized analytic factorization of
the limiting input products. The output errors are uniform in the
spectral parameter on a disk containing both evaluation points. -/
theorem representation (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    ∃ Y : Frame.Rectangle C.I (3/2), Y.P.val = P s ∧ Y.Q.val = Q t ∧
      C.G (limit D s t) = Frame.field Y.P Y.R * C.G ((D 0).a.x 0) ∧
      Y.P.potential Y.R = potential C D s t ∧
      HasDerivAt (Y.P.spectral Y.R) (potential C D s t) 0 ∧
      (∀ R' S', Frame.Exchange Y.P Y.Q R' S' →
        EqOn R'.val Y.R.val (disk (3/2)) ∧ EqOn S'.val Y.S.val (disk (3/2))) ∧
      ∀ m, Good C D P Q 15 γ L S T m →
        (region C D s t m).Errors Y (2*L) (2*L*step m^γ) := by
  let e := fun m => 2*L*step m^γ
  have he : Tendsto e atTop (𝓝 0) := by simpa only [e,mul_zero] using (power_zero hg).const_mul (2*L)
  have hn : ∀ m, 0 ≤ e m := by
    intro m
    have := step_pos m
    have := zero_lt_one.trans_le hL
    unfold e
    positivity
  let U := region C D s t
  have hr : 1 < (3/2:ℝ) := by norm_num
  obtain ⟨Y,hP,hQ,hY⟩ := Frame.Rectangle.closed (U := U) (by norm_num)
    (show 1 ≤ 2*L by linarith) he hn hfit
    (fun _ hm => (hm.prepare hg hL hp hq hs ht).1)
    (fun _ hm => (hm.prepare hg hL hp hq hs ht).2.1)
  have hcur : Tendsto (current C D s t) atTop (𝓝 (Y.P.potential Y.R)) := by
    have hx : Tendsto (fun m => sensitivity L * e m) atTop (𝓝 0) := by
      simpa only [mul_zero] using he.const_mul (sensitivity L)
    apply tends hx
    filter_upwards [hfit] with m hm
    rw [← (hm.prepare hg hL hp hq hs ht).2.2.1]
    exact (hY _ hm).2.2
  have hΦ : Y.P.potential Y.R = potential C D s t :=
    (tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,hcur⟩) hcur).symm
  refine ⟨Y,hP,hQ,?_,hΦ,hΦ ▸ Y.P.potential_derivative Y.R hr,
    fun _ _ h => Y.exchange.unique h hr,hY⟩
  have hp₂ : Tendsto (fun m => (U m).P.val 2) atTop (𝓝 (Y.P.val 2)) := by
    rw [hP]
    refine tends he ?_
    filter_upwards [hfit] with m hm
    exact ((hm.prepare hg hL hp hq hs ht).2.1 2
      (by rw [show (2:ℂ)-1=1 by norm_num,norm_one]; norm_num)).1
  have hr₂ : Tendsto (fun m => (U m).R.val 2) atTop (𝓝 (Y.R.val 2)) := by
    have hx : Tendsto (fun m => 16*(2*L)^7*e m) atTop (𝓝 0) := by
      simpa only [mul_zero] using he.const_mul (16*(2*L)^7)
    refine tends hx ?_
    filter_upwards [hfit] with m hm
    exact (hY m hm).1 2 (two_mem_disk hr)
  have hg₁ := C.isometry.continuous.continuousAt.tendsto.comp
    (vertex_tendsto (by norm_num : (10:ℝ) < 15) hg hL hp hq hstart hfit hs ht)
  have hg₂ := (hr₂.mul hp₂).mul (tendsto_const_nhds (x := C.G ((D 0).a.x 0)))
  apply tendsto_nhds_unique hg₁
  apply hg₂.congr'
  filter_upwards [hfit] with m hm
  have hw := (hm.prepare hg hL hp hq hs ht).2.2.2
  rw [hstart m 0] at hw
  exact hw.symm

theorem current_rate :
    ∀ᶠ m in atTop, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      ‖current C D s t m-potential C D s t‖ ≤ sensitivity L*(2*L*step m^γ) := by
  filter_upwards [hfit] with m hm
  intro s hs t ht
  obtain ⟨Y,_,_,_,hΦ,_,_,hY⟩ := representation hg hL hp hq hstart hfit hs ht
  rw [← hΦ,← (hm.prepare hg hL hp hq hs ht).2.2.1]
  exact (hY m hm).2.2

theorem current_tendsto (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    Tendsto (current C D s t) atTop (𝓝 (potential C D s t)) := by
  have he := ((power_zero hg).const_mul (2*L)).const_mul (sensitivity L)
  rw [mul_zero,mul_zero] at he
  exact tends he ((current_rate hg hL hp hq hstart hfit).mono fun _ hm => hm _ hs _ ht)

theorem potential_algebra (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    (potential C D s t)ᴴ = -potential C D s t ∧ trace (potential C D s t) = 0 := by
  have hc := current_tendsto hg hL hp hq hstart hfit hs ht
  have htr : Continuous (fun A : Mat C.I => trace A) := continuous_id.matrix_trace
  constructor
  · exact tendsto_nhds_unique hc.star
      (hc.neg.congr' (Eventually.of_forall fun m => ((D m).potential_star C _ _).symm))
  exact tendsto_nhds_unique ((htr.tendsto _).comp hc)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun m => ((D m).potential_trace C _ _).symm))

omit hg hstart hfit in
private lemma targets {A B : Frame.Rectangle C.I 15} {e : ℝ}
    (hA : A.Approximates (P s) (Q t) e) (hB : B.Approximates (P s') (Q t') e)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T)
    (hs' : s' ∈ Icc 0 S) (ht' : t' ∈ Icc 0 T) :
    let δ := e + L * displacement γ s t s' t' + e
    A.P.Within B.P 2 δ ∧ A.Q.Within B.Q 2 δ := by
  have h₀ := zero_le_one.trans hL
  constructor
  · intro q h
    have hu := hp.holder _ ⟨hs.1,by linarith [hs.2]⟩ _ ⟨hs'.1,by linarith [hs'.2]⟩
      q (h.trans (by norm_num))
    have hx := (norm_sub_le_norm_sub_add_norm_sub _ (P s q) _).trans (add_le_add (hA q h).1 hu)
    have hy := (hB q h).1
    rw [norm_sub_rev] at hy
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P s' q) _).trans ?_
    unfold displacement
    have hz := mul_nonneg h₀ (Real.rpow_nonneg (abs_nonneg (t-t')) γ)
    linarith only [hx,hy,hz]
  intro q h
  have hu := hq.holder _ ⟨ht.1,by linarith [ht.2]⟩ _ ⟨ht'.1,by linarith [ht'.2]⟩
    q (h.trans (by norm_num))
  have hx := (norm_sub_le_norm_sub_add_norm_sub _ (Q t q) _).trans (add_le_add (hA q h).2 hu)
  have hy := (hB q h).2
  rw [norm_sub_rev] at hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q t' q) _).trans ?_
  unfold displacement
  have hz := mul_nonneg h₀ (Real.rpow_nonneg (abs_nonneg (s-s')) γ)
  linarith only [hx,hy,hz]

theorem potential_holder (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T)
    (hs' : s' ∈ Icc 0 S) (ht' : t' ∈ Icc 0 T) :
    ‖potential C D s t-potential C D s' t'‖ ≤
      sensitivity L * (L * displacement γ s t s' t') := by
  have he := (power_zero hg).const_mul (2*L)
  rw [mul_zero] at he
  have hx := (((he.add_const (L*displacement γ s t s' t')).add he).const_mul (sensitivity L))
  rw [zero_add,add_zero] at hx
  have ht₁ := current_tendsto hg hL hp hq hstart hfit hs ht
  have ht₂ := current_tendsto hg hL hp hq hstart hfit hs' ht'
  refine le_of_tendsto_of_tendsto (ht₁.sub ht₂).norm hx ?_
  filter_upwards [hfit] with m hm
  obtain ⟨ha,hA,h₁,_⟩ := hm.prepare hg hL hp hq hs ht
  obtain ⟨hb,hB,h₂,_⟩ := hm.prepare hg hL hp hq hs' ht'
  have hh := targets hL hp hq hA hB hs ht hs' ht'
  rw [← h₁,← h₂]
  exact Frame.Rectangle.potential_compare (by norm_num)
    (by have := step_pos m; have := zero_lt_one.trans_le hL; unfold displacement; positivity)
    (by linarith) ha hb hh.1 hh.2

end

end Dyadic
end Kpz.Profile.Sphere
