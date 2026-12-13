module

public import Kpz.Profile.WaveSphereBound

/-!
# Deterministic convergence on dyadic rectangles

The hypotheses concern only the two boundary products, each on its
own axis. A uniform approximation with a Hölder rate gives the same
rate on the full rectangle, including the bilinear interpolation. The
limiting field is obtained directly from the grid values. No analytic
factorization hypothesis on a limiting loop is needed.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

namespace Dyadic

variable {n i j m l : ℕ} {γ s t s' t' S T L r : ℝ}
  {C : Clifford n} {D : ℕ → Boundary n}
  {a : ℕ → Track n} {P Q : ℝ → ℂ → Mat C.I}

def step (m : ℕ) := (1/2:ℝ)^m
def node (m i : ℕ) := (i:ℝ) * step m
def index (m : ℕ) (s : ℝ) := ⌊s / step m⌋₊
def weight (m : ℕ) (s : ℝ) := s / step m - (index m s : ℝ)

lemma step_pos (m : ℕ) : 0 < step m := by unfold step; positivity

lemma step_le (m : ℕ) : step m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma node_nonneg (m i : ℕ) : 0 ≤ node m i := mul_nonneg (Nat.cast_nonneg _) (step_pos m).le

lemma weight_range (m : ℕ) (hs : 0 ≤ s) : weight m s ∈ Icc (0:ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Nat.floor_le (div_nonneg hs (step_pos m).le)),
    sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le⟩

lemma neighboring (m : ℕ) (hs : 0 ≤ s) :
    |node m (index m s) - s| ≤ step m ∧ |node m (index m s + 1) - s| ≤ step m := by
  have hh := weight_range m hs
  have he : s = node m (index m s) + weight m s * step m := by
    rw [weight,sub_mul,div_mul_cancel₀ _ (step_pos m).ne',node]
    ring
  have hn : node m (index m s + 1) = node m (index m s) + step m := by
    rw [node,node,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have hl := mul_nonneg hh.1 (step_pos m).le
  have hu := mul_le_of_le_one_left (step_pos m).le hh.2
  rw [hn,abs_sub_le_iff,abs_sub_le_iff]
  constructor <;> constructor <;> linarith

def blend (τ : ℝ) (u v : Vec n) := (1-τ) • u + τ • v

lemma blend_distance {τ : ℝ} {u v w : Vec n} (ha : τ ∈ Icc (0:ℝ) 1)
    (hu : dist u w ≤ L) (hv : dist v w ≤ L) :
    dist (blend τ u v) w ≤ L := by
  rw [blend,dist_eq_norm,
    show (1-τ) • u + τ • v - w = (1-τ) • (u-w) + τ • (v-w) by module]
  apply (norm_add_le _ _).trans
  have ht := sub_nonneg.mpr ha.2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,
    Real.norm_eq_abs,abs_of_nonneg ha.1,← dist_eq_norm,← dist_eq_norm]
  nlinarith [mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_left hv ha.1]

def vertex (D : ℕ → Boundary n) (m : ℕ) (s t : ℝ) :=
  (D m).grid (index m s) (index m t)

def interpolate (D : ℕ → Boundary n) (m : ℕ) (s t : ℝ) :=
  let i := index m s
  let j := index m t
  blend (weight m t)
    (blend (weight m s) ((D m).grid i j) ((D m).grid (i+1) j))
    (blend (weight m s) ((D m).grid i (j+1)) ((D m).grid (i+1) (j+1)))

def limit (D : ℕ → Boundary n) (s t : ℝ) :=
  limUnder atTop (fun m => vertex D m s t)

def cost (L : ℝ) := (8 * (2*L)^5 + 1) * (2*L)

/-- A bounded Hölder path of matrix functions on the spectral disk.
Only a unit margin after the last coordinate is needed. -/
structure Regular {ι : Type} [Fintype ι] [DecidableEq ι] (P : ℝ → ℂ → Mat ι) (γ L S : ℝ) : Prop where
  bound : ∀ s ∈ Icc 0 (S+1), ∀ q : ℂ, ‖q-1‖ ≤ 10 → ‖P s q‖ ≤ L
  holder : ∀ s ∈ Icc 0 (S+1), ∀ t ∈ Icc 0 (S+1), ∀ q : ℂ, ‖q-1‖ ≤ 10 →
    ‖P s q - P t q‖ ≤ L * |s-t|^γ

/-- Uniform error for one axis at the mesh points of one level. -/
def Matches (C : Clifford n) (a : Track n) (P : ℝ → ℂ → Mat C.I) (r γ L S : ℝ) (m : ℕ) :=
  ∀ i, node m i ≤ S+1 → ∃ h : a.ShortTo r i, ∀ q : ℂ, ‖q-1‖ ≤ 10 →
    ‖(a.walk C i h).val q - P (node m i) q‖ ≤ L * (step m)^γ

lemma Matches.near {a : Track n} (h : Matches C a P r γ L S m)
    (hr : 10 < r) (hg : 0 < γ) (hL : 1 ≤ L) (hp : Regular P γ L S)
    (hs : s ∈ Icc 0 S) (hi : |node m i - s| ≤ step m) :
    ∃ h : a.ShortTo r i, (a.walk C i h).BoundedBy 10 (2*L) ∧
      ∀ q : ℂ, ‖q-1‖ ≤ 10 → ‖(a.walk C i h).val q-P s q‖ ≤ 2*L*(step m)^γ := by
  have hl := zero_le_one.trans hL
  have hn : node m i ∈ Icc 0 (S+1) :=
    ⟨node_nonneg m i,by linarith [(abs_sub_le_iff.mp hi).1,hs.2,step_le m]⟩
  have hs' : s ∈ Icc 0 (S+1) := ⟨hs.1,by linarith [hs.2]⟩
  obtain ⟨ha,he⟩ := h _ hn.2
  refine ⟨ha,(a.walk_real C ha).bounded hr ?_,?_⟩
  · intro q hq
    have ht := (he _ hq).trans (mul_le_of_le_one_right hl
      (Real.rpow_le_one (step_pos m).le (step_le m) hg.le))
    linarith [norm_sub_norm_le ((a.walk C i ha).val q) (P (node m i) q),hp.bound _ hn q hq]
  intro q hq
  have ht := (hp.holder _ hn _ hs' q hq).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hi hg.le) hl)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P (node m i) q) _).trans
    (by linarith [he q hq])

private lemma Matches.pair {a b : Track n} {η : ℝ}
    (hm : Matches C a P r γ L S m) (hl : Matches C b P r γ L S l)
    (hr : 10 < r) (hg : 0 < γ) (hL : 1 ≤ L) (hp : Regular P γ L S)
    (hs : s ∈ Icc 0 S) (hs' : s' ∈ Icc 0 S)
    (hi : |node m i - s| ≤ step m) (hj : |node l j - s'| ≤ step l)
    (he : |s-s'|^γ ≤ η) :
    ∃ ha : a.ShortTo r i, ∃ hb : b.ShortTo r j,
      (a.walk C i ha).BoundedBy 10 (2*L) ∧ (b.walk C j hb).BoundedBy 10 (2*L) ∧
      (a.walk C i ha).Within (b.walk C j hb) 2 (2*L*(step m^γ + step l^γ + η)) := by
  obtain ⟨ha,hA,hx⟩ := hm.near hr hg hL hp hs hi
  obtain ⟨hb,hB,hy⟩ := hl.near hr hg hL hp hs' hj
  refine ⟨ha,hb,hA,hB,fun q hq => ?_⟩
  have hq' := hq.trans (show (2:ℝ) ≤ 10 by norm_num)
  have hu := hx _ hq'
  have hv := hy _ hq'
  rw [norm_sub_rev] at hv
  have hw := hp.holder s ⟨hs.1,by linarith [hs.2]⟩ s' ⟨hs'.1,by linarith [hs'.2]⟩ _ hq'
  have he' := (Real.rpow_nonneg (abs_nonneg _) _).trans he
  have ht := mul_le_mul_of_nonneg_left he (zero_le_one.trans hL)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P s q) _).trans
  apply (add_le_add hu (norm_sub_le_norm_sub_add_norm_sub _ (P s' q) _)).trans
  linarith only [hv,hw,ht,mul_nonneg (zero_le_one.trans hL) he']

def Good (C : Clifford n) (D : ℕ → Boundary n) (P Q : ℝ → ℂ → Mat C.I)
    (r γ L S T : ℝ) (m : ℕ) :=
  Matches C (D m).a P r γ L S m ∧ Matches C (D m).b Q r γ L T m

def displacement (γ s t s' t' : ℝ) := |s-s'|^γ + |t-t'|^γ

lemma displacement_self (hg : 0 < γ) (s t : ℝ) : displacement γ s t s t = 0 := by
  simp [displacement,Real.zero_rpow hg.ne']

lemma Good.compare {k p : ℕ}
    (hm : Good C D P Q r γ L S T m) (hl : Good C D P Q r γ L S T l)
    (hr : 10 < r) (hg : 0 < γ) (hL : 1 ≤ L)
    (hp : Regular P γ L S) (ht : Regular Q γ L T)
    (hstart : ∀ x y, (D x).a.x 0 = (D y).a.x 0)
    (hs : s ∈ Icc 0 S) (hx : t ∈ Icc 0 T)
    (hs' : s' ∈ Icc 0 S) (hx' : t' ∈ Icc 0 T)
    (hi : |node m i - s| ≤ step m) (hj : |node m j - t| ≤ step m)
    (hk : |node l k - s'| ≤ step l) (hp' : |node l p - t'| ≤ step l) :
    dist ((D m).grid i j) ((D l).grid k p) ≤
      cost L * (step m^γ + step l^γ + displacement γ s t s' t') := by
  obtain ⟨ha,ha',hP,hP',h₁⟩ := hm.1.pair hl.1 hr hg hL hp hs hs' hi hk
    (show |s-s'|^γ ≤ displacement γ s t s' t' from
      le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  obtain ⟨hb,hb',hQ,hQ',h₂⟩ := hm.2.pair hl.2 hr hg hL ht hx hx' hj hp'
    (show |t-t'|^γ ≤ displacement γ s t s' t' from
      le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
  have hn : 0 ≤ 2*L*(step m^γ + step l^γ + displacement γ s t s' t') := by
    have := step_pos m
    have := step_pos l
    have : 0 < L := zero_lt_one.trans_le hL
    unfold displacement
    positivity
  rw [cost,mul_assoc]
  exact (D l).compare (D m) C hr (by linarith) hn ha' hb' ha hb
    (hstart m l) hP' hQ' hP hQ h₁ h₂

lemma power_zero (hg : 0 < γ) : Tendsto (fun m => step m^γ) atTop (𝓝 0) := by
  have ht : Tendsto step atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [Real.zero_rpow hg.ne'] using ht.rpow_const (Or.inr hg.le)

section

variable (hr : 10 < r) (hg : 0 < γ) (hL : 1 ≤ L) (hp : Regular P γ L S)
  (ht : Regular Q γ L T) (hstart : ∀ x y, (D x).a.x 0 = (D y).a.x 0)
  (hfit : ∀ᶠ m in atTop, Good C D P Q r γ L S T m)

include hr hg hL hp ht hstart hfit

theorem vertex_tendsto (hs : s ∈ Icc 0 S) (hx : t ∈ Icc 0 T) :
    Tendsto (fun m => vertex D m s t) atTop (𝓝 (limit D s t)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hv : Tendsto (fun m => cost L * step m^γ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (power_zero hg).const_mul (cost L)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hfit.and (hv.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))))
  refine ⟨N,fun m hm l hl => ?_⟩
  obtain ⟨h₁,h₁'⟩ := hN m hm
  obtain ⟨h₂,h₂'⟩ := hN l hl
  have he := h₁.compare h₂ hr hg hL hp ht hstart hs hx hs hx
    (neighboring m hs.1).1 (neighboring m hx.1).1
    (neighboring l hs.1).1 (neighboring l hx.1).1
  rw [displacement_self hg,add_zero,mul_add] at he
  exact he.trans_lt (by linarith only [h₁',h₂'])

theorem limit_unit (hs : s ∈ Icc 0 S) (hx : t ∈ Icc 0 T) : ‖limit D s t‖ = 1 := by
  have he := (vertex_tendsto hr hg hL hp ht hstart hfit hs hx).norm
  simpa only [vertex,Boundary.grid_unit] using
    (tendsto_nhds_unique he (show Tendsto (fun m => ‖vertex D m s t‖) atTop (𝓝 1) by
      simp only [vertex,Boundary.grid_unit]
      exact tendsto_const_nhds))

theorem limit_holder (hs : s ∈ Icc 0 S) (hx : t ∈ Icc 0 T)
    (hs' : s' ∈ Icc 0 S) (hx' : t' ∈ Icc 0 T) :
    dist (limit D s t) (limit D s' t') ≤ cost L * displacement γ s t s' t' := by
  have hv := (vertex_tendsto hr hg hL hp ht hstart hfit hs hx).dist
    (vertex_tendsto hr hg hL hp ht hstart hfit hs' hx')
  have hz := (((power_zero hg).add (power_zero hg)).add_const
    (displacement γ s t s' t')).const_mul (cost L)
  rw [zero_add,zero_add] at hz
  refine le_of_tendsto_of_tendsto hv hz ?_
  filter_upwards [hfit] with m hm
  exact hm.compare hm hr hg hL hp ht hstart hs hx hs' hx'
    (neighboring m hs.1).1 (neighboring m hx.1).1
    (neighboring m hs'.1).1 (neighboring m hx'.1).1

theorem limit_continuous :
    ContinuousOn (fun x : ℝ × ℝ => limit D x.1 x.2) (Icc 0 S ×ˢ Icc 0 T) := by
  intro x hx
  let f := fun y : ℝ × ℝ => cost L * displacement γ y.1 y.2 x.1 x.2
  have hc : Continuous f := by
    unfold f displacement
    exact continuous_const.mul
      (((Real.continuous_rpow_const hg.le).comp (continuous_fst.sub continuous_const).abs).add
        ((Real.continuous_rpow_const hg.le).comp (continuous_snd.sub continuous_const).abs))
  have he : Tendsto f (𝓝[Icc 0 S ×ˢ Icc 0 T] x) (𝓝 0) := by
    have hh := (hc.continuousAt (x := x)).continuousWithinAt (s := Icc 0 S ×ˢ Icc 0 T)
    simpa only [show f x = (0:ℝ) by simp only [f,displacement_self hg,mul_zero]] using hh.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact limit_holder hr hg hL hp ht hstart hfit hy.1 hy.2 hx.1 hx.2

lemma grid_error (hm : Good C D P Q r γ L S T m)
    (hs : s ∈ Icc 0 S) (hx : t ∈ Icc 0 T)
    (hi : |node m i - s| ≤ step m) (hj : |node m j - t| ≤ step m) :
    dist ((D m).grid i j) (limit D s t) ≤ cost L * step m^γ := by
  have hv := (tendsto_const_nhds (x := (D m).grid i j)).dist
    (vertex_tendsto hr hg hL hp ht hstart hfit hs hx)
  have hz := ((power_zero hg).const_add (step m^γ)).const_mul (cost L)
  rw [add_zero] at hz
  refine le_of_tendsto_of_tendsto hv hz ?_
  filter_upwards [hfit] with l hl
  have he := hm.compare hl hr hg hL hp ht hstart hs hx hs hx hi hj
    (neighboring l hs.1).1 (neighboring l hx.1).1
  rwa [displacement_self hg,add_zero] at he

/-- The bilinear approximation converges uniformly, with the same
power as the one-dimensional boundary estimates. -/
theorem rate :
    ∀ᶠ m in atTop, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      dist (interpolate D m s t) (limit D s t) ≤ cost L * step m^γ := by
  filter_upwards [hfit] with m hm
  intro s hs t hx
  have he := fun {i j} => grid_error (i := i) (j := j) hr hg hL hp ht hstart hfit hm hs hx
  obtain ⟨h₁,h₂⟩ := neighboring m hs.1
  obtain ⟨h₃,h₄⟩ := neighboring m hx.1
  exact blend_distance (weight_range _ hx.1)
    (blend_distance (weight_range _ hs.1) (he h₁ h₃) (he h₂ h₃))
    (blend_distance (weight_range _ hs.1) (he h₁ h₄) (he h₂ h₄))

end

end Dyadic
end Kpz.Profile.Sphere
