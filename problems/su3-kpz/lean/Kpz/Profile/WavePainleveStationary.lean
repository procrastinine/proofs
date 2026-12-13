module

public import Kpz.Profile.WavePainleveTailPrimitive
public import Kpz.Profile.WaveSchurRectangle

/-!
# The stationary height as a uniquely specified real function
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve

variable {q v H F G U V I : ℝ → ℝ} {y a b : ℝ}

private lemma tail_product {K : ℝ} (hK : 0 ≤ K)
    (hl : Lax q y U V) (hg : Cumulative U V y G)
    (hF : ∀ᶠ s in atTop, 1-F s ≤ K*tailExp 6 s) :
    ∀ᶠ s in atTop, (1-F s)*G s ≤ (K*72)*tailExp 3 s := by
  filter_upwards [hF,eventually_ge_atTop (36:ℝ),hg.right.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1))] with s hs ht hb
  have he : G s ≤ 2*s := by
    change G s - (s-y^2) < 1 at hb
    linarith only [hb,ht,sq_nonneg y]
  apply (mul_le_mul hs he (hg.nonneg hl s) (mul_nonneg hK (tail_pos _ _).le)).trans
  linarith only [mul_le_mul_of_nonneg_left (tail_linear ht) hK]

private lemma reweight {K : ℝ} (hK : 0 ≤ K) (hw : Weight q b H F)
    (hl : Lax q y U V) (hg : Cumulative U V y G)
    (hi : Height (fun _ => 1) G y I a)
    (hF : ∀ᶠ s in atTop, 1-F s ≤ K*tailExp 6 s) :
    ∃ c J, Height F G y J c ∧ c ≤ a := by
  have hc₁ : Continuous F := continuous_iff_continuousAt.mpr fun s => (hw.second s).continuousAt
  have hc₂ : Continuous G := continuous_iff_continuousAt.mpr fun s => (hg.first s).continuousAt
  have hc : Continuous (fun s => (1-F s)*G s) := (continuous_const.sub hc₁).mul hc₂
  have hp (s : ℝ) : 0 ≤ (1-F s)*G s :=
    mul_nonneg (sub_nonneg.mpr (hw.unit s)) (hg.nonneg hl s)
  obtain ⟨D,hD,hr,hn,_⟩ :=
    tail_primitive (by norm_num : (1:ℝ) ≤ 3) hc hp (tail_product hK hl hg hF)
  have ha : Antitone D := fun _ _ h => falling h (fun s _ =>
    ⟨_,hD s,neg_nonpos.mpr (hp s)⟩)
  have hd (s : ℝ) : HasDerivAt (fun x => I x + D x) (F s * G s) s := by
    refine ((hi.first s).add (hD s)).congr_deriv ?_
    ring
  have hb : BddAbove (range D) := by
    refine ⟨I 0 + D 0,?_⟩
    rintro _ ⟨s,rfl⟩
    have h₀ (x : ℝ) : 0 ≤ I x :=
      left_limit hi.left (fun t _ => ⟨_,hi.first t,by simpa using hg.nonneg hl t⟩)
    rcases le_total s 0 with hs|hs
    · exact (le_add_of_nonneg_left (h₀ s)).trans (growing (f:=fun x => I x + D x)
        hs fun t _ => ⟨_,hd t,mul_nonneg (hw.nonneg t) (hg.nonneg hl t)⟩)
    exact (ha hs).trans (le_add_of_nonneg_left (h₀ 0))
  let L := ⨆ s, D s
  have ht : Tendsto D atBot (𝓝 L) := tendsto_atBot_ciSup ha hb
  refine ⟨a-L,fun s => I s + D s - L,⟨fun s => (hd s).sub_const _,?_,?_⟩,
    sub_le_self _ ((hn 0).trans (le_ciSup hb 0))⟩
  · simpa only [zero_add,sub_self] using (hi.left.add ht).sub_const L
  have he := (hi.right.add hr).sub_const L
  rw [add_zero] at he
  exact he.congr (fun s => by ring)

theorem ReferenceIntegral.reweight_zero (h : ReferenceIntegral 0 y a) (hb : b ∈ Icc (0:ℝ) 1) :
    ∃ c, ReferenceIntegral b y c ∧ c ≤ a := by
  obtain ⟨q,v,H,F,U,V,G,I,hq,hw,hl,hg,hi⟩ := h
  obtain ⟨_,rfl⟩ := hw.unique (Weight.one q)
  obtain ⟨K,P,hp,hT⟩ := hq.weight hb
  obtain ⟨c,J,hj,hc⟩ := reweight (mul_nonneg hb.1 (sq_nonneg _)) hp hl hg hi hT
  exact ⟨c,⟨q,v,K,P,U,V,G,J,hq,hp,hl,hg,hj⟩,hc⟩

theorem ReferenceIntegral.exists_unique (hb : b ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    ∃! a, ReferenceIntegral b y a := by
  obtain ⟨_,ha,_⟩ := Schur.Rectangle.exists_unique hy
  obtain ⟨c,hc,_⟩ := ha.reweight_zero hb
  exact ⟨c,hc,fun _ h => h.unique hc⟩

/-- Half the stationary height variance in the Prähofer–Spohn convention. -/
def stationaryHeight (x : ℝ) : ℝ :=
  (ReferenceIntegral.exists_unique (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)
    (abs_nonneg x)).exists.choose

theorem stationaryHeight_spec (hy : 0 ≤ y) : ReferenceIntegral 1 y (stationaryHeight y) := by
  have he : ReferenceIntegral 1 |y| (stationaryHeight y) :=
    (ReferenceIntegral.exists_unique (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)
      (abs_nonneg y)).exists.choose_spec
  rwa [abs_of_nonneg hy] at he

end Kpz.Profile.Painleve
