import Kpz.ModeExclusion.GaugeSelection

/-!
# A finite test on an arc

The two endpoints have an arbitrarily small prescribed budget. The
interior points have only an average bound, uniform in the requested
endpoint accuracy and in the fineness of the subdivision.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Kpz.Profile.Gauge

def node (h : ℝ) (p : ℕ) (k : Fin (p+1)) := (k:ℝ) / (p+1) * h

def OnMesh (h : ℝ) (p : ℕ) (P : ℝ → Prop) :=
  P 0 ∧ P h ∧ ∀ k : Fin (p+1), P (node h p k)

variable {h D δ : ℝ} {p : ℕ}

lemma node_mem (hh : h ∈ Icc (0:ℝ) 1) (k : Fin (p+1)) : node h p k ∈ Icc (0:ℝ) 1 := by
  have hn : (k:ℝ) ≤ p+1 := by exact_mod_cast k.isLt.le
  have hc := hh.1
  exact ⟨by unfold node; positivity,
    (mul_le_of_le_one_left hc ((div_le_one (by positivity)).mpr hn)).trans hh.2⟩

lemma OnMesh.mono {P Q : ℝ → Prop} (hp : OnMesh h p P) (hf : ∀ s, P s → Q s) :
    OnMesh h p Q := ⟨hf _ hp.1,hf _ hp.2.1,fun k => hf _ (hp.2.2 k)⟩

lemma OnMesh.eventually {X : Type*} {l : Filter X} {P : X → ℝ → Prop}
    (hp : OnMesh h p (fun s => ∀ᶠ x in l, P x s)) :
    ∀ᶠ x in l, OnMesh h p (P x) := hp.1.and (hp.2.1.and (eventually_all.mpr hp.2.2))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma select_arc (hh : h ∈ Icc (0:ℝ) 1) (hd : 0 < D) (hδ : 0 < δ)
    (c : ℝ → ℝ → X → ℝ) (P : ℝ → ℝ → X → Prop)
    (hc : ∀ᶠ N : ℝ in atTop, (∫ x, c N 0 x ∂μ) ≤ δ ∧ (∫ x, c N h x ∂μ) ≤ δ ∧
      ∀ s ∈ Icc (0:ℝ) 1, Integrable (c N s) μ ∧ (∫ x, c N s x ∂μ) ≤ D ∧
        ∀ᵐ x ∂μ, 0 ≤ c N s x ∧ P N s x) :
    ∃ x, ∃ᶠ p in atTop, ∃ᶠ N in atTop, OnMesh h p (fun s => P N s x) ∧
      c N 0 x ≤ 4*δ ∧ c N h x ≤ 4*δ ∧
      ∑ k, c N (node h p k) x ≤ 4*D*(p+1:ℝ) := by
  let g (p : ℕ) (N : ℝ) (x : X) :=
    D * (c N 0 x + c N h x) + δ / (p+1) * ∑ k, c N (node h p k) x
  let Q (p : ℕ) (N : ℝ) (x : X) := OnMesh h p (fun s => 0 ≤ c N s x ∧ P N s x)
  have he (p : ℕ) : ∀ᶠ N in atTop, Integrable (g p N) μ ∧
      (∫ x, g p N x ∂μ) ≤ 3*δ*D ∧ ∀ᵐ x ∂μ, 0 ≤ g p N x ∧ Q p N x := by
    filter_upwards [hc] with N hN
    obtain ⟨ha,hb,hN⟩ := hN
    have hi := hN 0 (left_mem_Icc.mpr zero_le_one)
    have hj := hN h hh
    have hm (k : Fin (p+1)) := hN _ (node_mem hh k)
    have hs := integrable_finsetSum Finset.univ (fun k _ => (hm k).1)
    have hf : Integrable (fun x => D * (c N 0 x + c N h x)) μ :=
      (hi.1.add hj.1).const_mul D
    have hu : 0 ≤ δ / (p+1:ℝ) := by positivity
    refine ⟨hf.add (hs.const_mul _),?_,?_⟩
    · unfold g
      rw [integral_add hf (hs.const_mul _),integral_const_mul,integral_const_mul,
        integral_add hi.1 hj.1,integral_finsetSum _ (fun k _ => (hm k).1)]
      have hw := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (hm k).2.1)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one] at hw
      apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hb) hd.le)
        (mul_le_mul_of_nonneg_left hw hu)).trans
      field_simp
      linarith
    filter_upwards [hi.2.2,hj.2.2,ae_all_iff.mpr (fun k => (hm k).2.2)] with x h₁ h₂ h₃
    exact ⟨add_nonneg (mul_nonneg hd.le (add_nonneg h₁.1 h₂.1))
      (mul_nonneg hu (Finset.sum_nonneg (fun k _ => (h₃ k).1))),h₁,h₂,h₃⟩
  obtain ⟨x,hx⟩ := select_mesh g Q (μ:=μ) (B:=4*δ*D) (by positivity)
    (by nlinarith [mul_pos hδ hd]) he
  refine ⟨x,hx.mono fun p hp => hp.mono ?_⟩
  rintro N ⟨ha,hb⟩
  refine ⟨OnMesh.mono hb (fun _ b => b.2),?_⟩
  have hi := hb.1.1
  have hj := hb.2.1.1
  have hw : 0 ≤ δ / (p+1:ℝ) * ∑ k, c N (node h p k) x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => (hb.2.2 k).1))
  have ht := (le_add_of_nonneg_right hw).trans ha.le
  rw [mul_comm D, mul_le_mul_iff_left₀ hd] at ht
  refine ⟨by linarith,by linarith,?_⟩
  have hs := (le_add_of_nonneg_left (mul_nonneg hd.le (add_nonneg hi hj))).trans ha.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hs
  apply (mul_le_mul_iff_right₀ hδ).mp
  linarith

end Kpz.Profile.Gauge
