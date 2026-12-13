module

public import Quench.Thermal.Towers.Accumulation

/-!
# Finiteness of the lower family

The Fourier identities give a uniform bound on the mass observed at
zero after the same number of transitions in both indices. Every
initial state reaches the limiting probability of zero. Fatou's
inequality therefore bounds the total mass, without assuming the
initial measure is finite.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {ν μ : Matrix} {o : Offsets} {r s : ℝ} {f g : ℕ → ℝ}

def mass (ν : Matrix) := pair ν ones ones

theorem Positive.mass_nonneg (h : Positive ν) : 0 ≤ mass ν :=
  h.total_nonneg fun _ _ => by simp [tensor,ones]

theorem Positive.pair_bound (h : Positive ν) {w : ℕ → ℝ} {A B : ℝ} (hw : Moment ν w)
    (hf : ∀ i, |f i| ≤ A * w i) (hg : ∀ i, |g i| ≤ B * w i) :
    pair ν f g ≤ A * B * pair ν w w := by
  have hh := h.product hw hf hg
  rw [pair,pair,← total_const_mul]
  refine h.total_le hh (hw.finite.const_mul _) fun i j => ?_
  rw [tensor,tensor,mul_mul_mul_comm A B]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hf i) (hg j) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

theorem pair_const (ν : Matrix) (a b : ℝ) :
    pair ν (fun _ => a) (fun _ => b) = a * b * mass ν := by
  rw [mass,pair,pair,← total_const_mul]
  exact total_congr _ fun _ _ => by simp [ones,tensor]

theorem Positive.pair_limit (h : Positive ν) (hν : Moment ν ones)
    {a b : ℝ} (hf : Bound ones f) (hg : Bound ones g)
    (hu : ∀ i, Tendsto (fun n => o.iter f n i) atTop (𝓝 a))
    (hv : ∀ i, Tendsto (fun n => o.iter g n i) atTop (𝓝 b)) :
    Tendsto (fun n => pair ν (o.iter f n) (o.iter g n)) atTop (𝓝 (a*b*mass ν)) := by
  obtain ⟨C,_,hc⟩ := hf
  obtain ⟨D,_,hd⟩ := hg
  have h1 (n i : ℕ) : |o.iter f n i| ≤ C :=
    o.iter_bound (fun i => by simpa [ones] using hc i) n i
  have h2 (n i : ℕ) : |o.iter g n i| ≤ D :=
    o.iter_bound (fun i => by simpa [ones] using hd i) n i
  rw [← pair_const]
  refine h.dominated (hν.finite.const_mul (C*D)) (fun n i j => ?_)
    (fun i j => (hu i).mul (hv j))
  simp only [tensor,ones,mul_one,abs_mul]
  exact mul_le_mul (h1 n i) (h2 n j) (abs_nonneg _) ((abs_nonneg _).trans (h1 n i))

namespace Compatible

theorem observed_bound (h : Compatible o ν μ) (hr : o.Strip r) (hw : Moment ν (o.v r))
    (hs : o.Strip s) (hp : 0 < s) (hu : Moment μ (o.v s))
    (hf : Bound (o.v r) f) (hb : Bound ones f) (ha : Antitone f) :
    ∃ B : ℝ, ∀ n, pair ν (o.iter f n) (o.iter f n) ≤ B := by
  obtain ⟨C,_,hc⟩ := o.partialE_bound hs hp hb ha
  obtain ⟨D,_,hd⟩ := ((o.E_bounded hs hp).map hb).act
  refine ⟨pair ν f f + C*D*pair μ (o.v s) (o.v s),fun n => ?_⟩
  rw [h.balance hr hw hf hf,← two_mul,h.accumulated hr hw hs hp hu hf hb ha]
  exact add_le_add le_rfl (h.upper.pair_bound hu (hc n) hd)

theorem finite_mass (h : Compatible o ν μ) (hr : o.Strip r) (hw : Moment ν (o.v r))
    (hs : o.Strip s) (hp : 0 < s) (hu : Moment μ (o.v s)) : Moment ν ones := by
  obtain ⟨B,hB⟩ := h.observed_bound hr hw hs hp hu
    (spike_weight (o.v_pos hr) 0) (spike_bound 0) spike_anti
  have hl : Moment ν (fun _ => o.law 0) :=
    h.lower.fatou (f := fun n => tensor (o.iter (spike 0) n) (o.iter (spike 0) n))
      (fun _ _ _ => mul_nonneg (o.iter_nonneg (spike_nonneg _) _ _)
        (o.iter_nonneg (spike_nonneg _) _ _))
      (fun n => (h.lower.moment hw (o.iter_weight hr (spike_weight (o.v_pos hr) 0) n)).finite)
      hB (fun i j => (o.iter_spike 0 i).mul (o.iter_spike 0 j))
  refine h.lower.moment hl ⟨_,(inv_pos.mpr (o.law_pos 0)).le,fun i => ?_⟩
  rw [ones,abs_one,inv_mul_cancel₀ (o.law_pos 0).ne']

theorem source_step (h : Compatible o ν μ) (hw : Moment ν ones)
    (hs : o.Strip s) (hp : 0 < s) (hu : Moment μ (o.v s)) (hf : Bound ones f)
    (hg : Bound ones g) :
    pair ν (act o.P f) (act o.P g) = pair ν f g + pair μ (act o.E f) (act o.E g) := by
  have he := o.E_bounded hs hp
  exact h.source.pair h.lower h.upper hw hu hf hg (o.P_bounded.map hf) (o.P_bounded.map hg)
    (he.map hf) (he.map hg)

theorem upper_bound (h : Compatible o ν μ) (hw : Moment ν ones)
    (hs : o.Strip s) (hp : 0 < s) (hu : Moment μ (o.v s)) (hf : Bound ones f)
    (ha : Monotone f) (hn : ∀ i, 0 ≤ f i) :
    pair μ (act o.E f) (act o.E f) ≤ o.mean f * o.mean f * mass ν := by
  have ht := h.lower.pair_limit hw hf hf (o.iter_mono_limit hf ha) (o.iter_mono_limit hf ha)
  have hh : Monotone (fun n => pair ν (o.iter f n) (o.iter f n)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hb := o.iter_bounded hf n
    have hk := o.E_mono hb (o.iter_mono hf ha n)
    rw [Offsets.iter,h.source_step hw hs hp hu hb hb]
    exact le_add_of_nonneg_right (h.upper.total_nonneg fun i j =>
      mul_nonneg_of_nonpos_of_nonpos (hk i) (hk j))
  have hv := ge_of_tendsto ht ((eventually_ge_atTop 1).mono fun n hn => hh hn)
  change pair ν (act o.P f) (act o.P f) ≤ _ at hv
  rw [h.source_step hw hs hp hu hf hf] at hv
  have hb : 0 ≤ pair ν f f := by
    exact h.lower.total_nonneg fun i j => mul_nonneg (hn i) (hn j)
  exact (le_add_of_nonneg_left hb).trans hv

end Compatible

end Quench.Tower
end
