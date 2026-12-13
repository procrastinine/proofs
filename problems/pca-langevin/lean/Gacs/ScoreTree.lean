import Gacs.SoftMaximum

/-!
# Smoothing over a family of witnesses

Group the possible witnesses by one containing region at each scale. The
family of regions may be chosen independently at different scales. A path's
own incidence is charged on a decrease, and the incidence of the larger
region on an increase. The entropy is a sum of costs divided by the
corresponding slopes.
-/

open Real

noncomputable section

namespace Gacs.Smooth

variable {ι κ : Type*}

theorem Form.Local.mono_set {f : Form ι} {A B : Finset ι} (h : f.Local A)
    (hs : A ⊆ B) : f.Local B :=
  fun z d a h' => h z d a fun i hi => h' i (hs hi)

/-- Regions and incident test counts for operations with indices in `ℕ`. -/
structure Cover (ι κ : Type*) where
  family : Finset ι
  region : ℕ → ι → κ
  list : ℕ → Finset κ
  mem : ∀ j i, i ∈ family → region j i ∈ list j
  t : ℕ → ℝ
  pos : ∀ j, 0 < t j
  anti : Antitone t
  cap : ℕ → ℝ
  level : ℕ → ℕ
  count : ℕ → ι → ℝ
  size : ℕ → κ → ℝ
  fits : ∀ o i, i ∈ family →
    count o i ≤ size o (region (level o) i) ∧ count o i ≤ cap (level o)
  nonneg : ∀ o i, i ∈ family → 0 ≤ size o (region (level o) i)

namespace Cover

variable (c : Cover ι κ)

def charge (o : ℕ) (i : ι) : ℝ :=
  exp (c.t (c.level o) * c.cap (c.level o)) * c.size o (c.region (c.level o) i)

def entropy (A : ℝ) (n : ℕ) :=
  log (c.family.card:ℝ)/A + ∑ j ∈ Finset.range n, log ((c.list j).card:ℝ)/c.t j

structure Good (A : ℝ) (n : ℕ) (F : Finset ι) (f : Form ι) : Prop where
  support : f.Local F
  ge : ∀ z i, i ∈ F → z i ≤ f.val z
  le : ∀ z (a : ℝ), (∀ i ∈ F, z i ≤ a) → f.val z ≤ a + c.entropy A n
  pays : ∀ o, c.level o < n → f.Pays (c.t (c.level o)) (c.count o) (c.charge o)

theorem base {A : ℝ} (hA : 0 < A) {F : Finset ι} (hs : F ⊆ c.family) (hf : F.Nonempty) :
    ∃ f, c.Good A 0 F f := by
  refine ⟨Form.combine F Form.leaf A hf hA, ?_, ?_, ?_, ?_⟩
  · apply Form.combine_local
    exact fun i hi _ _ _ hd => hd i hi
  · exact fun z _ hi => Form.combine_ge F _ A hf hA hi z
  · intro z a ha
    have hp : 0 < (F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hf
    refine (Form.combine_le F _ A hf hA z (a := a) ha).trans ?_
    simp only [entropy, Finset.range_zero, Finset.sum_empty, add_zero]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (log_le_log hp (by exact_mod_cast Finset.card_le_card hs)) hA.le) _
  · exact fun o h => (Nat.not_lt_zero _ h).elim

/-- Choose one group at each resolution, with no nesting condition on the regions. -/
theorem tree {A : ℝ} (hA : 0 < A) (n : ℕ) {F : Finset ι}
    (hs : F ⊆ c.family) (hf : F.Nonempty) :
    ∃ f, c.Good A n F f := by
  classical
  induction n generalizing F with
  | zero => exact c.base hA hs hf
  | succ n ih =>
    let I := F.image (c.region n)
    let U := fun v => F.filter fun i => c.region n i = v
    have hi : I.Nonempty := hf.image _
    have sub (v : κ) : U v ⊆ F := Finset.filter_subset _ _
    have he (v : κ) (hv : v ∈ I) : (U v).Nonempty := by
      obtain ⟨i,hh,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨i, Finset.mem_filter.mpr ⟨hh,rfl⟩⟩
    have hchildren : ∀ v, ∃ f, v ∈ I → c.Good A n (U v) f := by
      intro v
      by_cases hv : v ∈ I
      · obtain ⟨f,hf'⟩ := ih ((sub v).trans hs) (he v hv)
        exact ⟨f, fun _ => hf'⟩
      · exact ⟨Form.trivial ι, fun h => (hv h).elim⟩
    choose g hg using hchildren
    refine ⟨Form.combine I g (c.t n) hi (c.pos n), ?_, ?_, ?_, ?_⟩
    · exact Form.combine_local _ _ _ _ _ fun v hv =>
        (hg v hv).support.mono_set (sub v)
    · intro z i hh
      have h₁ : c.region n i ∈ I := Finset.mem_image_of_mem _ hh
      have h₂ : i ∈ U (c.region n i) := Finset.mem_filter.mpr ⟨hh,rfl⟩
      exact ((hg _ h₁).ge z i h₂).trans (Form.combine_ge I _ _ _ _ h₁ z)
    · intro z a ha
      have hsub : I ⊆ c.list n := by
        intro v hv
        obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hv
        exact c.mem n i (hs h)
      have hp : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hi
      have hlog := log_le_log hp
        (show (I.card:ℝ) ≤ (c.list n).card by exact_mod_cast Finset.card_le_card hsub)
      refine (Form.combine_le I g _ _ _ z (a := a + c.entropy A n)
        (fun v hv => (hg _ hv).le z a fun i hh => ha i (sub v hh))).trans ?_
      unfold entropy
      rw [Finset.sum_range_succ]
      simp only [← add_assoc]
      exact add_le_add_right (div_le_div_of_nonneg_right hlog (c.pos n).le) _
    · intro o ho
      apply Form.combine_pays _ _ _ _ _ (c.anti (Nat.lt_succ_iff.mp ho))
      intro v hv
      rcases (Nat.lt_succ_iff.mp ho).eq_or_lt with h|h
      · obtain ⟨i,hv'⟩ := he v hv
        have hn := c.nonneg o i (hs (sub v hv'))
        rw [h, (Finset.mem_filter.mp hv').2] at hn
        apply (hg v hv).support.pays (c.pos _) hn (q := c.cap (c.level o))
        · intro y hy
          have hvy : c.region (c.level o) y = v := h ▸ (Finset.mem_filter.mp hy).2
          simpa only [hvy] using c.fits o y (hs (sub v hy))
        · intro y hy
          unfold charge
          rw [h, (Finset.mem_filter.mp hy).2]
      · exact (hg v hv).pays o h

end Cover
end Gacs.Smooth
