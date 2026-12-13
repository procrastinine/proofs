module

public import Mbl.Heisenberg.Rotation.Matrix
public import Mbl.Heisenberg.Rotation.Panels

/-!
# Local comparisons and the full diagonal

Masking the spins outside a rectangle leaves its energy difference
unchanged when the rectangle includes the starting collar. At the
outer collar all contributing earlier corrections have been included.
Consequently the last comparison is the exact commutator denominator
of the current diagonal.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Memory

variable {b : Grid} {I J L : Span} {d : Data b} {F : Corrections b} {q : ℕ}
  {A : Family b q} {W T K Q : ℝ} {ω : Sample} {δ : Config b.volume} {X : Tree b}

def level (d : Data b) (F : Corrections b) (ω : Sample) (r : ℕ) (s : Config b.volume) : ℝ :=
  d.diagonal ω s + ∑ J ∈ Span.shorter b b.full r, F J ω s

def levelOp (d : Data b) (F : Corrections b) (ω : Sample) (r : ℕ) :=
  realDiag (level d F ω r)

def localGap (d : Data b) (F : Corrections b) (ω : Sample) (r : ℕ)
    (s t : Config b.volume) (J : Span) : ℝ :=
  d.gap s t ω + ∑ L ∈ Span.shorter b J r, (F L ω s - F L ω t)

lemma localGap_swap (d : Data b) (F : Corrections b) (ω : Sample) (r : ℕ)
    (s t : Config b.volume) (J : Span) :
    localGap d F ω r t s J = -localGap d F ω r s t J := by
  simp only [localGap,Data.gap,sum_sub_distrib]
  ring

lemma localGap_diff_swap (d : Data b) (F : Corrections b) (ω : Sample)
    (I J : Span) (s t : Config b.volume) :
    Span.diff b I J (fun L => (localGap d F ω I.len t s L)⁻¹) =
      -Span.diff b I J (fun L => (localGap d F ω I.len s t L)⁻¹) := by
  simp_rw [localGap_swap d F ω I.len s t,inv_neg]
  exact Span.diff_neg _ _ _ _

lemma change_site (hδ : active b δ ⊆ I.cells) (s : Config b.volume) {i : ↥b.volume}
    (hi : s i ≠ xor s δ i) : i.val ∈ I.sites b := by
  by_contra h
  exact hi (by simp [xor,unchanged hδ h])

lemma disjoint_delta (hf : F.Local) (hl : L.Valid b) (hδ : active b δ ⊆ I.cells)
    (hm : ¬L.Meets I) (ω : Sample) (s : Config b.volume) :
    F L ω s - F L ω (xor s δ) = 0 := by
  refine sub_eq_zero.mpr (hf.reads _ hl _ _ _ fun i hi => ?_)
  by_contra hn
  have h₁ := Span.mem_sites.mp (change_site hδ s hn)
  have h₂ := Span.mem_sites.mp hi
  exact hm (by unfold Span.Meets; omega)

lemma Data.gap_mask (hd : Prepared d W T K Q)
    (hδ : active b δ ⊆ I.cells) (hj : (I.base b).Within J) (ω : Sample) (s : Config b.volume) :
    d.gap (mask (J.sites b) s) (mask (J.sites b) (xor s δ)) ω = d.gap s (xor s δ) ω := by
  simp only [gap,diagonal,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hr := reads_diagonal (hd.E_support k hk ω)
  by_cases hh : ∃ i : ↥b.volume, s i ≠ xor s δ i ∧ i.val ∈ b.around k R
  · obtain ⟨i,hi,hm⟩ := hh
    have hc := Span.mem_sites.mp (change_site hδ s hi)
    have ha := b.mem_around.mp hm
    have hs : b.around k R ⊆ J.sites b := by
      intro z hz
      have hx := b.mem_around.mp hz
      have hv := b.mem_cells.mp (b.cell_mem hx.1)
      simp only [Span.Within,Span.base,Span.expand] at hj
      exact Span.mem_sites.mpr ⟨hx.1,by omega⟩
    rw [(hr.mono hs).mask_eq,(hr.mono hs).mask_eq]
  · have he (i : ↥b.volume) (hi : i.val ∈ b.around k R) : s i = xor s δ i :=
      by_contra fun hn => hh ⟨i,hn,hi⟩
    have h₁ := hr _ _ he
    have h₂ : d.E k ω (mask (J.sites b) s) = d.E k ω (mask (J.sites b) (xor s δ)) :=
      hr _ _ fun i hi => by simp only [mask,he i hi]
    rw [h₁,h₂,sub_self,sub_self]

lemma transition_value (hd : Prepared d W T K Q) (hf : F.Local)
    (hδ : active b δ ⊆ I.cells) (hj : (I.base b).Within J) (ω : Sample) (s : Config b.volume) :
    (Key.transition b I.len J s δ).value d F ω = localGap d F ω I.len s (xor s δ) J := by
  simp only [Key.value,Key.transition,localGap,Data.gap_mask hd hδ hj]
  congr 1
  refine sum_congr rfl fun L hl => ?_
  obtain ⟨hv,_,hw⟩ := Span.mem_shorter.mp hl
  have hr := (hf.reads _ hv ω).mono (hw.sites_subset b)
  exact congrArg₂ (·-·) (hr.mask_eq s) (hr.mask_eq (xor s δ))

theorem localGap_outer (d : Data b) (hf : F.Local) (hδ : active b δ ⊆ I.cells)
    (ω : Sample) (s : Config b.volume) :
    localGap d F ω I.len s (xor s δ) (I.outer b) =
      level d F ω I.len s - level d F ω I.len (xor s δ) := by
  rw [localGap,level,level,add_sub_add_comm,← sum_sub_distrib]
  congr 1
  apply sum_subset
  · intro L hl
    obtain ⟨hv,hs,_⟩ := Span.mem_shorter.mp hl
    exact Span.mem_shorter.mpr ⟨hv,hs,Grid.in_full hv⟩
  intro L hl hn
  obtain ⟨hv,hs,_⟩ := Span.mem_shorter.mp hl
  exact disjoint_delta hf hv hδ
    (fun hm => hn (Span.mem_shorter.mpr ⟨hv,hs,hv.subset_outer hs hm⟩)) ω s

lemma Span.panel_back (h : J ∈ Span.panels b I) (c : Corner) :
    Span.back b I J c ∈ Span.panels b I :=
  Span.mem_panels.mpr ⟨Span.back_inside (Span.mem_panels.mp h).1 c,
    (Span.back_within b _ _ c).trans (Span.mem_panels.mp h).2⟩

theorem localGap_nonzero (hd : Prepared d W T K Q) (hf : F.Local)
    (hx : Success A d F K b.full ω) (hi : I.Valid b) (hδ : active b δ ⊆ I.cells)
    (ha : (active b δ).Nonempty) (hj : J ∈ Span.panels b I) (s : Config b.volume) :
    localGap d F ω I.len s (xor s δ) J ≠ 0 := by
  obtain ⟨hl,hr⟩ := Span.mem_panels.mp hj
  rw [← transition_value hd hf hδ hl]
  exact hx.nonzero (Key.transition_valid hi (hi.panel hj) hl hr ha hδ s)
    (Grid.in_full (hi.panel hj))

lemma Tree.reciprocal_eq (hd : Prepared d W T K Q) (hf : F.Local)
    (hv : X.Valid) (hj : J ∈ Span.panels b X.span)
    (ω : Sample) (s : Config b.volume) (c : Corner) :
    X.reciprocal d F J ω s c =
      (localGap d F ω X.span.len s (xor s X.shift) (Span.back b X.span J c))⁻¹ :=
  congrArg Inv.inv (transition_value hd hf hv.supported (Span.back_inside
    (Span.mem_panels.mp hj).1 c) ω s)

end Mbl.Heisenberg.Rotation
