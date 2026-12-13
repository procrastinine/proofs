module

public import Mbl.Heisenberg.Trees.Basic

/-!
# Local diagonal corrections

The denominator of a transition includes only diagonal terms from
strictly shorter scales. It can be read from the fields in the marked
rectangle, even when the original diagonal interaction has positive
range. The support condition on the principal transition is essential
for this assertion.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Span

variable {b : Grid} {I J : Span}

lemma Within.refl (I : Span) : I.Within I := ⟨le_rfl,le_rfl⟩

lemma Within.expand (h : I.Within J) (b : Grid) (r : ℕ) :
    (I.expand b r).Within (J.expand b r) := by
  simp only [Within,Span.expand] at *
  omega

/-- A finite index set for cell intervals. -/
def all (b : Grid) : Finset Span :=
  ((b.cells ×ˢ b.cells).filter fun ij => ij.1 ≤ ij.2).image fun ij => ⟨ij.1,ij.2⟩

@[simp] lemma mem_all : I ∈ all b ↔ I.Valid b := by
  rcases I with ⟨l,r⟩
  simp [all,Valid]
  omega

/-- Locations of the shorter diagonal terms included in a denominator. -/
def shorter (b : Grid) (I : Span) (r : ℕ) : Finset Span :=
  (all b).filter fun J => J.len < r ∧ I.lo ≤ J.lo ∧ J.hi ≤ I.hi

@[simp] lemma mem_shorter {r : ℕ} :
    J ∈ shorter b I r ↔ J.Valid b ∧ J.len < r ∧ J.Within I := by
  simp only [shorter,mem_filter,mem_all,Within]

end Span

variable {Λ S : Finset ℤ} {b : Grid} {I J : Span} {W T K Q : ℝ}

/-- Dependence on the input spin string in a given set of sites. -/
def Reads {α : Type*} (S : Finset ℤ) (f : Config Λ → α) : Prop :=
  ∀ s t, (∀ i : ↥Λ, i.val ∈ S → s i = t i) → f s = f t

lemma Reads.mono {α : Type*} {f : Config Λ → α} {S' : Finset ℤ}
    (h : Reads S f) (hS : S ⊆ S') : Reads S' f :=
  fun s t hst => h s t fun i hi => hst i (hS hi)

lemma Reads.mask_eq {α : Type*} {f : Config Λ → α} (h : Reads S f) (s : Config Λ) :
    f (mask S s) = f s := h _ _ fun i hi => by simp [mask,hi]

lemma reads_entry {A : Op Λ} (h : Supported S A) (δ : Config Λ) :
    Reads S (fun s => A s (xor s δ)) := by
  intro s t hst
  let g : ProductSystem.Relabel (fun _ : ↥Λ => Bool) := fun i => Equiv.swap (s i) (t i)
  have hg : ∀ i ∈ univ.filter (fun i : ↥Λ => i.val ∈ S), ∀ v, g i v = v := by
    intro i hi v
    simp only [g,hst i (mem_filter.mp hi).2,Equiv.swap_self,Equiv.refl_apply]
  have hs : ProductSystem.relabel g s = t := by funext i; simp [g,ProductSystem.relabel]
  have ht : ProductSystem.relabel g (xor s δ) = xor t δ := by
    funext i
    change Equiv.swap (s i) (t i) (Bool.xor (s i) (δ i)) = Bool.xor (t i) (δ i)
    cases s i <;> cases t i <;> cases δ i <;> decide
  simpa only [hs,ht] using (ProductSystem.OnSites.fixed h g hg s (xor s δ)).symm

@[simp] lemma xor_zero (s : Config Λ) : xor s (fun _ => false) = s := by
  funext i
  simp [xor]

lemma reads_diagonal {f : Config Λ → ℝ} (h : Supported S (realDiag f)) : Reads S f := by
  intro s t hst
  simpa [realDiag] using reads_entry h (fun _ => false) s t hst

lemma localSpace_congr {f : Sample → ℕ} (hf : Measurable[localSpace field S] f)
    {x y : Sample} (h : ∀ i ∈ S, x i = y i) : f x = f y := by
  let m : MeasurableSpace Sample := {
    MeasurableSet' := fun A => x ∈ A ↔ y ∈ A
    measurableSet_empty := Iff.rfl
    measurableSet_compl := fun _ hc => not_congr hc
    measurableSet_iUnion := fun u hu => by
      simp only [Set.mem_iUnion]
      exact exists_congr hu }
  have hm : localSpace field S ≤ m := by
    apply iSup₂_le
    intro i hi A hA
    obtain ⟨V,_,rfl⟩ := hA
    change x i ∈ V ↔ y i ∈ V
    rw [h i hi]
  exact (show x ∈ f ⁻¹' {f y} ↔ y ∈ f ⁻¹' {f y} from
    hm _ (hf (measurableSet_singleton _))).mpr rfl

/-- The correction at J is the sum of diagonal terms assigned to J. -/
abbrev Corrections (b : Grid) := Span → Sample → Config b.volume → ℝ

namespace Corrections

variable (F : Corrections b)

structure Local : Prop where
  reads : ∀ J, J.Valid b → ∀ ω, Reads (J.sites b) (F J ω)
  measurable : ∀ J, J.Valid b → ∀ s, Measurable[localSpace field (J.sites b)]
    (fun ω => F J ω s)

/-- Secant bound at one earlier scale, on a pair of samples in the same chart. -/
def Regular (K : ℝ) (J : Span) (x y : Sample) : Prop :=
  ∀ h : ℝ, 0 ≤ h → (∀ z ∈ J.sites b, |x z - y z| ≤ h) →
    ∀ s, |F J x s - F J y s| ≤ Real.exp (-400*K*J.len) * h

end Corrections

variable {d : Data b} {F : Corrections b} {g : Key b}

namespace Key

def delta (g : Key b) (F : Corrections b) (J : Span) (ω : Sample) :=
  F J ω g.s - F J ω g.t

def value (g : Key b) (d : Data b) (F : Corrections b) (ω : Sample) :=
  d.gap g.s g.t ω + ∑ J ∈ Span.shorter b g.span g.r, g.delta F J ω

lemma Valid.relevant (h : g.Valid) {k : ℤ}
    (hk : ∃ i : ↥b.volume, g.s i ≠ g.t i ∧ i.val ∈ b.around k R) :
    b.around k R ⊆ g.span.sites b := by
  obtain ⟨I,hI,_,hi,_,hsub⟩ := h.shape
  obtain ⟨i,hc,ha⟩ := hk
  have hl := Span.mem_cells.mp (hsub (mem_change.mpr ⟨i,hc,rfl⟩))
  have hs := b.mem_around.mp ha
  intro z hz
  obtain ⟨hv,hz₁,hz₂⟩ := b.mem_around.mp hz
  have hx := b.mem_cells.mp (b.cell_mem hv)
  simp only [Span.Within,Span.base,Span.expand] at hi
  exact Span.mem_sites.mpr ⟨hv,by omega⟩

lemma Valid.gap_local (h : g.Valid) (hd : Prepared d W T K Q) :
    Measurable[localSpace field (g.span.sites b)] (d.gap g.s g.t) := by
  have he : d.gap g.s g.t = fun ω => ∑ k ∈ b.cells, (d.E k ω g.s - d.E k ω g.t) := by
    funext ω
    simp only [Data.gap,Data.diagonal,sum_sub_distrib]
  rw [he]
  apply Finset.measurable_sum
  intro k hk
  by_cases hhit : ∃ i : ↥b.volume, g.s i ≠ g.t i ∧ i.val ∈ b.around k R
  · exact ((hd.E_local k hk g.s).sub (hd.E_local k hk g.t)).mono
      (localSpace_mono (h.relevant hhit)) le_rfl
  · have hz : (fun ω => d.E k ω g.s - d.E k ω g.t) = fun _ => 0 := by
      funext ω
      exact sub_eq_zero.mpr (reads_diagonal (hd.E_support k hk ω) _ _ fun i hi =>
        by_contra fun hn => hhit ⟨i,hn,hi⟩)
    rw [hz]
    exact measurable_const

lemma Valid.value_local (h : g.Valid) (hd : Prepared d W T K Q) (hf : F.Local) :
    Measurable[localSpace field (g.span.sites b)] (g.value d F) := by
  unfold value
  refine (h.gap_local hd).add (Finset.measurable_sum _ fun J hJ => ?_)
  obtain ⟨hv,_,hi⟩ := Span.mem_shorter.mp hJ
  exact ((hf.measurable J hv g.s).sub (hf.measurable J hv g.t)).mono
    (localSpace_mono (hi.sites_subset b)) le_rfl

lemma delta_zero (hf : F.Local) (hJ : J.Valid b)
    (hz : ∀ k ∈ g.change, k ∉ J.cells) (ω : Sample) :
    g.delta F J ω = 0 := by
  refine sub_eq_zero.mpr (hf.reads J hJ ω _ _ fun i hi => ?_)
  by_contra hn
  exact hz _ (mem_change.mpr ⟨i,hn,rfl⟩) (Span.mem_cells.mpr (Span.mem_sites.mp hi).2)

end Key

end Mbl.Heisenberg.Rotation
