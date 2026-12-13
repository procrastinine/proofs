module

public import Mbl.Heisenberg.Rotation.Success

/-!
# Avoiding failures throughout a prepared interval

There is one location for each pair of a starting cell and a length.
A location of length one may carry either a preliminary fault or a
denominator fault. The preliminary faults are excluded first. At all
longer scales it suffices to exclude failures conditional on success
at the strictly shorter subintervals.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals Mbl.Probability.Front MeasureTheory Real

variable {b : Grid} {d : Data b} {F : Corrections b} {I : Span}
  {W T K Q : ℝ} {q : ℕ} {ω : Sample} {A : Family b q}

namespace Grid

def full (b : Grid) : Span := ⟨1,b.n⟩

lemma full_valid (b : Grid) : b.full.Valid b :=
  ⟨le_rfl,by change (1:ℤ) ≤ b.n; exact_mod_cast b.npos,le_rfl⟩

lemma in_full (hI : I.Valid b) : I.Within b.full := ⟨hI.1,hI.2.2⟩

@[simp] lemma full_len (b : Grid) : b.full.len = b.n := by
  simp [full,Span.len]

abbrev Root (b : Grid) := ↥(Span.all b)

namespace Root

lemma valid (i : b.Root) : i.val.Valid b := Span.mem_all.mp i.property

def location (i : b.Root) := b.x + b.B * i.val.lo

def window (i : b.Root) : Set ℤ := ↑((i.val.expand b (3*R)).sites b)

def width (i : b.Root) := i.val.len

lemma location_mem (i : b.Root) : location i ∈ b.volume := by
  have h := valid i
  have hp : (0:ℤ) < b.B := by exact_mod_cast b.Bpos
  rw [location,b.mem_volume,right,Grid.length,Nat.cast_mul]
  exact ⟨lt_add_of_pos_right _ (mul_pos hp (by have := h.1; omega)),
    add_le_add_right (mul_le_mul_of_nonneg_left (h.2.1.trans h.2.2) hp.le) _⟩

lemma cell_location (i : b.Root) : b.cell (location i) = i.val.lo := by
  rw [b.same_cell,location]
  have hp : (0:ℤ) < b.B := by exact_mod_cast b.Bpos
  exact ⟨by linarith,le_rfl⟩

lemma width_pos (i : b.Root) : 1 ≤ width i := (Grid.Root.valid i).len_pos

lemma window_subset (i : b.Root) : window i ⊆ ↑b.volume :=
  fun _ hz => (Span.mem_sites.mp hz).1

lemma window_contains (i : b.Root) : ↑(i.val.sites b) ⊆ window i :=
  ((Grid.Root.valid i).within_expand (3*R)).sites_subset b

lemma window_around (i : b.Root) : ↑(b.around i.val.lo R) ⊆ window i := by
  intro z hz
  obtain ⟨hv,hl,hr⟩ := b.mem_around.mp hz
  have hc := b.mem_cells.mp (b.cell_mem hv)
  have h := (Grid.Root.valid i).2.1
  exact Span.mem_sites.mpr ⟨hv,by simp only [Span.expand]; omega⟩

lemma geometry (b : Grid) :
    Geometry (window (b := b)) location width ((3*R+1)*b.B) where
  positive := width_pos
  separated := by
    intro i j he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hl : i.val.lo = j.val.lo := by rw [← cell_location i,← cell_location j,h₁]
    have hi := (Grid.Root.valid i).2.1
    have hj := (valid j).2.1
    unfold width Span.len at h₂
    exact Subtype.ext (Span.ext hl (by omega))
  near := by
    intro i z hz
    obtain ⟨_,hl,hr⟩ := Span.mem_sites.mp hz
    simp only [Span.expand] at hl hr
    have hl' := (b.lt_cell_iff (i.val.lo-3*R-1) z).mp (by omega)
    have hr' := (b.cell_le_iff z (i.val.hi+3*R)).mp (by omega)
    have hw : (width i : ℤ) = i.val.hi-i.val.lo+1 :=
      Int.toNat_of_nonneg (by have := (Grid.Root.valid i).2.1; omega)
    have ha : (1:ℤ) ≤ width i := by exact_mod_cast width_pos i
    have h₁ : (3*R+1 : ℤ) ≤ (3*R+1 : ℤ)*width i :=
      le_mul_of_one_le_right (by positivity) ha
    have h₂ : i.val.hi+3*R-i.val.lo ≤ (3*R+1 : ℤ)*width i := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) R) (sub_nonneg.mpr ha)]
    rw [show (R:ℤ) = 20 from rfl] at h₁ h₂ hl' hr'
    unfold location
    push_cast
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℤ) b.B)]
    · linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℤ) b.B)]

lemma small_radius (hT : (b.B:ℝ) ≤ T) :
    8 * (2*((((3*R+1)*b.B : ℕ):ℝ))+1) ≤ exp (10*T) := by
  have hb : (1:ℝ) ≤ b.B := by exact_mod_cast b.Bpos
  have ht := hb.trans hT
  have he : 2*T ≤ exp T := by
    rw [show T = T/2+T/2 by ring,exp_add]
    nlinarith [Real.add_one_le_exp (T/2),sq_nonneg (T/2-1)]
  have hw : 2 ≤ exp T := by linarith
  have hpow := mul_le_mul he (pow_le_pow_left₀ (by norm_num) hw 9) (by positivity)
    (exp_pos _).le
  rw [← pow_succ',← exp_nat_mul] at hpow
  norm_num [R] at hpow ⊢
  linarith

end Root

end Grid

namespace Family

open Grid.Root

def event (A : Family b q) (d : Data b) (F : Corrections b) (K : ℝ) (i : b.Root) :
    Bool → Set Sample
  | false => A.prior d F K i.val ∩ A.failure d F K i.val
  | true => if i.val.len = 1 then d.fault i.val.lo else ∅

theorem specifications (hd : Prepared d W T K Q) (hf : F.Local)
    (hq : 3 ≤ q) (hT : (b.B:ℝ) ≤ T) (hK : T ≤ K) (hr : A.Regular d F K) :
    Specifications field disorder window width T b.B (fun _ => univ) (A.event d F K) := by
  have hB : (1:ℝ) ≤ b.B := by exact_mod_cast b.Bpos
  have hi (i : b.Root) : i.val.lo ∈ b.cells := b.mem_cells.mpr
    ⟨(Grid.Root.valid i).1,(Grid.Root.valid i).2.1.trans (Grid.Root.valid i).2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [card_univ,Fintype.card_bool,Nat.cast_ofNat]
    linarith [Real.add_one_le_exp (8*T)]
  · intro i j _
    cases j
    · exact (prior_measurable hd hf hq (Grid.Root.valid i)).inter (localSpace_mono (window_contains i) _
        (failure_measurable hd hf hq (Grid.Root.valid i)))
    · rw [event]
      split
      · exact localSpace_mono (window_around i) _ (hd.fault_local _ (hi i))
      · exact (localSpace field (window i)).measurableSet_empty
  · intro i j _
    cases j
    · exact Or.inr (failure_probability hd hf hq (Grid.Root.valid i) hT hK
        (prior_bound hd hf hq (Grid.Root.valid i) hr) (window_contains i))
    · rw [event]
      split
      next he =>
        refine Or.inl ⟨he,?_⟩
        intro V hv
        exact hd.fault_bound _ (hi i) V
          (localSpace_mono (Set.compl_subset_compl.mpr (window_around i)) _ hv)
      next =>
        refine Or.inr ?_
        intro V _
        rw [Set.empty_inter,measureReal_empty]
        exact mul_nonneg (exp_pos _).le measureReal_nonneg

lemma success_of_avoid
    (h : ω ∈ avoid (grouped (fun _ => univ) (A.event d F K)) univ) :
    Success A d F K b.full ω := by
  have hgood : d.clear b.full ω := by
    intro k hk _ _ hf
    have hi : (⟨k,k⟩ : Span).Valid b :=
      ⟨(b.mem_cells.mp hk).1,le_rfl,(b.mem_cells.mp hk).2⟩
    let i : b.Root := ⟨⟨k,k⟩,Span.mem_all.mpr hi⟩
    refine Set.mem_iInter₂.mp h i (mem_univ i) (Set.mem_iUnion₂.mpr ⟨true,mem_univ _,?_⟩)
    simpa [event,i,Span.len] using hf
  refine ⟨hgood,?_⟩
  intro J hJ
  induction J using WellFounded.induction (measure Span.len).wf with
  | h J ih =>
    intro hj hf
    let i : b.Root := ⟨J,Span.mem_all.mpr hJ⟩
    refine Set.mem_iInter₂.mp h i (mem_univ i)
      (Set.mem_iUnion₂.mpr ⟨false,mem_univ _,?_,hf⟩)
    refine ⟨hgood.mono hj,Set.mem_iInter₂.mpr fun L hL => ?_⟩
    obtain ⟨hv,hl,hw⟩ := Span.mem_shorter.mp hL
    exact ih L hl hv (hw.trans hj)

/-- Local success, with cost at most exp(−T) per spin, on any grid size. -/
theorem success (hd : Prepared d W T K Q) (hf : F.Local)
    (hq : 3 ≤ q) (hT : (b.B:ℝ) ≤ T) (hK : T ≤ K) (hr : A.Regular d F K) :
    ∃ G : Set Sample, MeasurableSet[localSpace field b.volume] G ∧
      exp (-(exp (-T)*b.length)) ≤ disorder.real G ∧
      ∀ ω ∈ G, Success A d F K b.full ω := by
  have hB : (1:ℝ) ≤ b.B := by exact_mod_cast b.Bpos
  have ht := hB.trans hT
  have hs := specifications hd hf hq hT hK hr
  let E := grouped (fun _ => univ) (A.event d F K)
  refine ⟨avoid E univ,?_,?_,fun _ h => success_of_avoid h⟩
  · exact univ.measurableSet_biInter fun i _ =>
      localSpace_mono (window_subset i) _ (hs.measurable i).compl
  · have hn : (univ.image (location (b := b))).card ≤ b.length := by
      rw [← b.length_volume]
      exact card_le_card (image_subset_iff.mpr fun i _ => location_mem i)
    have hb := (geometry b).success ht hB (small_radius hT) hs.measurable (hs.upper hB hT)
      field_le window_subset univ hn
    refine le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _)))) hb.prob
    rw [sq]
    exact mul_le_of_le_one_right (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith))

end Family

end Mbl.Heisenberg.Rotation
