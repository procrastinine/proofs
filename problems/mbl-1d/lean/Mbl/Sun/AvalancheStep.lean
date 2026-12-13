module

public import Mbl.Sun.Branches
public import Mbl.Memory.Bounds

/-!
# Simultaneous prediction of all Boolean observables

One field draw enlarges the system by one spin. A Boolean observable
on the enlarged space restricts to two observables on the old space,
one for each value of the new spin. The increase in the best spectral
prediction error has a common bound for every such observable. Taking
a finite maximum of these increases keeps the bound measurable without
choosing eigenvectors measurably.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open Matrix MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Z U : Matrix ι ι ℂ} {E : ι → ℝ} {w r : ℝ}

def test (b : ι → Bool) : Matrix ι ι ℂ := realDiag (fun i => polarity (b i))

omit [Fintype ι] in
lemma test_hermitian (b : ι → Bool) : (test b).IsHermitian := realDiag_hermitian _

lemma test_square (b : ι → Bool) : test b * test b = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    rcases polarity_cases (b i) with h|h <;> simp [test, realDiag, h]
  · simp [test, realDiag, he]

lemma distance_constant (hH : H.IsHermitian) (hw : 0 < w) (c : Bool) :
    distance H (test (fun _ => c)) w = 0 := by
  refine le_antisymm ?_ (distance_nonneg hH _ hw)
  refine distance_le ⟨_, _, fun _ => polarity c, hH.eigenvectorUnitary.property,
    coords_spectral hH, ⟨fun _ => ?_, ?_⟩, ?_⟩
  · rcases polarity_cases c with h|h <;> simp [h]
  · intro x y
    rw [sub_self, abs_zero]
    positivity
  let V : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hu : V ∈ unitary (Matrix ι ι ℂ) := hH.eigenvectorUnitary.property
  have he : V * test (fun _ => c) = test (fun _ => c) * V := by
    ext i j
    simp only [test, realDiag, diagonal_mul, mul_diagonal, mul_comm]
  change Real.sqrt (hsSq (test (fun _ => c) - V * test (fun _ => c) * star V)) = 0
  rw [he, Matrix.mul_assoc, (Unitary.mem_iff.mp hu).2, mul_one, sub_self]
  simp [hsSq]

/-- Ties in the spectrum are harmless because the approximant is a
function of energy and so can be expressed in any spectral basis. -/
private lemma approximate (hH : H.IsHermitian) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (Z : Matrix ι ι ℂ) (hw : 0 < w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f, Regular w f ∧
      Real.sqrt (hsSq (Z - dress U (f ∘ E))) ≤ distance H Z w + ε := by
  obtain ⟨d,hd,hl⟩ := exists_lt_of_csInf_lt ⟨_,errors_zero hH Z hw⟩
    (show distance H Z w < distance H Z w + ε from lt_add_of_pos_right _ hε)
  obtain ⟨V,G,f,hV,hG,hf,rfl⟩ := hd
  refine ⟨f, hf, (hsTriangle _ (dress V (f ∘ G)) _).trans ?_⟩
  have hs := hf.stable hw hV hU hG hE
  rw [sub_self, show hsSq (0 : Matrix ι ι ℂ) = 0 by simp [hsSq], Real.sqrt_zero,
    mul_zero] at hs
  exact (add_le_add hl.le hs).trans_eq (add_zero _)

variable {D : Bool → Matrix ι ι ℂ} {K W : Matrix (ι × Bool) (ι × Bool) ℂ}

/-- The larger of the two errors before including the new spin. -/
def previous (D : Bool → Matrix ι ι ℂ) (b : ι × Bool → Bool) (r : ℝ) : ℝ :=
  max (distance (D false) (test (fun i => b (i,false))) r)
      (distance (D true) (test (fun i => b (i,true))) r)

/-- A single increment for all sign functions of all words, including
words that start at an arbitrary later spin. -/
def rise (D : Bool → Matrix ι ι ℂ) (K : Matrix (ι × Bool) (ι × Bool) ℂ)
    (r w : ℝ) :=
  ⨆ b : ι × Bool → Bool, max 0 (distance K (test b) w - previous D b r)

lemma rise_nonneg (D : Bool → Matrix ι ι ℂ) (K : Matrix (ι × Bool) (ι × Bool) ℂ)
    (r w : ℝ) : 0 ≤ rise D K r w :=
  (le_max_left _ _).trans (le_ciSup (Set.finite_range
    (fun b => max 0 (distance K (test b) w - previous D b r))).bddAbove (fun _ => true))

lemma distance_step (D : Bool → Matrix ι ι ℂ) (K : Matrix (ι × Bool) (ι × Bool) ℂ)
    (r w : ℝ) (b : ι × Bool → Bool) :
    distance K (test b) w ≤ previous D b r + rise D K r w := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact (le_max_right _ _).trans (le_ciSup (Set.finite_range
    (fun b => max 0 (distance K (test b) w - previous D b r))).bddAbove b)

lemma rise_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Bool → Ω → Matrix ι ι ℂ}
    {F : Ω → Matrix (ι × Bool) (ι × Bool) ℂ} (hm : ∀ s, StronglyMeasurable (A s))
    (ha : ∀ s x, (A s x).IsHermitian) (hm' : StronglyMeasurable F)
    (ha' : ∀ x, (F x).IsHermitian) (hr : 0 < r) (hw : 0 < w) :
    Measurable (fun x => rise (fun s => A s x) (F x) r w) := by
  refine Measurable.iSup fun b => measurable_const.sup
    ((distance_measurable hm' ha' (test b) hw).sub ?_)
  exact (distance_measurable (hm false) (ha false) _ hr).sup
    (distance_measurable (hm true) (ha true) _ hr)

variable [Nonempty ι]

lemma rise_le_one (hd : ∀ s, (D s).IsHermitian) (hk : K.IsHermitian)
    (hr : 0 < r) (hw : 0 < w) : rise D K r w ≤ 1 := by
  refine ciSup_le fun b => max_le zero_le_one ((sub_le_self _ ?_).trans
    (distance_mem hk (test_hermitian b) (test_square b) hw).2)
  exact le_max_of_le_left (distance_nonneg (hd false) _ hr)


omit [Nonempty ι] in
private lemma block_old {U : Bool → Matrix ι ι ℂ} {e : Bool → ι → ℝ}
    (b : ι × Bool → Bool) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ s, Real.sqrt (hsSq (test (fun i => b (i,s)) - dress (U s) (e s))) ≤ L) :
    Real.sqrt (hsSq (test b -
      dress (blockDiagonal U) (fun i => e i.2 i.1))) ≤ L := by
  have he : test b = blockDiagonal (fun s => test (fun i => b (i,s))) :=
    (block_diag (fun s i => polarity (b (i,s)))).symm
  rw [he, block_dress, ← blockDiagonal_sub, block_hsSq]
  refine Real.sqrt_le_iff.mpr ⟨hL, ?_⟩
  have h (s : Bool) := (Real.sqrt_le_iff.mp (hb s)).2
  simp only [Pi.sub_apply]
  linarith only [h true, h false]

/-- Fixing the two old Hamiltonians and the coupling, the same
one-field estimate bounds the increase for all the new labels. -/
private lemma rise_bound {U : Bool → Matrix ι ι ℂ} {e : Bool → ι → ℝ}
    (hd : ∀ s, (D s).IsHermitian) (hW : Reverses W)
    (hU : ∀ s, U s ∈ unitary (Matrix ι ι ℂ)) (he : ∀ s, coords (U s) (D s) = realDiag (e s))
    (hw : 0 < w) (hle : w ≤ r) (y : ℝ) :
    rise D (join D W y) r w ≤ Real.sqrt
      ((couple (block_hermitian hd) (block_unitary hU) (block_spectral he)
         (block_spin hU) hW).error w y) := by
  let P := couple (block_hermitian hd) (block_unitary hU) (block_spectral he) (block_spin hU) hW
  refine ciSup_le fun b => max_le (Real.sqrt_nonneg _) ?_
  rw [sub_le_iff_le_add]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hr := hw.trans_le hle
  choose f hf hl using fun s =>
    approximate (hd s) (hU s) (he s) (test (fun i => b (i,s))) hr hε
  let a : ι × Bool → ℝ := fun i => f i.2 (e i.2 i.1)
  have ha (i : ι × Bool) : |a i| ≤ 1 := (hf i.2).bound _
  have hsl (i j : ι × Bool) (h : P.σ i = P.σ j) :
      |a i - a j| ≤ 2 / w * |P.d i - P.d j| := by
    change polarity i.2 = polarity j.2 at h
    have hs : i.2 = j.2 := by
      cases hi : i.2 <;> cases hj : j.2 <;> try rfl
      all_goals norm_num [hi, hj, polarity] at h
    change |f i.2 (e i.2 i.1) - f j.2 (e j.2 j.1)| ≤ 2 / w * |e i.2 i.1 - e j.2 j.1|
    rw [hs]
    exact ((hf j.2).mono hw hle).lip _ _
  have hn : 0 ≤ previous D b r := le_max_of_le_left (distance_nonneg (hd false) _ hr)
  have hold : Real.sqrt (hsSq (test b - dress P.U a)) ≤ previous D b r + ε := by
    apply block_old (U := U) (e := fun s => f s ∘ e s) b (add_nonneg hn hε.le)
    intro s
    refine (hl s).trans (add_le_add_left ?_ _)
    cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine (distance_le (H := join D W y) (Z := test b) (w := w)
    ⟨_, _, _, P.basisAt_mem y, P.energyAt_eq y, P.next_regular hw ha y, rfl⟩).trans ?_
  refine (hsTriangle _ (dress P.U a) _).trans ?_
  rw [hsSq_symm (dress P.U _)]
  exact (add_le_add hold (Real.sqrt_le_sqrt (P.change hw ha hsl y))).trans_eq
    (by change previous D b r + ε + Real.sqrt (P.error w y) = Real.sqrt (P.error w y) + _ + _
        ring)

theorem rise_average {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ : ℝ}
    (hd : ∀ s, (D s).IsHermitian) (hW : Reverses W)
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hle : w ≤ r) :
    (∫ y, (rise D (join D W y) r w)^2 ∂ν) ≤ price ρ w W := by
  let U : Bool → Matrix ι ι ℂ := fun s => (hd s).eigenvectorUnitary
  have hU : ∀ s, U s ∈ unitary (Matrix ι ι ℂ) := fun s => (hd s).eigenvectorUnitary.property
  let P := couple (block_hermitian hd) (block_unitary hU)
    (block_spectral (fun s => coords_spectral (hd s))) (block_spin hU) hW
  obtain ⟨hi, hb⟩ := P.error_average hν hw
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hi (Filter.Eventually.of_forall fun y => ?_)).trans hb
  have h := rise_bound hd hW hU (fun s => coords_spectral (hd s)) hw hle y
  exact (pow_le_pow_left₀ (rise_nonneg _ _ _ _) h 2).trans_eq
    (Real.sq_sqrt (P.error_nonneg w y))

end Mbl.Sun.Avalanche
