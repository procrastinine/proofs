module

public import Quench.Matrices.Perron
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Following a positive eigenvalue through a connected family of matrices

A continuous real eigenvalue which has a positive eigenvector at one
point has one at every point, as long as the nonnegative matrices stay
irreducible. The proof only uses compactness of normalized eigenvectors.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Perron

open Matrix Set

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {a b : ℝ} {x : ι → ℝ}

/-- A predicate closed under steps of positive weight propagates everywhere. -/
def Linked (A : Matrix ι ι ℝ) : Prop :=
  ∀ P : ι → Prop, (∀ i j, P i → 0 < A i j → P j) → ∀ i, P i → ∀ j, P j

def PositiveAt (A : Matrix ι ι ℝ) (a : ℝ) : Prop :=
  ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = a • x

theorem Linked.strict (h : Linked A) (ha : ∀ i j, 0 ≤ A i j)
    (hp : ∀ i, 0 ≤ x i) (hx : x ≠ 0) (he : A *ᵥ x = a • x) (i : ι) : 0 < x i := by
  obtain hi | hi := (hp i).eq_or_lt
  · have step (j k : ι) (hj : x j = 0) (hk : 0 < A j k) : x k = 0 := by
      have hz : (A *ᵥ x) j = 0 := by rw [he, Pi.smul_apply, hj, smul_zero]
      by_contra hn
      exact (sum_pos' (s := univ) (fun l _ => mul_nonneg (ha j l) (hp l))
        ⟨k, mem_univ k, mul_pos hk (lt_of_le_of_ne (hp k) (Ne.symm hn))⟩).ne' hz
    exact (hx (funext (h (fun j => x j = 0) step i hi.symm))).elim
  exact hi

theorem Linked.simple [Nonempty ι] (h : Linked A) (ha : ∀ i j, 0 ≤ A i j)
    (hp : ∀ i, 0 < x i) (he : A *ᵥ x = a • x)
    {y : ι → ℝ} (hy : A *ᵥ y = a • y) : ∃ c : ℝ, y = c • x := by
  obtain ⟨i, _, hmin⟩ := exists_min_image univ (fun i => y i / x i) univ_nonempty
  let c := y i / x i
  have hc (j : ι) : c * x j ≤ y j := (le_div_iff₀ (hp j)).mp (hmin j (mem_univ j))
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hz := h.strict ha (x := y - c • x) (fun j => sub_nonneg.mpr (hc j)) hn
    (a := a) (by rw [mulVec_sub, mulVec_smul, he, hy, smul_sub, smul_comm c]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hz
  rw [show c * x i = y i from div_mul_cancel₀ _ (hp i).ne', sub_self] at hz
  exact lt_irrefl _ hz

theorem PositiveAt.bound (h : PositiveAt A a) (hb : ∀ i j, 0 ≤ B i j)
    (hd : ∀ i j, B i j ≤ A i j) (hx : x ≠ 0) (he : B *ᵥ x = b • x) : |b| ≤ a := by
  obtain ⟨u, hu, ha⟩ := h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |x i| / u i) ⟨j, mem_univ j⟩
  let c := |x i| / u i
  have hc : 0 < c := lt_of_lt_of_le (div_pos (abs_pos.mpr hj) (hu j)) (hi j (mem_univ j))
  have hcx : c * u i = |x i| := div_mul_cancel₀ _ (hu i).ne'
  apply le_of_mul_le_mul_right _ (hcx ▸ mul_pos hc (hu i) : 0 < |x i|)
  calc
    |b| * |x i| = |(B *ᵥ x) i| := by rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ k, |B i k * x k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, A i k * (c * u k) := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_nonneg (hb _ _)]
      exact mul_le_mul (hd _ _) ((div_le_iff₀ (hu k)).mp (hi k hk)) (abs_nonneg _) ((hb _ _).trans (hd _ _))
    _ = a * |x i| := by
      change (A *ᵥ (c • u)) i = _
      rw [mulVec_smul, ha, smul_comm c, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hcx]


section Compactness

variable {X K : Type*} [TopologicalSpace X] [RCLike K] [ProperSpace K]

/-- Existence of a nonzero eigenvector meeting closed homogeneous constraints
is a closed condition on the parameters, even at repeated eigenvalues. -/
theorem closed_eigenvectors {M : X → Matrix ι ι K} {e : X → K}
    (hm : ∀ i j, Continuous (fun p => M p i j)) (he : Continuous e)
    {P : (ι → K) → Prop} (hp : IsClosed {v | P v})
    (hs : ∀ v, P v → ∀ c : ℝ, 0 < c → P (c • v)) :
    IsClosed {p | ∃ v ≠ (0 : ι → K), P v ∧ M p *ᵥ v = e p • v} := by
  let S := Metric.sphere (0 : ι → K) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let v : X × S → ι → K := fun p => p.2.val
  have hv : Continuous v := continuous_subtype_val.comp continuous_snd
  have hc (i : ι) : Continuous (fun p : X × S => v p i) := (continuous_apply i).comp hv
  have hh : IsClosed {p : X × S | P (v p) ∧ M p.1 *ᵥ v p = e p.1 • v p} := by
    simp only [ofPred_and]
    refine IsClosed.inter (hp.preimage hv) ?_
    apply isClosed_eq <;> apply continuous_pi <;> intro i
    · exact continuous_finsetSum _ fun j _ => ((hm i j).comp continuous_fst).mul (hc j)
    exact (he.comp continuous_fst).mul (hc i)
  convert isClosedMap_fst_of_compactSpace _ hh using 1
  ext p
  constructor
  · rintro ⟨x,hx,hp',he'⟩
    let c := ‖x‖⁻¹
    have hxc : c • x ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (show 0 ≤ c from inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    refine ⟨(p,⟨_,hxc⟩),⟨hs x hp' c (inv_pos.mpr (norm_pos_iff.mpr hx)),?_⟩,rfl⟩
    change M p *ᵥ (c • x) = e p • c • x
    rw [mulVec_smul,he',smul_comm]
  rintro ⟨⟨q,y⟩,⟨h1,h2⟩,rfl⟩
  refine ⟨y.val,?_,h1,h2⟩
  intro hz
  have h := y.property
  rw [Metric.mem_sphere,hz,dist_self] at h
  exact zero_ne_one h
end Compactness

variable {X : Type*} [TopologicalSpace X] {M : X → Matrix ι ι ℝ} {e : X → ℝ}

/-- A positive eigenvector cannot acquire a zero coordinate in this family.
Conversely, if every eigenvector has one strict sign at a parameter, then
the same holds nearby. -/
theorem positive_branch [Nonempty ι] [PreconnectedSpace X]
    (hm : ∀ i j, Continuous (fun p => M p i j)) (he : Continuous e)
    (ha : ∀ p i j, 0 ≤ M p i j) (hl : ∀ p, Linked (M p))
    (hev : ∀ p, ∃ x ≠ (0 : ι → ℝ), M p *ᵥ x = e p • x)
    {p₀ : X} (h₀ : PositiveAt (M p₀) (e p₀)) (p : X) :
    PositiveAt (M p) (e p) := by
  have hclosed : IsClosed {p | PositiveAt (M p) (e p)} := by
    have hn : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    convert closed_eigenvectors hm he hn (fun _ h c hc i => mul_nonneg hc.le (h i)) using 1
    ext q
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨x, fun h0 => (hx i).ne' (congrFun h0 i), fun j => (hx j).le, h⟩
    rintro ⟨x,hx,hp,h⟩
    exact ⟨x,(hl q).strict (ha q) hp hx h,h⟩
  have hopen : IsOpen {p | PositiveAt (M p) (e p)} := by
    let P (x : ι → ℝ) := (∃ i, x i ≤ 0) ∧ ∃ j, 0 ≤ x j
    have hn : IsClosed {x | P x} := by
      simp only [P, ofPred_and, ofPred_exists]
      exact (isClosed_iUnion_of_finite fun i => isClosed_le (continuous_apply i) continuous_const).inter
        (isClosed_iUnion_of_finite fun j => isClosed_le continuous_const (continuous_apply j))
    have hs (x) (h : P x) (c : ℝ) (hc : 0 < c) : P (c • x) := by
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
      exact ⟨⟨i,mul_nonpos_of_nonneg_of_nonpos hc.le hi⟩,j,mul_nonneg hc.le hj⟩
    convert (closed_eigenvectors hm he hn hs).isOpen_compl using 1
    ext q
    constructor
    · rintro ⟨x,hx,h⟩ ⟨y,hy,⟨⟨i,hi⟩,⟨j,hj⟩⟩,he'⟩
      obtain ⟨c,rfl⟩ := (hl q).simple (ha q) hx h he'
      have h1 : c ≤ 0 := nonpos_of_mul_nonpos_left hi (hx i)
      have h2 : 0 ≤ c := nonneg_of_mul_nonneg_left hj (hx j)
      exact hy (by rw [le_antisymm h1 h2,zero_smul])
    intro hbad
    obtain ⟨x,hx,h⟩ := hev q
    have hn : ¬P x := fun hp => hbad ⟨x,hx,hp,h⟩
    by_cases hx' : ∀ i, 0 < x i
    · exact ⟨x,hx',h⟩
    push Not at hx'
    refine ⟨-x,fun i => neg_pos.mpr (lt_of_not_ge (fun hi => hn ⟨hx',i,hi⟩)),?_⟩
    rw [mulVec_neg,h,smul_neg]
  have hall := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨p₀,h₀⟩
  exact show p ∈ {p | PositiveAt (M p) (e p)} from hall.symm ▸ mem_univ p
end Quench.Perron
end
