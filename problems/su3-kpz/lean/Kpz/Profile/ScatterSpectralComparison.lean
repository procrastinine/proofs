import Kpz.Profile.ScatterAllHeights
import Kpz.Profile.ScatterUniformCells
import Kpz.Profile.WaveSigned
import Kpz.Profile.WavePhysical
import Kpz.LaxFamily.Exists

/-!
# The finite scattering comparison in the physical joint spectrum

Each marked rectangle specifies a row of actual integer width, at
the scaled real rapidity. For two lists the complex spectral pairing
is compared with the expectation over independent invariant planes.
For a single list the comparison is with the second moment of its
plane charge. The power of the length is the same in both bounds.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Kpz.Profile
open Kpz.LaxFamily Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Scatter

variable {d n : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ}
    {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
    {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}

namespace Cut.JointRows

variable (J : JointRows hS q Q κ)

def listFactor {ι : Type} (a : ι → Fin (d-1)) (s : ι → RowLabel)
    (N : ℝ) (L : List ι) (p : ℝ × Ω) : ℂ :=
  (L.map (fun i => J.F p (a i,width N (s i)-1) (N*(s i).v))).prod

lemma listFactor_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → Fin (d-1)) (s : ι → RowLabel) {N : ℝ}
    (hw : ∀ i, 1 ≤ N * (s i).r) (L : List ι) :
    Diagonal J.spectrum
      (listRow S hS (a := Cell.height ∘ a) (fun i => (Cell.height_lt (a i)).le)
        (fun i => Cell.height_pos (a i)) s N L) (J.listFactor a s N L) := by
  refine Diagonal.list (f := fun i p => J.F p (a i,width N (s i)-1) (N*(s i).v)) ?_
  intro i _
  have hi : 1 ≤ width N (s i) := Nat.le_floor (by simpa using hw i)
  exact J.physical_index (j := (a i,width N (s i)-1)) (Cell.height_lt (a i)).le
    (Cell.height_pos (a i)) rfl (Nat.sub_add_cancel hi) _

/-- For m labels the error is at most a constant depending on the
number of colours times (1+m)¹⁴ B³² N⁻¹ᐟ⁶. The absolute rapidities
can be arbitrarily large. -/
def ProductBounds : Prop :=
  ∀ (m : ℕ) (a : Fin m → Fin (d-1)) (s : Fin m → RowLabel) (B N : ℝ),
    1 ≤ B → B ≤ N → (∀ i, (s i).r ≤ B) → (∀ i, 1 ≤ B * (s i).r) →
    (∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|) →
    let F := J.listFactor a s N
    let ν := planeLaws d (Cell.height ∘ a)
    let E := dimensionConstant (Fin d)*(1+(m:ℝ))^14*B^32*N^(-(1:ℝ)/6)
    (∀ L M : List (Fin m), (L ++ M).Nodup →
      ∃ T : (Fin m → Plane (Fin d)) → Fin m → Plane (Fin d),
        Reorders s (L ++ M) (M ++ L) T ∧
        Integrable (spectralPair (F L) (F M)) (brillouin ⊗ₘ κ) ∧
        ‖(∫ p, spectralPair (F L) (F M) p ∂brillouin ⊗ₘ κ)/(N:ℂ)^2 -
          classicalMixed ν s Q L M T‖ ≤ E) ∧
    (∀ L : List (Fin m), L.Nodup →
      Integrable (spectralPair (F L) (F L)) (brillouin ⊗ₘ κ) ∧
      ‖(∫ p, spectralPair (F L) (F L) p ∂brillouin ⊗ₘ κ)/(N:ℂ)^2 -
        ((∫ p, charge s Q L p^2 ∂Measure.pi ν : ℝ) : ℂ)‖ ≤ E)

theorem product_bounds [IsMarkovKernel κ] : J.ProductBounds := by
  intro m a s B N hB hN hu hw hg F ν E
  let ha : ∀ i, (Cell.height ∘ a) i ≤ d := fun i => (Cell.height_lt (a i)).le
  let ha₁ : ∀ i, 1 ≤ (Cell.height ∘ a) i := fun i => Cell.height_pos (a i)
  have hn := zero_lt_one.trans_le (hB.trans hN)
  have hw' : ∀ i, 1 ≤ N*(s i).r := fun i =>
    (hw i).trans (mul_le_mul_of_nonneg_right hN (s i).positive.le)
  have hd := J.listFactor_diagonal a s hw'
  have hb {L : List (Fin m)} (hL : L.Nodup) :=
    physical_boundary S hS ha ha₁ s N J.hermitian J.traceless hL
  have hq := J.spectrum.trace_square J.hermitian
  constructor
  · intro L M hl
    have hs : Separated s (L ++ M) := by
      refine List.Pairwise.imp (fun {i j} hij => ?_) hl
      intro he
      have hh := hg i j hij
      rw [he,sub_self,abs_zero,mul_zero] at hh
      exact (by norm_num : ¬ (1:ℝ) ≤ 0) hh
    obtain ⟨T,hT,_⟩ := permute_exists ν (planeLaws_invariant d (Cell.height ∘ a))
      List.perm_append_comm hs
    refine ⟨T,hT,(hb hl.of_append_left).pair_integrable (hd L)
      (hb hl.of_append_right) (hd M),?_⟩
    rw [full_cut_pairing S hS ha ha₁ s J.hermitian J.traceless hn hl (hd L) (hd M)]
    simpa only [E,Fintype.card_fin] using
      exterior_mixed ha hl hT hB hN hu hw hg J.hermitian J.traceless hq
  intro L hl
  refine ⟨(hb hl).pair_integrable (hd L) (hb hl) (hd L),?_⟩
  rw [full_cut_norm S hS ha ha₁ s J.hermitian J.traceless hl (hd L)]
  simpa only [E,Fintype.card_fin] using
    exterior_single ha hl hB hN hu hw hg J.hermitian J.traceless hq

end Cut.JointRows

/-- One physical spectrum works simultaneously for all lengths,
all lists, all scales and all allowed heights. -/
theorem exchange_finite_products (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (n : ℕ) (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
      (κ : Kernel ℝ Cut.PhaseCoordinates) (_ : IsMarkovKernel κ)
      (J : Cut.JointRows hS q (Cut.normalizedProbe q) κ),
      S.h = swapM ∧ J.Physical ∧ J.ProductBounds := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  obtain ⟨κ,hκ,J,hJ⟩ := Cut.exists_physical hS hP hH h0 ht
  exact ⟨_,S,hS,κ,hκ,J,hP,hJ,J.product_bounds⟩

end Kpz.Profile
