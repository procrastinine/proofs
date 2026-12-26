import Kpz.ThermalPressure.KernelWeight
import Kpz.ThermalPressure.RowResolution
import Kpz.ThermalPressure.RowLinearTest

/-!
# The sine comparison from an approximation of the test

The comparison of the pair of rows with its fusion limit, tested against
the sine of the deviation, follows once the test vector can be
approximated by finite combinations of words of rows applied to local
vectors. Every such combination is in reach of the rate of the fusion
limit, with a bound that depends only on the length of the words, the
width of the row, the support of the local vectors and the total weight.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Sums
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site} {T : Fusion.AtomTable}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

namespace Rows
variable (X : FamilyRows hS D F hc g v)

/-- Finite combinations of words of rows and of their adjoints applied to local vectors, with
bounds on the lengths, the total weight, the support and the size of the vectors. -/
def WordSum (k : ℕ) (Wt : ℝ) (r : ℕ) (b : g.form.H) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℂ) (l l' : Fin N → List (RowIndex d × ℝ)) (x : Fin N → Loc (p^m)),
    b = ∑ j, a j • (X.along (l' j)).adjoint (X.along (l j) (g.form.embed (x j))) ∧
    ∑ j, ‖a j‖ ≤ Wt ∧ (∀ j, (l j).length + (l' j).length ≤ k) ∧
    (∀ j, Supported (x j) r) ∧ ∀ j, ‖x j‖ ≤ 1

lemma along_cons (a : RowIndex d × ℝ) (l : List (RowIndex d × ℝ)) (y : g.form.H) :
    X.along (a :: l) y = (X.cut a.1 a.2).T (X.along l y) := by
  rw [along,List.map_cons,List.prod_cons]; rfl

lemma pair_word (i : RowIndex d) (u : ℝ) (l l' : List (RowIndex d × ℝ)) (y : g.form.H)
    (hv : v ≠ 0) :
    (X.cut i u).T ((X.cut i u).T ((X.along l').adjoint (X.along l y))) =
      (X.along l').adjoint (X.along ((i,u) :: (i,u) :: l) y) := by
  have h₁ : Commute (X.cut i u).T (X.along l').adjoint := by
    have := star_commute (X.along_unitary hv l') (X.along_commute l' i u)
    exact this.symm
  rw [X.along_cons,X.along_cons]
  have e₁ := congrArg (fun U : g.form.H →L[ℂ] g.form.H => U (X.along l y)) h₁.eq
  have e₂ := congrArg (fun U : g.form.H →L[ℂ] g.form.H => U ((X.cut i u).T (X.along l y))) h₁.eq
  simp only [ContinuousLinearMap.mul_apply] at e₁ e₂
  rw [e₁,e₂]


lemma wordSize_mono {p m : ℕ} {G : ℝ} (hG : 0 ≤ G) (r : ℕ) {a a' b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a ≤ a') : wordSize p m G r a b ≤ wordSize p m G r a' b := by
  unfold wordSize
  gcongr

/-- Word sums, moved by a pair of equal rows, are in reach. -/
theorem sum_reach (hF : Canonical hS D F) (hv : v ≠ 0) (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) (u : ℝ)
      (k : ℕ) (Wt : ℝ) (r : ℕ) (b : g.form.H),
      Supported (spinDensity (cellSpin ((spin hS D).act v) m)) r → X.WordSum k Wt r b → 0 ≤ Wt →
      Reach Y i u ((X.cut i u).T ((X.cut i u).T b))
        (C * ((3 + k) * (i.2+1)) + (k + 2) * Real.log (ratioMax hS D hc) +
          Real.log (1 + wordSize p m (gateCost site) r 1
            ‖spinDensity (cellSpin ((spin hS D).act v) m)‖) + Real.log (1 + Wt)) := by
  obtain ⟨C,hC,hW⟩ := X.word_reach hF hv he
  refine ⟨C,hC,fun Y i u k Wt r b hq hb hWt => ?_⟩
  obtain ⟨N,a,l,l',x,rfl,ha,hl,hx,hx₁⟩ := hb
  have hR : 0 ≤ Real.log (ratioMax hS D hc) := Real.log_nonneg ratioMax_large
  have hG : 0 ≤ gateCost site := zero_le_one.trans (gateCost_large site)
  set K₀ := C * ((3 + k) * (i.2+1)) + (k + 2) * Real.log (ratioMax hS D hc) +
    Real.log (1 + wordSize p m (gateCost site) r 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖)
  have hterm (j : Fin N) : Reach Y i u ((X.along (l' j)).adjoint
      (X.along ((i,u) :: (i,u) :: l j) (g.form.embed (x j)))) K₀ := by
    refine (hW Y i u (x j) r (hx j) hq ((i,u) :: (i,u) :: l j) (l' j)).mono ?_
    have h₁ := hl j
    have hi : (0:ℝ) ≤ (i.2:ℝ) + 1 := by positivity
    have e₁ : ((1:ℝ) + ((i,u) :: (i,u) :: l j).length + (l' j).length) ≤ 3 + k := by
      simp only [List.length_cons]; push_cast
      have : ((l j).length:ℝ) + (l' j).length ≤ k := by exact_mod_cast h₁
      linarith
    have e₂ : (((i,u) :: (i,u) :: l j).length + (l' j).length : ℝ) ≤ k + 2 := by
      simp only [List.length_cons]; push_cast
      have : ((l j).length:ℝ) + (l' j).length ≤ k := by exact_mod_cast h₁
      linarith
    have e₃ : Real.log (1 + wordSize p m (gateCost site) r ‖x j‖
        ‖spinDensity (cellSpin ((spin hS D).act v) m)‖) ≤
        Real.log (1 + wordSize p m (gateCost site) r 1
          ‖spinDensity (cellSpin ((spin hS D).act v) m)‖) := by
      have h₂ := wordSize_mono (p:=p) (m:=m) hG r (norm_nonneg (x j))
        (norm_nonneg (spinDensity (cellSpin ((spin hS D).act v) m))) (hx₁ j)
      have h₃ : 0 ≤ wordSize p m (gateCost site) r ‖x j‖
          ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ := by
        unfold wordSize; positivity
      exact Real.log_le_log (by linarith) (by linarith)
    have e₄ := mul_le_mul_of_nonneg_right e₁ hi
    have e₅ := mul_le_mul_of_nonneg_right e₂ hR
    have e₆ := mul_le_mul_of_nonneg_left e₄ hC
    simp only [K₀]
    push_cast at e₆ e₅ ⊢
    linarith
  have hsum := Reach.sum Finset.univ
    (fun j => (X.along (l' j)).adjoint (X.along ((i,u) :: (i,u) :: l j) (g.form.embed (x j))))
    a (fun j _ => hterm j)
  have he' : (X.cut i u).T ((X.cut i u).T (∑ j, a j • (X.along (l' j)).adjoint
      (X.along (l j) (g.form.embed (x j))))) = ∑ j, a j • (X.along (l' j)).adjoint
      (X.along ((i,u) :: (i,u) :: l j) (g.form.embed (x j))) := by
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [X.pair_word i u _ _ _ hv]
  rw [he']
  refine hsum.mono ?_
  have : Real.log (1 + ∑ j, ‖a j‖) ≤ Real.log (1 + Wt) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith


end Rows

section Sine
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

namespace Rows
variable (X : FamilyRows hS D F hc g v)

/-- The weight of the vertical channel for the tilted fusion equation at the given flows. -/
abbrev tiltWeight (F : PhysicalFamily (square D hS (rank_bound site)) site) (T : Fusion.AtomTable)
    (hc : Periodic.width c + 1 ≤ m) : Fusion.Family d :=
  mixedWeight (tiltJet (ratios (still hc) F.rows) (Fusion.siteSource site T (fun _ _ => 0)) c c 0 0)

/-- The bound on the logarithm of the continued overlaps of a word sum. -/
def sumBound (Cs : ℝ) (M : ℝ) (k : ℕ) (rr : ℕ) (Wt : ℝ) : ℝ :=
  Cs * ((3 + k) * (3 * M + 1)) + (k + 2) * Real.log (ratioMax hS D hc) +
    Real.log (1 + wordSize p m (gateCost site) rr 1
      ‖spinDensity (cellSpin ((spin hS D).act v) m)‖) + Real.log (1 + Wt)

lemma inner_split {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a a' dd f : H}
    {η R : ℝ} (haa : ‖a - a'‖ ≤ η) (hdd : ‖dd‖ ≤ 1) (hf : ‖f‖ ≤ 1) (hη : 0 ≤ η)
    (hr : ‖⟪a',dd⟫_ℂ - ⟪a',f⟫_ℂ‖ ≤ R) : ‖⟪a,dd⟫_ℂ - ⟪a,f⟫_ℂ‖ ≤ 2*η + R := by
  have e₁ : ‖⟪a - a',dd⟫_ℂ‖ ≤ η := (norm_inner_le_norm _ _).trans
    ((mul_le_mul haa hdd (norm_nonneg _) hη).trans_eq (mul_one η))
  have e₂ : ‖⟪a - a',f⟫_ℂ‖ ≤ η := (norm_inner_le_norm _ _).trans
    ((mul_le_mul haa hf (norm_nonneg _) hη).trans_eq (mul_one η))
  have hsplit : ⟪a,dd⟫_ℂ - ⟪a,f⟫_ℂ =
      ⟪a - a',dd⟫_ℂ + (⟪a',dd⟫_ℂ - ⟪a',f⟫_ℂ) - ⟪a - a',f⟫_ℂ := by
    rw [inner_sub_left,inner_sub_left]; ring
  rw [hsplit]
  have e₃ := norm_sub_le (⟪a - a',dd⟫_ℂ + (⟪a',dd⟫_ℂ - ⟪a',f⟫_ℂ)) ⟪a - a',f⟫_ℂ
  have e₄ := norm_add_le ⟪a - a',dd⟫_ℂ (⟪a',dd⟫_ℂ - ⟪a',f⟫_ℂ)
  linarith

omit [NeZero d] in
lemma rowSupport_width {M : ℝ} (hM : 0 ≤ M) {i : RowIndex d} (hi : i ∈ rowSupport d M) :
    (i.2:ℝ) + 1 ≤ 3 * M + 1 := by
  have h₁ : i.2 < ⌊3 * M⌋₊ := Finset.mem_range.mp (Finset.mem_product.mp hi).2
  have h₂ : (i.2:ℝ) < ⌊3 * M⌋₊ := by exact_mod_cast h₁
  have h₃ : ((⌊3 * M⌋₊ : ℕ) : ℝ) ≤ 3 * M := Nat.floor_le (by linarith)
  linarith

lemma sumBound_nonneg {Cs M Wt : ℝ} {k rr : ℕ} (hCs : 0 ≤ Cs) (hM : 0 ≤ M) (hWt : 0 ≤ Wt) :
    0 ≤ sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M k rr Wt := by
  have hR : 0 ≤ Real.log (ratioMax hS D hc) := Real.log_nonneg ratioMax_large
  have h₁ : 0 ≤ Real.log (1 + wordSize p m (gateCost site) rr 1
      ‖spinDensity (cellSpin ((spin hS D).act v) m)‖) := by
    apply Real.log_nonneg
    have : 0 ≤ wordSize p m (gateCost site) rr 1
        ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ := by
      unfold wordSize gateCost; positivity
    linarith
  have h₂ : 0 ≤ Real.log (1 + Wt) := Real.log_nonneg (by linarith)
  unfold sumBound
  positivity

/-- The bound on the discrepancy at one row and one rapidity. -/
theorem point_bound (hF : Canonical hS D F) (hT : F.spectrum T) (hv : v ≠ 0)
    (he : ‖cellCharge hS D hc g v‖ = 1) {Cr δr Cs : ℝ}
    (hrate : ∀ (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) {x : ℝ}, x ≠ 0 →
      ∀ {a : g.form.H} {K : ℝ}, 0 ≤ K → Reach Y i x a K → ∀ t : ℝ, t < 1 → 1 - t ≤ δr / (1+K)^2 →
        ‖⟪a,Rows.double Y i (Profile.Cut.Jet.Strip.edge x (t/2))⟫_ℂ - ⟪a,X.fused i x⟫_ℂ‖ ≤
          Cr * (‖a‖+1) * (1+K)^2 * (1-t))
    (hsum : ∀ (Y : DoubleRows hS D (registers F) hc g v) (i : RowIndex d) (u : ℝ)
      (k : ℕ) (Wt : ℝ) (r : ℕ) (b : g.form.H),
      Supported (spinDensity (cellSpin ((spin hS D).act v) m)) r → X.WordSum k Wt r b → 0 ≤ Wt →
      Reach Y i u ((X.cut i u).T ((X.cut i u).T b))
        (Cs * ((3 + k) * (i.2+1)) + (k + 2) * Real.log (ratioMax hS D hc) +
          Real.log (1 + wordSize p m (gateCost site) r 1
            ‖spinDensity (cellSpin ((spin hS D).act v) m)‖) + Real.log (1 + Wt)))
    (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr) (Y : DoubleRows hS D (registers F) hc g v)
    (A : Model g.equilibrium (X.family hv).operators ρ)
    (Dt : Transform ρ (cellCharge hS D hc g v)) {ψ : Ω → NNReal} (hψ : Measurable ψ) (hψ₁ : ∀ w, ψ w ≤ 1)
    {M Tap η Wt : ℝ} {k rr : ℕ} (hM : 0 ≤ M) (hWt : 0 ≤ Wt) (hη : 0 ≤ η)
    (hq : Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr)
    (Z : Profile.Cut.Jet.Test Ω) {b b' : g.form.H}
    (hb : coeff Dt b =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)] fun w => ((ψ w : ℝ) : ℂ) * (Z.z w : ℂ))
    (hb₁ : ‖b‖ ≤ 1) (hb' : X.WordSum k Wt rr b') (hbb : ‖b - b'‖ ≤ η)
    (hT₀ : 1/2 < Tap) (hT₁ : Tap < 1)
    (hTδ : 1 - Tap ≤ δr / (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M k rr Wt)^2)
    {W : Fusion.Family d} {r : ℕ} (i : RowIndex d) (hi : i ∈ rowSupport d M) (x : ℝ) (hx : x ≠ 0) :
    |RowSum.discrepancy ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => ψ w)) Z
        (fun j => (RowFamily.extend A Dt j).F) (tiltWeight F T hc) W r Tap i x| ≤
      |RowSum.g W r i x| * (2*η + Cr * (2 + η) *
        (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M k rr Wt)^2 * (1 - Tap)) := by
  have hK0 := sumBound_nonneg (hS:=hS) (D:=D) (hc:=hc) (v:=v) (k:=k) (rr:=rr) hCs hM hWt
  have ha : coeff Dt ((X.cut i x).T ((X.cut i x).T b)) =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      fun w => ((ψ w : ℝ) : ℂ) * ((Z.z w : ℂ) * (RowFamily.extend A Dt i).F w x ^ 2) := by
    have h₁ := (RowFamily.extend A Dt i).coeff_apply ((X.family hv).operators (i,x) b) x
    have h₂ := (RowFamily.extend A Dt i).coeff_apply b x
    filter_upwards [h₁,h₂,hb] with w e₁ e₂ e₃
    change coeff Dt ((X.family hv).operators (i,x) ((X.family hv).operators (i,x) b)) w = _
    rw [e₁,e₂,e₃]
    ring
  have hP := vertical_weight (D:=F) hT hc W r i x
  rw [X.discrepancy_eq hv A Dt he Y hψ hψ₁ Z i x (by linarith) hT₁ ha hP,abs_mul]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) (abs_nonneg _)
  have hiso (y : g.form.H) : ‖(X.cut i x).T y‖ = ‖y‖ := (X.realizes i x).isometry y
  have haa : ‖(X.cut i x).T ((X.cut i x).T b) - (X.cut i x).T ((X.cut i x).T b')‖ ≤ η := by
    rw [← map_sub,← map_sub,hiso,hiso]; exact hbb
  have ha' : ‖(X.cut i x).T ((X.cut i x).T b')‖ ≤ 1 + η := by
    rw [hiso,hiso]
    have := norm_le_insert' b' b
    rw [norm_sub_rev] at this
    linarith
  have hdd : ‖Rows.double Y i (Profile.Cut.Jet.Strip.edge x (Tap/2))‖ ≤ 1 :=
    (Rows.double_norm Y i _).trans he.le
  have hf : ‖X.fused i x‖ ≤ 1 := (X.fused_norm i x).trans he.le
  have hreach := (hsum Y i x k Wt rr b' hq hb' hWt).mono (show _ ≤
      sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M k rr Wt by
    unfold sumBound
    have h₃ : ((3:ℝ) + k) * ((i.2:ℝ)+1) ≤ (3 + k) * (3 * M + 1) :=
      mul_le_mul_of_nonneg_left (rowSupport_width hM hi) (by positivity)
    have := mul_le_mul_of_nonneg_left h₃ hCs
    linarith)
  have hr := hrate Y i hx hK0 hreach Tap hT₁ hTδ
  refine inner_split haa hdd hf hη (hr.trans ?_)
  have : 0 ≤ 1 - Tap := by linarith
  have h₁ : ‖(X.cut i x).T ((X.cut i x).T b')‖ + 1 ≤ 2 + η := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hCr) (by positivity)) this

/-- The sine comparison follows once the test vector of every sine can be approximated by a
word sum. The error is the approximation error plus the rate of the fusion limit. The flow `e`
of the tested frequency need not be the flow of the Gibbs state. -/
theorem sine_of_approx (hF : Canonical hS D F) (hT : F.spectrum T) (hv : v ≠ 0)
    (he : ‖cellCharge hS D hc g v‖ = 1) {W : Fusion.Family d} {r : ℕ} {J : ℂ}
    (hw : WeightLaw (tiltWeight F T hc) W r J) :
    ∃ Cr δr Cs : ℝ, 0 < δr ∧ 0 ≤ Cr ∧ 0 ≤ Cs ∧ ∀ (Y : DoubleRows hS D (registers F) hc g v)
      (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {ψ : Ω → NNReal}, Measurable ψ →
      (∀ w, ψ w ≤ 1) → ∀ (C : Cutoff) {e : Flows} {M Tap δ η Wt : ℝ} {k rr : ℕ}, 0 ≤ M → 0 ≤ Wt → 0 ≤ η →
      Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr →
      (∀ t ∈ Set.Icc (0:ℝ) δ⁻¹, ∀ Z : Profile.Cut.Jet.Test Ω,
        (∀ w, Z.z w = Real.sin (t * RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site e
          (tiltWeight F T hc) W r C M w)) →
        ∃ b b' : g.form.H, coeff Dt b =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
          (fun w => ((ψ w : ℝ) : ℂ) * (Z.z w : ℂ)) ∧ ‖b‖ ≤ 1 ∧ X.WordSum k Wt rr b' ∧
            ‖b - b'‖ ≤ η) →
      1/2 < Tap → Tap < 1 →
      1 - Tap ≤ δr / (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M k rr Wt)^2 →
      RowSum.SineComparison ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => ψ w))
        (fun j => (RowFamily.extend A Dt j).F) site e (tiltWeight F T hc) W r C M Tap δ
        ((∑ i ∈ rowSupport d M, ∫ x, |RowSum.g W r i x * (1+|x|)|) *
          (2*η + Cr * (2 + η) * (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M k rr Wt)^2 *
            (1 - Tap))) := by
  obtain ⟨Cr,δr,hδr,hCr,hrate⟩ := X.pair_rate hF hT he
  obtain ⟨Cs,hCs,hsum⟩ := X.sum_reach hF hv he
  refine ⟨Cr,δr,Cs,hδr,hCr,hCs,?_⟩
  intro Y A Dt ψ hψ hψ₁ C e M Tap δ η Wt k rr hM hWt hη hq happ hT₀ hT₁ hTδ t ht Z hZ
  obtain ⟨b,b',hb,hb₁,hb',hbb⟩ := happ t ht Z hZ
  have hE : 0 ≤ 2*η + Cr * (2 + η) *
      (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M k rr Wt)^2 * (1 - Tap) := by
    have : 0 ≤ 1 - Tap := by linarith
    positivity
  unfold RowSum.sumTest
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hg : Integrable (fun x => |RowSum.g W r i x * (1+|x|)|) := (RowSum.main_linear hw i).abs
  rw [abs_mul,← integral_mul_const]
  have hc : |C.atScale M (Fusion.width i)| ≤ 1 := by
    have h₁ := C.range (Fusion.width i / M)
    change |C.c (Fusion.width i / M)| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [h₁.1],h₁.2⟩
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.mul_const _) ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  rw [Real.norm_eq_abs]
  refine (X.point_bound hF hT hv he hrate hsum hCs hCr Y A Dt hψ hψ₁ hM hWt hη hq Z hb hb₁ hb' hbb hT₀
    hT₁ hTδ i hi x hx).trans (mul_le_mul_of_nonneg_right ?_ hE)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 1 + |x| by positivity)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg x])

end Rows

end Sine

end Sums

end Kpz.ThermalPressure.Kernel
