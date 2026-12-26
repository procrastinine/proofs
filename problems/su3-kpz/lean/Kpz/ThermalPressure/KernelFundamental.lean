import Kpz.ThermalPressure.KernelWeak

/-!
# Pairs of rows at a fundamental site

On a fundamental physical spin the gate of a rectangle is a scalar multiple
of a linear function of the rapidity, whose coefficients are the generators
of the register. For a pair at conjugate rapidities, in the basis of the
positive root, this gives the unitary paired gate up to a phase. The phase
does not affect commutators, so the adjoint gap of the paired gate applies.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Site
variable (d : ℕ) [NeZero d]

/-- The fundamental spin, as a rectangle with one box. -/
def oneBox : RectangleModule (Fin d) d (0+1) (0+1) where
  X := fun i j => Matrix.single j i 1
  ξ := Pi.single 0 1
  herm := by
    apply Matrix.ext
    intro i j
    change (Matrix.single i j (1:ℂ))ᴴ = Matrix.single j i 1
    rw [Matrix.conjTranspose_single,star_one]
  bracket i j k l := by
    have h (a b k l : Fin d) : Matrix.single a b (1:ℂ) * Matrix.single k l 1 =
        if b = k then Matrix.single a l 1 else 0 := by
      split_ifs with hb
      · subst hb; rw [Matrix.single_mul_single_same,mul_one]
      · exact Matrix.single_mul_single_of_ne _ _ _ _ hb _
    change Matrix.single j i (1:ℂ) * Matrix.single l k 1 - Matrix.single l k 1 * Matrix.single j i 1 =
      (if i = l then Matrix.single j k 1 else 0) - (if k = j then Matrix.single l i 1 else 0)
    rw [h,h]
  unit := by simp
  hw := by
    refine ⟨fun i hi j => ?_,fun j hj i => ?_⟩
    · have h : i ≠ 0 := by rintro rfl; simp at hi
      rw [Matrix.single_mulVec]
      simp [h]
    · have h : j = 0 := Fin.ext (by simpa using hj)
      subst h
      rw [Matrix.single_mulVec]
      by_cases h : i = 0
      · subst h; simp [Pi.single]
      · simp [h]
  cyclic K hK hs v := by
    have h (j : Fin d) : (Pi.single j 1 : Fin d → ℂ) ∈ K := by
      have := hs 0 j _ hK
      rw [Matrix.single_mulVec] at this
      simpa [Pi.single] using this
    rw [pi_eq_sum_univ' v]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    convert h j using 1

variable {d}

lemma oneBox_action (M : Mat (Fin d)) : (oneBox d).action M = M := by
  change Scatter.contract M _ = M
  simp only [Scatter.contract,oneBox,Matrix.smul_single,smul_eq_mul,mul_one]
  exact (Matrix.matrix_eq_sum_single M).symm

lemma oneBox_coupling {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) :
    Sectors.coupling X (oneBox d).X = flatten X := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Sectors.coupling,flatten_apply]
  have h (k l : Fin d) : (auxHom ι (Fin d) (X k l) * siteHom ι (Fin d) (Matrix.single k l 1)) (x,i) (y,j) =
      X k l x y * Matrix.single k l (1:ℂ) i j := by
    rw [basic_pair]; rfl
  simp only [Matrix.sum_apply]
  change ∑ k, ∑ l, (auxHom ι (Fin d) (X k l) * siteHom ι (Fin d) (Matrix.single k l 1)) (x,i) (y,j) = _
  simp only [h,Matrix.single_apply,ite_and,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp),
    Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
  simp

end Site

section Formula
variable {n d a s b m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  (R : RectangleModule ι d a s) (B : RectangleModule κ d b m) (ha : a ≤ d) (hb : b ≤ d) (w : ℝ)

/-- The value of the shifted coupling of two spins in one channel. -/
def centreValue (j : Index R B) : ℝ :=
  (spectrum R B hS ha hb).x j + traceShift d a s b m - w

variable {R B w} {K : PairM ι κ} (hK : Sectors.coupling R.X B.X = K + (w:ℂ) • 1)
include hK

lemma centre_eigen (j : Index R B) :
    K * (spectrum R B hS ha hb).P j =
      (centreValue hS R B ha hb w j : ℂ) • (spectrum R B hS ha hb).P j := by
  have h := coupling_eq R B hS ha hb
  rw [hK] at h
  rw [eq_sub_of_add_eq h,sub_mul,add_mul,(spectrum R B hS ha hb).eig,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,centreValue]
  push_cast
  module

lemma centre_op : K =
    (spectrum R B hS ha hb).op (fun j => (centreValue hS R B ha hb w j : ℂ)) := by
  have h : K = K * ∑ j, (spectrum R B hS ha hb).P j := by
    rw [(spectrum R B hS ha hb).complete,Matrix.mul_one]
  rw [h,mul_sum]
  exact sum_congr rfl fun j _ => centre_eigen hS ha hb hK j

variable {r : ℝ} (hr : K * K = ((r:ℂ)^2) • 1)
include hr

lemma centre_square (j : Index R B) : centreValue hS R B ha hb w j ^ 2 = r ^ 2 := by
  have h₁ : K * K * (spectrum R B hS ha hb).P j =
      ((centreValue hS R B ha hb w j : ℂ)^2) • (spectrum R B hS ha hb).P j := by
    rw [Matrix.mul_assoc,centre_eigen hS ha hb hK,Matrix.mul_smul,centre_eigen hS ha hb hK,smul_smul,sq]
  rw [hr,Matrix.smul_mul,Matrix.one_mul] at h₁
  have h₂ := smul_left_injective ℂ ((spectrum R B hS ha hb).nonzero j) h₁
  exact_mod_cast h₂.symm

lemma centre_nonzero (hw : 1 ≤ r) {z : ℂ} (hz : z ∈ strip) (j : Index R B) :
    z + Complex.I * centreValue hS R B ha hb w j ≠ 0 := by
  intro h
  have hz' := abs_lt.mp (show |z.im| < 1/2 from hz)
  have h₁ : z.im + centreValue hS R B ha hb w j = 0 := by simpa using congrArg Complex.im h
  have h₂ := centre_square hS ha hb hK hr j
  nlinarith

lemma value_ratio {j k : Index R B}
    (hj : (spectrum R B hS ha hb).graph.Adj j k) (u : ℝ) :
    (chart R B hS ha hb).raw u j * (u + Complex.I * centreValue hS R B ha hb w k) =
      (chart R B hS ha hb).raw u k * (u + Complex.I * centreValue hS R B ha hb w j) := by
  have hr' (u : ℝ) := Channel.raw_ratio (matches_chart R B hS ha hb) u hj
  have hd : (((spectrum R B hS ha hb).x j : ℂ) - (spectrum R B hS ha hb).x k) =
      centreValue hS R B ha hb w j - centreValue hS R B ha hb w k := by
    simp only [centreValue]; push_cast; ring
  have hq : centreValue hS R B ha hb w j = centreValue hS R B ha hb w k ∨
      centreValue hS R B ha hb w j = -centreValue hS R B ha hb w k :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((centre_square hS ha hb hK hr j).trans
      (centre_square hS ha hb hK hr k).symm)
  rcases hq with hq|hq
  · have hp := phases R B hS ha hb
    have he : (fun u : ℝ => (chart R B hS ha hb).raw u j) =
        fun u : ℝ => (chart R B hS ha hb).raw u k := by
      refine Continuous.ext_on (dense_compl_singleton (0:ℝ)) (Channel.raw_continuous hp j)
        (Channel.raw_continuous hp k) fun u hu => ?_
      have h := hr' u
      rw [hd,hq,sub_self,mul_zero,sub_zero,add_zero] at h
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hu) h
    rw [hq,congrFun he u]
  · have h := hr' u
    rw [hd,hq] at h
    rw [hq]
    push_cast at h ⊢
    linear_combination h

/-- If the shifted coupling of two spins has a scalar square, then their gate is linear in the
rapidity, up to a scalar. -/
theorem linear_gate (hw : 1 ≤ r) {z : ℂ} (hz : z ∈ strip) : ∃ c : ℂ,
    spectralGate (spectrum R B hS ha hb) (chart R B hS ha hb) z = c • (z • 1 + Complex.I • K) := by
  let P := spectrum R B hS ha hb
  let C := chart R B hS ha hb
  have hp := phases R B hS ha hb
  have hc : IsPreconnected strip := strip_convex.isPreconnected
  have h₀ : ((0:ℝ):ℂ) ∈ strip := Kpz.Profile.Cut.strip_real 0
  have hd (j k : Index R B) : AnalyticOnNhd ℂ
      (fun z => rawComplex C z j * (z + Complex.I * centreValue hS R B ha hb w k)) strip := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) strip_open
    exact (((hp.regular (Or.inr (le_of_lt hw)) j).2.differentiableAt).fun_mul
      (by fun_prop)).differentiableWithinAt
  have hr' {j k : Index R B} (hj : P.graph.Adj j k) :
      rawComplex C z j * (z + Complex.I * centreValue hS R B ha hb w k) =
        rawComplex C z k * (z + Complex.I * centreValue hS R B ha hb w j) :=
    along_connected hc h₀ (hd j k) (hd k j) (fun u => value_ratio hS ha hb hK hr hj u) hz
  have hn := centre_nonzero hS ha hb hK hr hw hz
  have he := P.edge_const (z:=fun j => rawComplex C z j / (z + Complex.I * centreValue hS R B ha hb w j))
    (fun j k hj => (div_eq_div_iff (hn j) (hn k)).mpr (hr' hj))
  obtain ⟨j₀⟩ := P.nonempty
  refine ⟨rawComplex C z j₀ / (z + Complex.I * centreValue hS R B ha hb w j₀),?_⟩
  rw [centre_op hS ha hb hK,← P.op_const]
  change P.op _ = _
  simp only [PairSpectrum.op,smul_sum,smul_smul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change rawComplex C z j • P.P j =
    _ • (z • P.P j + (Complex.I * centreValue hS R B ha hb w j) • P.P j)
  rw [he j₀ j,← add_smul,smul_smul,div_mul_cancel₀ _ (hn j)]

end Formula

section Box
variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a ≤ d) (hs : 1 ≤ s) (hb : 0+1 ≤ d)

omit [Nonempty ι] [NeZero d] in
include ha in
lemma centred_square : flatten R.centered * flatten R.centered = ((halfWidth a s:ℂ)^2) • 1 := by
  rw [← map_mul,(R.centered_quadratic ha).square,map_smul,map_one]

include ha₀ hs in
/-- On a fundamental spin the row gate is linear in the rapidity, up to a scalar. -/
theorem box_gate {z : ℂ} (hz : z ∈ strip) : ∃ c : ℂ,
    spectralGate (spectrum R (oneBox d) hS ha hb) (chart R (oneBox d) hS ha hb) z =
      c • (z • 1 + Complex.I • flatten R.centered) := by
  refine linear_gate hS ha hb (w:=((s:ℝ)-a)/2) ?_ (centred_square R ha) (width_ge_one ha₀ hs) hz
  rw [oneBox_coupling,RectangleModule.centered,map_sub,map_smul,map_one]
  push_cast
  module

end Box

section Pairs
variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (hd : 0 < d-1) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1))

/-- The positive root as the square root of the exchange matrix. -/
lemma root_sqrt {z : ℂ} (hz : z ∈ strip) : ∃ ht : |(((2*z.im:ℝ):ℂ)).re| < 1,
    CFC.sqrt (R.exchangeMatrix (Nat.succ_pos _) (height_lt i) ht) = pairLeft R z :=
  ⟨by rw [Complex.ofReal_re]; exact twice_lt hz,by
    rw [pairLeft,pairRoot,R.stripMatrix_eq (Nat.succ_pos _) (height_lt i)]⟩

/-- The positive root turns the ordered product of a pair into the paired gate. -/
lemma root_similarity {z : ℂ} (hz : z ∈ strip) {L L' : Mat (ι × ι)} (hl : L = pairLeft R z)
    (hm : L * L' = 1) : auxHom (ι × ι) (Fin d) L * R.pairProduct z.re (2*z.im) *
      auxHom (ι × ι) (Fin d) L' = R.pairedGate z.re (2*z.im) := by
  obtain ⟨ht,h⟩ := root_sqrt R hz
  have hsim := R.pairedGate_similarity (Nat.succ_pos _) (height_lt i) ht z.re
  dsimp only at hsim
  rw [h,← hl] at hsim
  rw [hsim,Matrix.mul_assoc,← map_mul,hm,map_one,Matrix.mul_one]

/-- The positive root commutes with the total spin. -/
lemma root_commute {z : ℂ} (hz : z ∈ strip) :
    Commute (auxHom (ι × ι) (Fin d) (pairLeft R z)) R.totalSpin := by
  obtain ⟨ht,h⟩ := root_sqrt R hz
  rw [← h,← sqrt_lift (R.exchange_posDef (Nat.succ_pos _) (height_lt i) ht)]
  exact (R.exchange_commutes (Nat.succ_pos _) (height_lt i) ht).cfcₙ_nnreal NNReal.sqrt

lemma first_centred : gA ι (flatten R.centered) = flatten R.pairA :=
  (first_extend _).trans (extend_flatten _ _)

lemma second_centred : gB ι (flatten R.centered) = flatten R.pairB :=
  (second_extend _).trans (extend_flatten _ _)

/-- The unitary pair of rows in the basis of the positive root is the paired gate, up to a scalar. -/
theorem box_pair {z : ℂ} (hz : z ∈ strip) {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS (site:=(⟨0,hd⟩,0)) (oneBox d) R)
      (rectangleRow hS (site:=(⟨0,hd⟩,0)) (oneBox d) R) z (conj z) L L')
    (hl : L = pairLeft R z) : ∃ c : ℂ, M.site.R = c • R.pairedGate z.re (2*z.im) := by
  have ha₀ : 1 ≤ i.1.val+1 := Nat.succ_pos _
  have ha := height_lt i
  have hs : 1 ≤ i.2+1 := Nat.succ_pos _
  have hb : 0+1 ≤ d := by omega
  obtain ⟨c₁,h₁⟩ := box_gate hS R ha₀ ha.le hs hb hz
  obtain ⟨c₂,h₂⟩ := box_gate hS R ha₀ ha.le hs hb (conj_strip hz)
  have hu : upperPoint z.re (2*z.im) = z := by
    rw [upperPoint]
    apply Complex.ext <;> simp
  have hden : (pairDen (halfWidth (i.1.val+1) (i.2+1)) z.re (2*z.im) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pairDen_pos (width_ge_one ha₀ hs) (twice_lt hz).le z.re).ne'
  have ho : ordered (rowGateAt hS (site:=(⟨0,hd⟩,0)) (oneBox d) R)
      (rowGateAt hS (site:=(⟨0,hd⟩,0)) (oneBox d) R) z (conj z) =
      (c₁*c₂*pairDen (halfWidth (i.1.val+1) (i.2+1)) z.re (2*z.im)) • R.pairProduct z.re (2*z.im) := by
    change gA ι (spectralGate (spectrum R (oneBox d) hS ha.le hb) (chart R (oneBox d) hS ha.le hb) z) *
      gB ι (spectralGate (spectrum R (oneBox d) hS ha.le hb) (chart R (oneBox d) hS ha.le hb) (conj z)) = _
    rw [h₁,h₂,pairProduct,orderedGate,hu,map_smul,map_smul,map_add,map_add,map_smul,map_smul,map_smul,
      map_smul,map_one,map_one,first_centred,second_centred,smul_mul_smul_comm,smul_smul,mul_assoc (c₁*c₂),
      mul_inv_cancel₀ hden,mul_one]
  refine ⟨c₁*c₂*pairDen (halfWidth (i.1.val+1) (i.2+1)) z.re (2*z.im),?_⟩
  change auxHom (ι × ι) (Fin d) L * ordered (rowGateAt hS (site:=(⟨0,hd⟩,0)) (oneBox d) R)
      (rowGateAt hS (site:=(⟨0,hd⟩,0)) (oneBox d) R) z (conj z) * auxHom (ι × ι) (Fin d) L' = _
  rw [ho,Matrix.mul_smul,Matrix.smul_mul,root_similarity R hz hl M.left]

end Pairs

section Phase
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d] {N : ℕ}
  {Z Z' : Gate α d} {A : Fin N → Mat α} {U : ℝ}

omit [Nonempty α] [NeZero d] in
lemma sweep_smul (z : ℂ) (X : PairM α (Fin d)) (n : ℕ) : sweep (z • X) n = z^n • sweep X n := by
  have h (l : List (Fin n)) : (l.map (fun i => thA i (z • X))).prod =
      z^l.length • (l.map (fun i => thA i X)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,List.length_cons,map_smul,
        smul_mul_smul_comm,pow_succ']
  have hl : (lI n).length = n := by simp [lI]
  exact (h (lI n)).trans (by rw [hl]; rfl)

/-- A phase does not change the adjoint gap. -/
theorem gap_phase {z : ℂ} (h : Z.R = z • Z'.R) {m : ℕ} [NeZero m]
    (hg : HalfLine.AdjointGap (cellGate Z' m) A U) : HalfLine.AdjointGap (cellGate Z m) A U := by
  have hz : conj z * z = 1 := by
    have h₁ := Z.unit_left
    rw [h,conjTranspose_smul,smul_mul_smul_comm,Z'.unit_left] at h₁
    have h₂ := congrFun (congrFun h₁ (Classical.arbitrary _,0)) (Classical.arbitrary _,0)
    simpa using h₂
  have hm : (cellGate Z m).R = z^m • (cellGate Z' m).R := by
    change encodeRegister α d m (sweep Z.R m) = z^m • encodeRegister α d m (sweep Z'.R m)
    rw [h,sweep_smul,map_smul]
  intro F hF Q hQ
  have hd (X : Mat α) : HalfLine.defect (cellGate Z m) X = HalfLine.defect (cellGate Z' m) X := by
    unfold HalfLine.defect
    rw [hm,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have : star (z^m) * z^m = 1 := by
      rw [star_pow,← mul_pow]
      change (conj z * z)^m = 1
      rw [hz,one_pow]
    rw [this,one_smul]
  rw [hd]
  exact hg F hF Q hQ

end Phase

section
variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1))

lemma charge_span : Submodule.span ℂ (Set.range (HalfLine.spins R.chargeTensor)) =
    Submodule.span ℂ (Set.range fun a => siteL (unitScale (R.aux S hS (rank_bound i))) a +
      siteR (unitScale (R.aux S hS (rank_bound i))) a) := by
  rw [HalfLine.paired_span R hS (HalfLine.OddCell.row_lt i)]
  have he (a : Fin n) : siteL (unitScale (R.aux S hS (rank_bound i))) a +
      siteR (unitScale (R.aux S hS (rank_bound i))) a =
        (Real.sqrt 2:ℂ) • R.pairCharge (S.V.T a) := by
    have := double_charge hS R (Pi.single a 1)
    rw [LaxFamily.Rep.act_single,LaxFamily.Rep.act_single] at this
    exact this
  have hr : (Real.sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [he]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨a,rfl⟩
    have := Submodule.smul_mem _ (Real.sqrt 2:ℂ)⁻¹ (Submodule.subset_span
      (s:=Set.range fun a => (Real.sqrt 2:ℂ) • R.pairCharge (S.V.T a)) ⟨a,rfl⟩)
    dsimp only at this
    rwa [inv_smul_smul₀ hr] at this
  · rintro _ ⟨a,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

end

section Gap
variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (hd : 0 < d-1)
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  (R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)) {m : ℕ} [NeZero m]

/-- At a fundamental site, the pairs have an adjoint gap on every cell of odd length. -/
theorem box_gap (hm : Odd m) : PairGap hS (site:=(⟨0,hd⟩,0)) (oneBox d) R m := by
  obtain ⟨K,hK,h⟩ := HalfLine.OddCell.paired_gap R m hm
  refine ⟨K,hK,fun i z hz _ L L' M hl => ?_⟩
  obtain ⟨c,hc⟩ := box_pair hS hd (R i) hz M hl
  refine gap_phase (Z':=(R i).pairedAsGate (Nat.succ_pos _) (HalfLine.OddCell.row_lt i) (Nat.succ_pos _)
    z.re (2*z.im) (twice_lt hz).le) hc ((h i z.re (2*z.im) (twice_lt hz).le).change ?_)
  exact charge_span hS (R i)

end Gap

/-! ### The row data at a fundamental site -/

section Data
variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (hd : 0 < d-1) {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m)

/-- The registers, realized in exterior powers. -/
def register (i : RowIndex d) : RectangleModule (RectangleBasis (row_height i) (i.2+1)) d (i.1.val+1) (i.2+1) :=
  exteriorRectangle (row_height i) (i.2+1)

/-- The row family of every spin direction at a fundamental site, at finite temperature, with all
the estimates used for the cutoff. -/
theorem fundamental_rows (hm : Odd m)
    (g : GibbsLimit ((square (oneBox d) hS (rank_bound (⟨0,hd⟩,0))).cellEnergy hc) 1)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ (X : Rows hS (site:=(⟨0,hd⟩,0)) (oneBox d) register hc g v)
      (Y : RowIndex d → ℂ → g.form.H) (C : ℝ), (X.family hv).Paired Y ∧
      HalfLine.LeftRows g (X.family hv) Y C := by
  obtain ⟨X⟩ := rows_exist hS (site:=(⟨0,hd⟩,0)) (oneBox d) register hc g hv
  exact ⟨X,left_rows X hv (box_gap hS hd register hm)
    (pair_separation (S.V.act_herm v) (S.V.trace_act v))⟩

end Data

end Kpz.ThermalPressure.Kernel
