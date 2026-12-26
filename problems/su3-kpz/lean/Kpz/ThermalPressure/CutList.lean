import Kpz.ThermalPressure.CutWord

/-!
# Charges transported by a list of rows

A list of rows acts on the product of their registers. The charge of the
list is the sum of the charges of its rows, and at a cut of the chain it is
approximated by local observables. In the limit this gives a vector, which
satisfies a cocycle relation in the list.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent.Laurent
open Kpz.ThermalDefect
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {d : ℕ} [NeZero d] {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {η : Bond d} {β : ℝ} {G : GibbsLimit η β}

lemma gibbs_null {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbs H β 0 = 0 := by
  rw [gibbs,Matrix.mul_zero,trace_zero,zero_div]

lemma siteBox_zero {d : ℕ} [NeZero d] (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    siteBox κ n (0 : Loc d) = 0 := by
  have h : siteBox κ n ((0:ℂ) • (0 : Loc d)) = (0:ℂ) • siteBox κ n (0 : Loc d) := by
    unfold siteBox inBox
    rw [Submodule.coe_smul,toMat_smul,map_smul]
  rwa [zero_smul,zero_smul] at h

section Sweeps
variable {R S : Gate κ d} {U W : G.form.H →L[ℂ] G.form.H}
  {Z Z' : ∀ n : ℕ, Joint κ d (edges n+1)} {x x' : G.form.H}

/-- A sweep changes the second moment in the free state by at most a constant factor. -/
lemma turned_square (T : Train η S) (β : ℝ) (n : ℕ) (X : Joint κ d (edges n+1)) :
    (gibbs (free η κ (edges n)) β ((turnBy S.Ugᴴ X)ᴴ * turnBy S.Ugᴴ X)).re ≤
      comparison η β T.B * (comparison η β T.B *
        (gibbs (free η κ (edges n)) β (Xᴴ * X)).re) := by
  have hu := S.Ug_unitary (r := edges n+1)
  have hm : (turnBy S.Ugᴴ X)ᴴ * turnBy S.Ugᴴ X = S.Ugᴴ * (Xᴴ * X) * S.Ug := by
    simp only [turnBy,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S.Ug S.Ugᴴ,hu.2,Matrix.one_mul]
  have h₁ := T.local_term (edges n) false
  have h₂ := T.local_term (edges n) true
  have h₃ : (gibbs (free η κ (edges n)) β ((turnBy S.Ugᴴ X)ᴴ * turnBy S.Ugᴴ X)).re ≤
      comparison η β T.B * (gibbs (free η κ (edges n) + T.C (edges n) false) β
        ((turnBy S.Ugᴴ X)ᴴ * turnBy S.Ugᴴ X)).re := by
    refine (Auxiliary.second_moment _ _ β _ (h₁.hermitian η) (free_herm η)).trans ?_
    have hp := gibbs_nonneg _ (turnBy S.Ugᴴ X) β (h₁.hermitian η)
    unfold comparison
    gcongr
    · exact h₁.relative_inv _ _
    · exact h₁.relative_norm _ _
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (comparison_nonneg η β T.B))
  rw [hm,slide_gibbs β _ hu.1 hu.2 (T.slide (edges n))]
  exact h₂.compare η β X

/-- A sweep that moves local vectors by `W` moves every carried vector by `W`. -/
theorem Carried.sweep (T : Train η S) (hs : Moves G S W) (h : Carried G Z x) :
    Carried G (fun n => turnBy S.Ugᴴ (Z n)) (W x) := by
  obtain ⟨v,hv,hv'⟩ := h
  refine Carried.of_dense fun ε hε => ?_
  let K := comparison η β T.B
  have hK : 0 ≤ K := comparison_nonneg η β T.B
  let δ := min (ε/(4*(K*K+1))) (ε/(2*(‖W‖+1)))
  have hW : 0 ≤ ‖W‖ := norm_nonneg _
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨m,hm,hm'⟩ := ((hv δ hδ).and (Metric.tendsto_nhds.mp hv' δ hδ)).exists
  obtain ⟨w,hw,hw'⟩ := hs (v m)
  obtain ⟨l,hl,hl'⟩ := ((hw (ε/4) (by positivity)).and
    (Metric.tendsto_nhds.mp hw' (ε/2) (by positivity))).exists
  refine ⟨w l,?_,?_⟩
  · rw [dist_eq_norm] at hm' hl'
    have h₁ : ‖W (G.form.embed (v m)) - W x‖ ≤ ε/2 := by
      rw [← map_sub]
      refine (W.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        (hm'.le.trans (min_le_right _ _)) hW).trans ?_)
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (G.form.embed (w l)) (W (G.form.embed (v m)))
      (W x)
    linarith
  filter_upwards [hm,hl] with n hn hn'
  have he : turnBy S.Ugᴴ (Z n) - siteBox κ n (w l) =
      turnBy S.Ugᴴ (Z n - siteBox κ n (v m)) + (fullSweep S (v m) n - siteBox κ n (w l)) := by
    have ht : turnBy S.Ugᴴ (siteBox κ n (v m)) = fullSweep S (v m) n := by
      rw [turnBy,conjTranspose_conjTranspose,fullSweep]
    rw [← ht,turnBy,turnBy,turnBy,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  refine (gibbs_two (free_herm η) β _ _).trans ?_
  have h₁ := turned_square T β n (Z n - siteBox κ n (v m))
  have h₂ : K*(K*(gibbs (free η κ (edges n)) β
      ((Z n - siteBox κ n (v m))ᴴ * (Z n - siteBox κ n (v m)))).re) ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hn.trans (min_le_left _ _)) hK) hK).trans ?_
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hK hK]
  have h₃ := h₁.trans h₂
  linarith

theorem Carried.add (h : Carried G Z x) (h' : Carried G Z' x') :
    Carried G (fun n => Z n + Z' n) (x + x') := by
  obtain ⟨v,hv,hx⟩ := h
  obtain ⟨w,hw,hy⟩ := h'
  refine ⟨fun k => v k + w k,fun ε hε => ?_,?_⟩
  · filter_upwards [hv (ε/4) (by positivity),hw (ε/4) (by positivity)] with k h₁ h₂
    filter_upwards [h₁,h₂] with n h₃ h₄
    have he : Z n + Z' n - siteBox κ n (v k + w k) =
        (Z n - siteBox κ n (v k)) + (Z' n - siteBox κ n (w k)) := by
      unfold siteBox inBox
      rw [Submodule.coe_add,toMat_add,map_add]
      abel
    rw [he]
    refine (gibbs_two (free_herm η) β _ _).trans ?_
    linarith
  · simpa only [map_add] using hx.add hy

omit [Nonempty κ] in
theorem Carried.smul (h : Carried G Z x) (z : ℂ) :
    Carried G (fun n => z • Z n) (z • x) := by
  obtain ⟨v,hv,hx⟩ := h
  refine ⟨fun k => z • v k,fun ε hε => ?_,?_⟩
  · filter_upwards [hv (ε/(‖z‖^2+1)) (by positivity)] with k h₁
    filter_upwards [h₁] with n h₃
    have he : z • Z n - siteBox κ n (z • v k) = z • (Z n - siteBox κ n (v k)) := by
      unfold siteBox inBox
      rw [Submodule.coe_smul,toMat_smul,map_smul,smul_sub]
    have hs : star z * z = ((‖z‖^2:ℝ):ℂ) := by
      rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [he,conjTranspose_smul,smul_mul_smul_comm,hs,gibbs_smul,Complex.re_ofReal_mul]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  · simpa only [map_smul] using hx.const_smul z

theorem Moves.times (T : Train η S) (h : Apart R.R S.R) (hr : Moves G R U) (hs : Moves G S W) :
    Moves G (times R S) (W ∘L U) := by
  intro a
  have h₁ := (hr a).sweep T hs
  change Carried G _ (W (U (G.form.embed a)))
  convert h₁ using 1
  funext n
  rw [fullSweep,times_sweep h,turnBy,conjTranspose_conjTranspose,fullSweep,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Sweeps

section Tail
variable {R S : Gate κ d} {r : ℕ}

omit [NeZero d] [Nonempty κ] in
/-- The part of a sweep to the right of the cut commutes with what the first gate does on the
left of it. -/
lemma full_turn (h : Apart R.R S.R) {q : Mat κ} (hq : Commute (auxHom κ (Fin d) q) S.R)
    {k : ℕ} (hk : k ≤ r) :
    turnBy (S.Uk (r := r) k)ᴴ ((R.Uk k)ᴴ * auxHom κ _ q * R.Uk k) =
      turnBy S.Ugᴴ ((R.Uk k)ᴴ * auxHom κ _ q * R.Uk k) := by
  have hc : ∀ l, k ≤ l → l ≤ r → turnBy (S.Uk (r := r) k)ᴴ ((R.Uk k)ᴴ * auxHom κ _ q * R.Uk k) =
      turnBy (S.Uk (r := r) l)ᴴ ((R.Uk k)ᴴ * auxHom κ _ q * R.Uk k) := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ l hl ih =>
      intro hr
      rw [ih (by omega),S.Uk_succ (show l < r by omega)]
      have h₁ : Commute (S.Rg (r := r) ⟨l,by omega⟩) (R.Uk k) :=
        (head_commute (r := r) h ⟨l,by omega⟩ hl).symm
      have h₂ : Commute (S.Rg (r := r) ⟨l,by omega⟩) (auxHom κ _ q) := by
        have := (hq.map (thA (⟨l,by omega⟩ : Fin r))).symm
        rwa [thA_aux] at this
      have h₃ : Commute (S.Rg (r := r) ⟨l,by omega⟩) (R.Uk k)ᴴ := by
        have h₄ : S.Rg (r := r) ⟨l,by omega⟩ * R.Uk k = R.Uk k * S.Rg ⟨l,by omega⟩ := h₁
        have hu := R.Uk_unitary (r := r) k
        change _ * _ = _ * _
        calc _ = (R.Uk k)ᴴ * (R.Uk k * S.Rg ⟨l,by omega⟩) * (R.Uk k)ᴴ := by
              rw [← Matrix.mul_assoc,hu.1,Matrix.one_mul]
          _ = _ := by rw [← h₄,Matrix.mul_assoc,Matrix.mul_assoc,hu.2,Matrix.mul_one]
      rw [turnBy,turnBy,conjTranspose_conjTranspose,conjTranspose_conjTranspose]
      exact (peel (S.Rg_unitary _).1 ((h₃.mul_right h₂).mul_right h₁) _).symm
  rw [hc r hk le_rfl,Gate.Uk_eq_Ug]

end Tail

section Words
variable {ι : Type} [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)]

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
/-- Matrices that commute with everything in one of the registers. -/
def Spectates (f : ∀ i, Emb (I i) κ) (i : ι) (X : Term κ d) : Prop :=
  (∀ Z : Term (I i) d, Apart X (extendStar (Fin d) (f i) Z)) ∧
    ∀ q : Mat (I i), Commute (auxHom κ (Fin d) (f i q)) X

namespace Spectates
variable {f : ∀ i, Emb (I i) κ} {i j : ι} {X Y : Term κ d}

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma one : Spectates f i (1 : Term κ d) :=
  ⟨fun _ => Apart.one.symm,fun _ => Commute.one_right _⟩

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma zero : Spectates f i (0 : Term κ d) :=
  ⟨fun _ => Apart.zero.symm,fun _ => Commute.zero_right _⟩

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma mul (h : Spectates f i X) (g : Spectates f i Y) : Spectates f i (X*Y) :=
  ⟨fun Z => ((h.1 Z).symm.mul (g.1 Z).symm).symm,fun q => (h.2 q).mul_right (g.2 q)⟩

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma add (h : Spectates f i X) (g : Spectates f i Y) : Spectates f i (X+Y) :=
  ⟨fun Z => ((h.1 Z).symm.add (g.1 Z).symm).symm,fun q => (h.2 q).add_right (g.2 q)⟩

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma star (h : Spectates f i X) : Spectates f i Xᴴ := by
  refine ⟨fun Z => ?_,fun q => ?_⟩
  · have h₁ := (h.1 Zᴴ).star
    rwa [star_adj,conjTranspose_conjTranspose] at h₁
  · have h₁ := congrArg conjTranspose (h.2 qᴴ).eq
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom] at h₁
    have h₂ : (f i qᴴ)ᴴ = f i q := by
      have := map_star (f i) qᴴ
      rw [star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_conjTranspose] at this
      exact this.symm
    rw [h₂] at h₁
    exact h₁.symm

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma of_commute (h : ∀ a b, Commute (f i a) (f j b)) (X : Term (I j) d) :
    Spectates f i (extendStar (Fin d) (f j) X) := by
  refine ⟨fun Z => (Apart.of_commute (f i) (f j) h Z X).symm,fun q => ?_⟩
  refine kron_induction (α := I j) (β := Fin d) (extendStar (Fin d) (f j)).toAlgHom
    (fun A => Commute _ A) (Commute.zero_right _) (fun x y hx hy => hx.add_right hy)
    (fun c x hx => hx.smul_right c) (fun M E => ?_) X
  change Commute _ (extendStar (Fin d) (f j) (auxHom _ (Fin d) M) *
    extendStar (Fin d) (f j) (siteHom _ (Fin d) E))
  rw [extendStar_aux,extendStar_site]
  exact ((h q M).map (auxHom κ (Fin d))).mul_right (aux_site_comm _ _)

end Spectates

variable (f : ∀ i, Emb (I i) κ) (g : ∀ i, Gate (I i) d)

/-- The gate without any row. -/
def idle (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) : Gate κ d where
  R := 1
  unit_left := by rw [conjTranspose_one,Matrix.mul_one]
  unit_right := by rw [conjTranspose_one,Matrix.mul_one]

/-- The gate of a list of rows on their common register. -/
def wordGate : List ι → Gate κ d
  | [] => idle κ d
  | i :: L => times (liftGate (f i) (g i)) (wordGate L)

/-- The charge of a list of rows. -/
def wordCharge (Q : ∀ i, Mat (I i)) (L : List ι) : Mat κ := (L.map fun i => f i (Q i)).sum

variable {f g}

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma word_spectates (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) {i : ι} {L : List ι}
    (hi : i ∉ L) : Spectates f i (wordGate f g L).R := by
  induction L with
  | nil => exact Spectates.one
  | cons j L ih =>
    rw [List.mem_cons,not_or] at hi
    exact (Spectates.of_commute (hf i j hi.1) _).mul (ih hi.2)

omit [NeZero d] [Nonempty κ] [DecidableEq ι] [∀ i, Nonempty (I i)] in
lemma word_apart (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) {i : ι} {L : List ι}
    (hi : i ∉ L) : Apart (liftGate (f i) (g i)).R (wordGate f g L).R :=
  ((word_spectates hf hi).1 (g i).R).symm

omit [DecidableEq ι] [∀ i, Nonempty (I i)] in
/-- **The train of a list of rows.** The end terms add up. -/
theorem word_train (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (T : ∀ i, Train η (g i)) (hT : ∀ i, (T i).FixedEnds) {L : List ι} (hl : L.Nodup) :
    ∃ W : Train η (wordGate f g L), W.B = (L.map fun i => (T i).B).sum ∧
      ∃ X : Bool → Term κ d, (∀ n b, W.C n b = thA (endSite b n) (X b)) ∧
        ∀ i ∉ L, ∀ b, Spectates f i (X b) := by
  induction L with
  | nil =>
    refine ⟨⟨fun _ _ => 0,0,fun _ _ => ⟨zero_onSite _,conjTranspose_zero,le_of_eq norm_zero⟩,
      fun n => ?_⟩,rfl,fun _ => 0,fun n b => (map_zero _).symm,fun _ _ _ => Spectates.zero⟩
    have hu : (wordGate f g []).Ug (r := n+1) = 1 := by
      change ((lI (n+1)).map fun j => thA j (1 : Term κ d)).prod = 1
      simp only [map_one,List.map_const',List.prod_replicate,one_pow]
    rw [hu]
    exact SemiconjBy.one_left _
  | cons i L ih =>
    obtain ⟨W,hW,Y,hY,hs⟩ := ih hl.of_cons
    have hi : i ∉ L := (List.nodup_cons.mp hl).1
    obtain ⟨X,hX⟩ := (hT i).lift (f i)
    obtain ⟨X₀,hX₀⟩ := hT i
    let X' : Bool → Term κ d := fun b => extendStar (Fin d) (f i) (X₀ b)
    have hX' (n b) : ((T i).lift (f i)).C n b = thA (endSite b n) (X' b) := by
      change extendStar _ (f i) ((T i).C n b) = _
      rw [hX₀]
      exact Profile.Cut.extend_thA (f i).toAlgHom _ _
    have h₀ := word_spectates (g := g) hf hi
    refine ⟨timesTrain ((T i).lift (f i)) W hX' hY (word_apart hf hi) (h₀.1 _).symm
      ((hs i hi true).1 _),?_,joinedEnds (liftGate (f i) (g i)) (wordGate f g L) X' Y,
      fun _ _ => rfl,?_⟩
    · change (T i).B + W.B = _
      rw [hW,List.map_cons,List.sum_cons]
    · intro j hj b
      rw [List.mem_cons,not_or] at hj
      have h₁ (Z : Term (I i) d) : Spectates f j (extendStar (Fin d) (f i) Z) :=
        Spectates.of_commute (hf j i hj.1) Z
      have h₂ := word_spectates (g := g) hf hj.2
      cases b
      · exact (hs j hj.2 false).add ((h₂.star.mul (h₁ _)).mul h₂)
      · exact (h₁ _).add (((h₁ _).mul (hs j hj.2 true)).mul (h₁ _).star)

/-- The operator by which a list of rows moves local vectors. -/
def wordMove {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ι → H →L[ℂ] H) : List ι → H →L[ℂ] H
  | [] => ContinuousLinearMap.id ℂ _
  | i :: L => wordMove V L ∘L V i

/-- The vector transported by a list of rows. -/
def wordSpin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : ι → H →L[ℂ] H) (x : ι → H) : List ι → H
  | [] => 0
  | i :: L => wordMove V L (x i) + wordSpin V x L

variable {V : ι → G.form.H →L[ℂ] G.form.H} {x : ι → G.form.H} {Q : ∀ i, Mat (I i)}

omit [DecidableEq ι] in
lemma lift_moves {i : ι} (h : Moves G (g i) (V i)) : Moves G (liftGate (f i) (g i)) (V i) := by
  intro a
  obtain ⟨v,hv,hv'⟩ := h a
  refine ⟨v,?_,hv'⟩
  have h₁ := hv.embed (fun n => extendStar (Cfg d (edges n+1)) (f i))
    (fun _ X => extendStar_site (f i) X)
  convert h₁ using 1
  funext n
  rw [fullSweep,fullSweep,lift_full,map_mul,map_mul,star_adj]
  congr 2
  exact (extendStar_site (f i) _).symm

omit [Nonempty κ] in
lemma idle_moves : Moves G (idle κ d) (ContinuousLinearMap.id ℂ _) := by
  intro a
  have hu (n : ℕ) : (idle κ d).Ug (r := edges n+1) = 1 := by
    change ((lI _).map fun j => thA j (1 : Term κ d)).prod = 1
    simp only [map_one,List.map_const',List.prod_replicate,one_pow]
  refine ⟨fun _ => a,fun ε hε => Eventually.of_forall fun m => Eventually.of_forall fun n => ?_,
    tendsto_const_nhds⟩
  rw [fullSweep,hu,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,sub_self,Matrix.mul_zero,
    gibbs_null]
  exact hε.le

omit [DecidableEq ι] in
theorem word_moves (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (T : ∀ i, Train η (g i)) (hT : ∀ i, (T i).FixedEnds) (hV : ∀ i, Moves G (g i) (V i))
    {L : List ι} (hl : L.Nodup) : Moves G (wordGate f g L) (wordMove V L) := by
  induction L with
  | nil => exact idle_moves
  | cons i L ih =>
    obtain ⟨W,_⟩ := word_train hf T hT hl.of_cons
    exact Moves.times W (word_apart hf (List.nodup_cons.mp hl).1) (lift_moves (hV i))
      (ih hl.of_cons)

omit [DecidableEq ι] in
/-- **The vector transported by a list of rows.** At a cut the charge of the list is
approximated by local observables, which converge to this vector. -/
theorem word_carried (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (T : ∀ i, Train η (g i)) (hT : ∀ i, (T i).FixedEnds) (hV : ∀ i, Moves G (g i) (V i))
    (hx : ∀ i, Carried G (fullRegister (g i) (Q i)) (x i)) {L : List ι} (hl : L.Nodup) :
    Carried G (fullRegister (wordGate f g L) (wordCharge f Q L)) (wordSpin V x L) := by
  induction L with
  | nil =>
    have hz : Tendsto (fun _ : ℕ => G.form.embed (0 : Loc d)) atTop (𝓝 0) := by
      rw [map_zero]
      exact tendsto_const_nhds
    refine ⟨fun _ => 0,fun ε hε => Eventually.of_forall fun m => Eventually.of_forall fun n => ?_,
      hz⟩
    have h₁ : fullRegister (wordGate f g []) (wordCharge f Q []) n = 0 := by
      rw [fullRegister,wordCharge,List.map_nil,List.sum_nil,map_zero,Matrix.mul_zero,
        Matrix.zero_mul]
    rw [h₁,siteBox_zero,sub_zero,Matrix.mul_zero,gibbs_null]
    exact hε.le
  | cons i L ih =>
    have hi : i ∉ L := (List.nodup_cons.mp hl).1
    obtain ⟨W,_⟩ := word_train hf T hT hl.of_cons
    have h₁ : Carried G (fullRegister (liftGate (f i) (g i)) (f i (Q i))) (x i) := by
      obtain ⟨v,hv,hv'⟩ := hx i
      refine ⟨v,?_,hv'⟩
      have h₂ := hv.embed (fun n => extendStar (Cfg d (edges n+1)) (f i))
        (fun _ X => extendStar_site (f i) X)
      convert h₂ using 1
      funext n
      rw [fullRegister,fullRegister,lift_head,map_mul,map_mul,star_adj,extendStar_aux]
    have h₂ := (h₁.sweep W (word_moves hf T hT hV hl.of_cons)).add (ih hl.of_cons)
    change Carried G _ (wordMove V L (x i) + wordSpin V x L)
    convert h₂ using 1
    funext n
    have ha := word_apart (g := g) hf hi
    have hs := word_spectates (g := g) hf hi
    have hk : n+2 ≤ edges n+1 := by unfold edges; omega
    have hc : Commute ((liftGate (f i) (g i)).Uk (r := edges n+1) (n+2))
        (auxHom κ _ (wordCharge f Q L)) := by
      rw [lift_head]
      refine kron_induction (α := I i) (β := Cfg d (edges n+1))
        (extendStar (Cfg d (edges n+1)) (f i)).toAlgHom
        (fun A => Commute A _) (Commute.zero_left _) (fun x y hx hy => hx.add_left hy)
        (fun c x hx => hx.smul_left c) (fun M E => ?_) _
      change Commute (extendStar _ (f i) (auxHom _ _ M) * extendStar _ (f i) (siteHom _ _ E)) _
      rw [extendStar_aux,extendStar_site]
      refine Commute.mul_left (Commute.map ?_ (auxHom κ _)) (aux_site_comm _ _).symm
      refine Commute.list_sum_right _ _ fun y hy => ?_
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact hf i j (fun h => hi (h ▸ hj)) _ _
    have he : wordCharge f Q (i :: L) = f i (Q i) + wordCharge f Q L := by
      rw [wordCharge,List.map_cons,List.sum_cons]; rfl
    change ((times _ _).Uk (n+2))ᴴ * auxHom κ _ (wordCharge f Q (i :: L)) * (times _ _).Uk (n+2) = _
    rw [he,map_add,Matrix.mul_add,Matrix.add_mul,times_head ha hk]
    refine congrArg₂ (·+·) ?_ (peel ((liftGate (f i) (g i)).Uk_unitary _).1 hc _)
    rw [fullRegister,← full_turn ha (hs.2 (Q i)) hk,turnBy,conjTranspose_conjTranspose,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]

end Words
end Kpz.ThermalPressure.Kernel
