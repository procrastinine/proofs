module

public import Mbl.Heisenberg.Rotation.Weighted

/-!
# Joint concentration of dressed energy differences

For a sublist, record the chosen pivot in each row, its field mesh,
and the preliminary labels within two radii of the leading change.
Equality of the exterior fields then gives equality of every omitted
label as well. The number of records is exponential in the length of
the sublist, independently of the length of the original list.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals Mbl.Probability.Front MeasureTheory Real

variable {b : Grid} {u : List (Key b)} {d : Data b} {F : Corrections b} {I : Span}
  {W T K Q : ℝ} {D : Set Sample}

/-- A prior event excludes the preliminary faults and controls the
secants of the shorter corrections. -/
structure Prior (d : Data b) (F : Corrections b) (K : ℝ) (I : Span) (D : Set Sample) : Prop where
  measurable : MeasurableSet D
  good : ∀ ω ∈ D, d.good (I.lo-2*R) (I.hi+2*R) ω
  regular : ∀ x ∈ D, ∀ y ∈ D, d.same x y →
    ∀ J, J.Valid b → J.Within I → J.len < I.len → F.Regular K J x y

namespace Positions

private abbrev Chart := ℤ × ℕ × (Fin (4*R+1) → ℕ)

private def table (b : Grid) (K : ℝ) (k : ℤ) : Finset Chart :=
  b.around k R ×ˢ (range ⌈exp K⌉₊ ×ˢ
    Fintype.piFinset (fun _ : Fin (4*R+1) => range ⌈exp K⌉₊))

private lemma table_count (k : ℤ) (hK : 1 ≤ K) (hb : (b.B:ℝ) ≤ K) :
    ((table b K k).card : ℝ) ≤ exp (210*K) := by
  have hpos := (exp_pos K).le
  have h1 : 2 ≤ exp K := by linarith [Real.add_one_le_exp K]
  have hceil : (⌈exp K⌉₊:ℝ) ≤ exp (2*K) := by
    rw [two_mul,exp_add]
    nlinarith [Nat.ceil_lt_add_one hpos]
  have hcnt : ((b.around k R).card : ℝ) ≤ exp (41*K) := by
    have hc : ((b.around k R).card : ℝ) ≤ b.B * 41 := by
      exact_mod_cast b.around_card k R
    linarith [Real.add_one_le_exp (41*K)]
  rw [table,card_product,card_product,Fintype.card_piFinset_const,
    card_range,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul hcnt (mul_le_mul hceil (pow_le_pow_left₀ (by positivity) hceil _)
    (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  norm_num [R]
  linarith

private def idx (k : ℤ) (a : Fin (4*R+1)) := k - 2*R + (a.val : ℤ)

private def labels (d : Data b) (k : ℤ) (ω : Sample) (a : Fin (4*R+1)) :=
  if idx k a ∈ b.cells then d.tag (idx k a) ω else 0

private def code (d : Data b) (k z : ℤ) (ω : Sample) : Chart :=
  (z,d.mesh z (ω z),labels d k ω)

private lemma code_mem (hd : Prepared d W T K Q) (ω : Sample)
    {k z : ℤ} (hz : z ∈ b.around k R) : code d k z ω ∈ table b K k := by
  refine mem_product.mpr ⟨hz,mem_product.mpr ⟨mem_range.mpr
    (Nat.lt_ceil.mpr (hd.mesh_count z (b.mem_around.mp hz).1 _)),?_⟩⟩
  refine Fintype.mem_piFinset.mpr fun a => mem_range.mpr (Nat.lt_ceil.mpr ?_)
  change (labels d k ω a : ℝ) < exp K
  unfold labels
  split
  next hi => exact hd.tag_count _ hi _
  next => simpa using exp_pos K

private lemma labels_measurable (hd : Prepared d W T K Q) (k : ℤ) :
    Measurable (labels d k) := by
  apply Measurable.of_eval
  intro a
  by_cases ha : idx k a ∈ b.cells
  · simpa only [labels,ha,ite_true] using
      (hd.tag_local _ ha).mono (localSpace_le field_le _) le_rfl
  · simp only [labels,ha,ite_false]
    exact measurable_const

private lemma code_measurable (hd : Prepared d W T K Q) {f : Sample → ℤ}
    (hf : Measurable f) {k : ℤ} {c : Chart} (hc : c ∈ table b K k) :
    MeasurableSet {ω | code d k (f ω) ω = c} := by
  have hv := (b.mem_around.mp (mem_product.mp hc).1).1
  have he : {ω | code d k (f ω) ω = c} =
      {ω | f ω = c.1} ∩ ({ω | d.mesh c.1 (ω c.1) = c.2.1} ∩
        {ω | labels d k ω = c.2.2}) := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,code]
    obtain ⟨z,m,l⟩ := c
    simp only [Prod.mk.injEq]
    exact and_congr_right fun h => by rw [h]
  rw [he]
  exact (measurableSet_eq_fun hf measurable_const).inter
    ((measurableSet_eq_fun ((hd.mesh_measurable _ hv).comp (measurable_pi_apply _))
      measurable_const).inter (measurableSet_eq_fun (labels_measurable hd k) measurable_const))

variable {p : Positions u} {s : Finset (Fin u.length)}
  {ϖ : Fin u.length → ℤ} {x y : Sample}

private lemma same_of_codes (hd : Prepared d W T K Q) (hn : p.Near ϖ s)
    (he : Pivots.agree ϖ s x y)
    (hc : ∀ i ∈ s, code d (b.cell (p.spin i)) (ϖ i) x =
      code d (b.cell (p.spin i)) (ϖ i) y) : d.same x y := by
  constructor
  · intro z _
    by_cases h : z ∈ s.image ϖ
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact congrArg (fun c : Chart => c.2.1) (hc i hi)
    rw [he z h]
  intro k hk
  by_cases h : ∃ i ∈ s, ϖ i ∈ b.around k R
  · obtain ⟨i,hi,hk'⟩ := h
    have h₁ := b.mem_around.mp (hn i hi)
    have h₂ := b.mem_around.mp hk'
    let a : Fin (4*R+1) := ⟨(k-b.cell (p.spin i)+2*R).toNat,by omega⟩
    have ha : idx (b.cell (p.spin i)) a = k := by
      simp only [idx,a]
      omega
    have hl := congrArg (fun c : Chart => c.2.2 a) (hc i hi)
    simpa [code,labels,ha,hk] using hl
  refine localSpace_congr (hd.tag_local _ hk) fun z hz => he z ?_
  intro hh
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
  exact h ⟨i,hi,hz⟩

private lemma choices (p : Positions u) (hd : Prepared d W T K Q)
    (hD : Prior d F K I D) (hw : ∀ g ∈ u, g.span.Within I) :
    ∃ f : Fin u.length → Sample → ℤ, (∀ i, Measurable (f i)) ∧
      ∀ i, ∀ x ∈ D, f i x ∈ b.around (b.cell (p.spin i)) R ∧
        ∀ y ∈ D, d.same x y → f i x = f i y → Secant d (u.get i) K (f i x) x y := by
  have hs (i : Fin u.length) := hd.pivot (u.get i).s (u.get i).t (p.spin i)
    (u.get i).span.lo (u.get i).span.hi (p.hit i) (fun j hj => b.mem_span.mpr
      ⟨j.property,Span.mem_cells.mp ((p.valid i).change_subset (Key.mem_change.mpr ⟨j,hj,rfl⟩))⟩)
  unfold Data.Separates at hs
  choose f hm hf using hs
  refine ⟨f,hm,?_⟩
  intro i x hx
  have hgood (z : Sample) (hz : z ∈ D) :
      d.good ((u.get i).span.lo-2*R) ((u.get i).span.hi+2*R) z := by
    have hi := hw _ (List.get_mem u i)
    unfold Span.Within at hi
    exact fun k hk hl hr => hD.good z hz k hk (by omega) (by omega)
  have hh := hf i x (hgood _ hx)
  exact ⟨hh.1,fun y hy => hh.2 y (hgood _ hy)⟩

theorem covered (p : Positions u) (hd : Prepared d W T K Q)
    (hf : F.Local) (hD : Prior d F K I D) (hw : ∀ g ∈ u, g.span.Within I)
    (hK : 1 ≤ K) (hb : (b.B:ℝ) ≤ K) {S : Set ℤ} (hS : ↑(I.sites b) ⊆ S) :
    Pivots.Covered S D (fun i => (u.get i).value d F) (2 * exp K) (210*K) := by
  classical
  obtain ⟨f,hm,hf'⟩ := p.choices hd hD hw
  intro s
  let k (i : Fin u.length) := b.cell (p.spin i)
  let A := s.pi fun i => table b K (k i)
  let region (c : (i : Fin u.length) → i ∈ s → Chart) :=
    D ∩ {ω | ∀ i, ∀ hi : i ∈ s, code d (k i) (f i ω) ω = c i hi}
  refine ⟨A.image region,?_,?_,?_⟩
  · intro ω hω
    let c := fun i (_ : i ∈ s) => code d (k i) (f i ω) ω
    have hc : c ∈ A := mem_pi.mpr fun i _ => code_mem hd ω (hf' i ω hω).1
    exact Set.mem_iUnion₂.mpr ⟨region c,mem_image_of_mem _ hc,hω,fun _ _ => rfl⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [show A = s.pi (fun i => table b K (k i)) from rfl,card_pi,Nat.cast_prod,
      mul_comm (210*K),exp_nat_mul,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => table_count _ hK hb)
  intro U hU
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hU
  have hci := mem_pi.mp hc
  let z (i : Fin u.length) := if hi : i ∈ s then (c i hi).1 else 0
  have hz (i : Fin u.length) (hi : i ∈ s) : z i = (c i hi).1 := dite_eq_left hi
  have hn : p.Near z s := fun i hi => by
    rw [hz i hi]
    exact (mem_product.mp (hci i hi)).1
  refine ⟨hD.measurable.inter ?_,z,p.weight K,hn.injective,
    fun _ hi => hS (hn.subset hw hi),fun _ _ => p.weight_pos _ _,inverse hK hn hf ?_⟩
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      code_measurable hd (hm i) (hci i hi)
  have heq (ω : Sample) (hω : ω ∈ region c) (i : Fin u.length) (hi : i ∈ s) :
      f i ω = z i := by
    rw [hz i hi]
    exact congrArg Prod.fst (hω.2 i hi)
  intro x hx y hy he i hi
  have hsame : d.same x y := by
    refine same_of_codes hd hn he ?_
    intro j hj
    rw [← heq x hx j hj, hx.2 j hj, heq x hx j hj, ← heq y hy j hj,hy.2 j hj]
  constructor
  · rw [← heq x hx i hi]
    exact (hf' i x hx.1).2 y hy.1 hsame ((heq x hx i hi).trans (heq y hy i hi).symm)
  intro J hJ
  obtain ⟨hv,hl,hj⟩ := Span.mem_shorter.mp hJ
  have hwi := hw _ (List.get_mem u i)
  exact hD.regular x hx.1 y hy.1 hsame J hv (hj.trans hwi)
    (hl.trans_le ((p.valid i).scale.trans hwi.length))

end Positions

/-- The row cost for the independent uniform field distribution. -/
theorem Prior.joint (hD : Prior d F K I D) (hd : Prepared d W T K Q) (hf : F.Local)
    (hK : 1 ≤ K) (hb : (b.B:ℝ) ≤ K) {S : Set ℤ} (hS : ↑(I.sites b) ⊆ S)
    (hv : ∀ g ∈ u, g.Valid) (hw : ∀ g ∈ u, g.span.Within I) (ho : Key.Ordered u) :
    Lists.Joint field disorder S D (fun i => (u.get i).value d F) 1 (212*K) := by
  obtain ⟨p⟩ := Positions.exists_of_ordered hv ho
  refine (p.covered hd hf hD hw hK hb hS).joint (by positivity)
    (ρ := 1/2) (by norm_num) (fun i _ => conditional_field i) ?_ ?_
  · intro i
    exact ((p.valid i).value_local hd hf).mono (localSpace_le field_le _) le_rfl
  rw [rpow_one,show (1:ℝ)/2 * (2 * (2 * exp K)) = 2 * exp K by ring]
  have hh : 2 ≤ exp K := by linarith [Real.add_one_le_exp K]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (exp_pos K).le)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

end Mbl.Heisenberg.Rotation
