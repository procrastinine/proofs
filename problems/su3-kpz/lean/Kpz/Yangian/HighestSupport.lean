import Kpz.Yangian.SimpleRoots

/-!
# The support of a highest weight admitting a passing bond

A first hit on the support of the highest weight singles out a
fundamental factor. A second supported node or a repeated coefficient
at a node of highest-root mark at least two gives a lowering in the
remaining tensor factor. The two-factor projection excludes both.
The only candidates left are fundamental weights and positive
multiples of cominuscule weights.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.SimpleRoots

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {R : RootBasis V I J}
    {D : SimpleRoots R K} {v : One d} {f : K → ℕ}

def scale (D : SimpleRoots R K) (i : K) : ℝ :=
  R.values (R.rootWeight (D.α i)) (D.α i) / 2

lemma scale_pos (D : SimpleRoots R K) (i : K) : 0 < D.scale i := by
  obtain ⟨a,ha⟩ := R.nonzero (D.α i)
  simp only [scale,RootBasis.values,RootBasis.rootWeight]
  refine div_pos (Finset.sum_pos' (fun b _ => mul_self_nonneg _) ?_) (by norm_num)
  exact ⟨a,Finset.mem_univ _,mul_self_pos.mpr ha⟩

/-- Pairing a dominant integral weight with a positive root. -/
def pairing (D : SimpleRoots R K) (f : K → ℕ) (a : J) : ℝ :=
  ∑ i, (f i : ℝ) * D.scale i * D.m i a

lemma pairing_pos {i : K} {a : J} (hi : 0 < f i) (ha : 0 < D.m i a) :
    0 < D.pairing f a := by
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · have := D.scale_pos j
    positivity
  have := D.scale_pos i
  positivity

/-- A nonzero highest vector of weight f in the simple coordinates. -/
structure HighestWeight (D : SimpleRoots R K) (f : K → ℕ) (v : One d) where
  ν : I → ℝ
  eigen : R.HasWeight v ν
  nonzero : v ≠ 0
  annihilated : ∀ i, R.E i * v = 0
  coefficients : ∀ i, R.values ν i = D.pairing f i

lemma HighestWeight.highest (H : D.HighestWeight f v) : R.Highest v :=
  H.eigen.highest H.annihilated

lemma HighestWeight.lower_ne_zero (H : D.HighestWeight f v) (hV : 0 < V.cT)
    {i : K} {a : J} (hi : 0 < f i) (ha : 0 < D.m i a) : R.F a * v ≠ 0 := by
  apply H.eigen.lower_ne_zero H.nonzero hV (D.faithful a)
  have he := pairing_pos hi ha
  rw [← H.coefficients] at he
  simpa only [RootBasis.values,mul_comm] using he

variable [DecidableEq K]

/-- The Cartan product decomposition into a fundamental highest
factor and the remaining highest factors grouped together. -/
structure CartanProduct (D : SimpleRoots R K) (f : K → ℕ) (v : One d) (i : K) where
  m : ℕ
  n : ℕ
  U : Rep G (Fin m)
  W : Rep G (Fin n)
  A : RootBasis U I J
  B : RootBasis W I J
  x : One m
  y : One n
  left : I → ℝ
  right : I → ℝ
  first : A.HasWeight x left
  second : B.HasWeight y right
  hx : x ≠ 0
  hy : y ≠ 0
  cu : 0 < U.cT
  cw : 0 < W.cT
  eu : ∀ a, A.E a ≠ 0
  ew : ∀ b, B.E b ≠ 0
  first_weight : ∀ a, A.values left a = D.scale i * D.m i a
  second_weight : ∀ b, B.values right b = D.pairing (f - Pi.single i 1) b
  embedding : SplitProduct R.toRootBrackets v A.toRootBrackets B.toRootBrackets x y

/-- Availability of the Cartan products whenever both factors
are nontrivial. -/
def HasProducts (D : SimpleRoots R K) (f : K → ℕ) (v : One d) : Prop :=
  ∀ i, 0 < f i → f - Pi.single i 1 ≠ 0 → Nonempty (D.CartanProduct f v i)

namespace CartanProduct

variable {i : K} (P : D.CartanProduct f v i)

lemma first_lower {a : J} (ha : 0 < D.m i a) : P.A.F a * P.x ≠ 0 := by
  apply P.first.lower_ne_zero P.hx P.cu (P.eu a)
  have he := mul_pos (D.scale_pos i) (Nat.cast_pos.mpr ha : 0 < (D.m i a : ℝ))
  rw [← P.first_weight] at he
  simpa only [RootBasis.values,mul_comm] using he

lemma second_lower {j : K} {b : J} (hj : 0 < (f - Pi.single i 1 : K → ℕ) j)
    (hb : 0 < D.m j b) : P.B.F b * P.y ≠ 0 := by
  apply P.second.lower_ne_zero P.hy P.cw (P.ew b)
  have he := pairing_pos hj hb
  rw [← P.second_weight] at he
  simpa only [RootBasis.values,mul_comm] using he

end CartanProduct

/-- A split lowering a fundamental factor and a complementary
factor prevents commutation. -/
theorem exclude_remainder (H : D.HighestWeight f v) (P : D.HasProducts f v)
    (hV : 0 < V.cT) (hc : R.Commuting) {i j : K} {a : J} (hi : 0 < f i)
    (hj : 0 < (f - Pi.single i 1 : K → ℕ) j) (ha : 0 < D.grade a) (hai : 0 < D.m i a)
    (haj : D.m j a < D.m j D.θ) : False := by
  have hn : a ≠ D.θ := fun e => haj.ne (congrArg _ e)
  obtain ⟨b,hb⟩ := D.complement hV ha hn
  have hbj : 0 < D.m j b := by rw [D.sum _ _ _ hb] at haj; omega
  have hr : f - Pi.single i 1 ≠ 0 := fun h => hj.ne' (congrFun h j)
  obtain ⟨T⟩ := P i hi hr
  obtain ⟨u,hu⟩ := R.distinguish D.distinct hb
  exact H.highest.not_commuting_of_split D.grading T.embedding
    (T.first_lower hai) (T.second_lower hj hbj) hb hu hV.ne' hc

theorem support (H : D.HighestWeight f v) (P : D.HasProducts f v)
    (hV : 0 < V.cT) (hf : f ≠ 0) (hc : R.Commuting) :
    ∃ i, 0 < f i ∧ f = Pi.single i (f i) ∧ (f i = 1 ∨ D.m i D.θ = 1) := by
  obtain ⟨i,a,hi,ha,hai,haj⟩ := D.first_support hV hf
  have hz (j : K) (hne : i ≠ j) : f j = 0 := by
    by_contra! hj
    have hp := Nat.pos_of_ne_zero hj
    have hr : 0 < (f - Pi.single i 1 : K → ℕ) j := by simpa [Pi.single_apply,hne.symm] using hp
    exact exclude_remainder H P hV hc hi hr ha (by omega) (by
      rw [haj j hne hp]; exact D.highest j)
  refine ⟨i,hi,?_,?_⟩
  · funext j
    by_cases he : i = j
    · subst j; simp
    rw [hz j he,Pi.single_eq_of_ne (Ne.symm he)]
  by_cases h : f i = 1
  · exact Or.inl h
  right
  by_contra he
  have hr : 0 < (f - Pi.single i 1 : K → ℕ) i := by simp; omega
  have ht := D.highest i
  exact exclude_remainder H P hV hc hi hr ha (by omega) (by omega)

end Kpz.Yangian.SimpleRoots
