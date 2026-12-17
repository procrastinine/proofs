import Kpz.Yangian.RootStrings

/-!
# Connected sums of simple roots

Start at a simple root of positive highest-root grade. Add an adjacent
node to a connected set of nodes. Its pairing with the current sum
of simple roots is negative, so the enlarged sum is a root and
still has positive grade. Stopping at the first supported node
singles out one fundamental factor of a highest weight.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {R : RootBasis V I J}

/-- Data of a connected based root system with long roots normalized
to have squared length two. The natural numbers m i j are the simple
coordinates of the j-th positive root at node i. -/
structure SimpleRoots (R : RootBasis V I J) (K : Type*) [Fintype K] where
  α : K → J
  θ : J
  m : K → J → ℕ
  self : ∀ i, m i (α i) = 1
  other : ∀ i j, i ≠ j → m i (α j) = 0
  sum : ∀ i j k, R.N i j k ≠ 0 → ∀ a, m a k = m a i + m a j
  coordinates : ∀ j, R.rootWeight j = ∑ i, (m i j : ℝ) • R.rootWeight (α i)
  highest : ∀ i, 0 < m i θ
  grading : R.Grading θ (R.values (R.rootWeight θ))
  obtuse : ∀ i j, i ≠ j → R.values (R.rootWeight (α i)) (α j) ≤ 0
  connected : ∀ s : Finset K, s.Nonempty → s ≠ Finset.univ →
    ∃ i ∈ s, ∃ j ∉ s, R.values (R.rootWeight (α i)) (α j) < 0
  faithful : ∀ j, R.E j ≠ 0
  distinct : Function.Injective R.rootWeight

namespace RootBasis

lemma values_swap (R : RootBasis V I J) (i j : J) :
    R.values (R.rootWeight i) j = R.values (R.rootWeight j) i := by
  simp only [values,rootWeight]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype K] in
lemma values_sum (R : RootBasis V I J) (x : K → I → ℝ) (s : Finset K) (j : J) :
    R.values (∑ i ∈ s, x i) j = ∑ i ∈ s, R.values (x i) j := by
  simp only [values,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma values_smul (R : RootBasis V I J) (x : I → ℝ) (r : ℝ) (j : J) :
    R.values (r • x) j = r * R.values x j := by
  simp only [values,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma values_single [DecidableEq I] (R : RootBasis V I J) (a : I) (j : J) :
    R.values (Pi.single a 1) j = R.w a j := by
  simp [values,Pi.single_apply,ite_mul]

lemma distinguish (R : RootBasis V I J) (hinj : Function.Injective R.rootWeight)
    {i j k : J} (hij : R.N i j k ≠ 0) : ∃ u, R.values u i ≠ R.values u j := by
  classical
  have hne : i ≠ j := by
    rintro rfl
    exact hij (by linarith [R.anti i i k])
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (hinj.ne hne)
  exact ⟨Pi.single a 1,by rw [R.values_single,R.values_single]; exact ha⟩

end RootBasis

namespace SimpleRoots

variable (D : SimpleRoots R K)

def grade := R.values (R.rootWeight D.θ)

theorem simple_positive : ∃ i, 0 < D.grade (D.α i) := by
  by_contra! hn
  have hz (i : K) : R.values (R.rootWeight (D.α i)) D.θ = 0 := by
    rw [R.values_swap]
    exact le_antisymm (hn i) (D.grading.bound _).1
  have he := D.grading.two
  rw [D.coordinates D.θ,R.values_sum] at he
  simp only [R.values_smul,hz,mul_zero,Finset.sum_const_zero] at he
  norm_num at he

/-- The sum of simple roots indexed by s is itself a positive root
of positive grade, with each included coefficient equal to one. -/
structure RootSum (s : Finset K) (a : J) : Prop where
  nonempty : s.Nonempty
  expansion : R.rootWeight a = ∑ i ∈ s, R.rootWeight (D.α i)
  included : ∀ i ∈ s, D.m i a = 1
  excluded : ∀ i ∉ s, D.m i a = 0
  positive : 0 < D.grade a

lemma start {i : K} (hi : 0 < D.grade (D.α i)) : D.RootSum {i} (D.α i) where
  nonempty := singleton_nonempty _
  expansion := (Finset.sum_singleton _ _).symm
  included j hj := by rw [Finset.mem_singleton.mp hj,D.self]
  excluded j hj := D.other j i (fun h => hj (Finset.mem_singleton.mpr h))
  positive := hi

variable {D} {s : Finset K} {a : J}

theorem RootSum.enlarge [DecidableEq K] (h : D.RootSum s a) (hV : 0 < V.cT)
    (hne : s ≠ Finset.univ) : ∃ j ∉ s, ∃ b, D.RootSum (insert j s) b := by
  obtain ⟨i,hi,j,hj,he⟩ := D.connected s h.nonempty hne
  have hp : R.values (R.rootWeight (D.α j)) a < 0 := by
    rw [R.values_swap,h.expansion,R.values_sum]
    refine Finset.sum_neg' (fun k hk => D.obtuse k j ?_) ⟨i,hi,he⟩
    exact fun e => hj (e ▸ hk)
  obtain ⟨b,hb⟩ := RootBasis.add_of_negative hV (D.faithful _) (D.faithful _) hp
  refine ⟨j,hj,b,Finset.insert_nonempty _ _,?_,?_,?_,?_⟩
  · rw [RootBasis.weight_add hb,h.expansion,Finset.sum_insert hj]
  · intro k hk
    rw [D.sum _ _ _ hb]
    rcases Finset.mem_insert.mp hk with he | he
    · rw [he,D.self,h.excluded j hj,add_zero]
    rw [D.other k j (fun e => hj (e ▸ he)),h.included k he,zero_add]
  · intro k hk
    rw [D.sum _ _ _ hb,D.other k j (fun e => hk (Finset.mem_insert.mpr (.inl e))),
      h.excluded k (fun e => hk (Finset.mem_insert.mpr (.inr e))),zero_add]
  · rw [grade,D.grading.add _ _ _ hb]
    exact add_pos_of_nonneg_of_pos (D.grading.bound _).1 h.positive

/-- Stop immediately after reaching a coefficient of the highest
weight that is nonzero. No other supported node has yet been reached. -/
theorem first_support (D : SimpleRoots R K) (hV : 0 < V.cT) {f : K → ℕ} (hf : f ≠ 0) :
    ∃ i a, 0 < f i ∧ 0 < D.grade a ∧ D.m i a = 1 ∧
      ∀ j, i ≠ j → 0 < f j → D.m j a = 0 := by
  classical
  obtain ⟨k,hk⟩ := D.simple_positive
  by_cases hfk : f k = 0
  · let U := (Finset.univ : Finset (Finset K)).filter fun s =>
      (∃ a, D.RootSum s a) ∧ ∀ i ∈ s, f i = 0
    have hU : U.Nonempty := by
      refine ⟨{k},Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨_,D.start hk⟩,?_⟩⟩
      intro i hi
      rw [Finset.mem_singleton.mp hi,hfk]
    obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image U Finset.card hU
    obtain ⟨⟨a,ha⟩,hz⟩ := (Finset.mem_filter.mp hs).2
    have hne : s ≠ Finset.univ := by
      intro he
      apply hf
      funext i
      exact hz i (he.symm ▸ Finset.mem_univ _)
    obtain ⟨j,hj,b,hb⟩ := ha.enlarge hV hne
    have hfj : 0 < f j := by
      by_contra! h
      have he : insert j s ∈ U := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,hb⟩,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with hi | hi
        · rw [hi]; exact Nat.eq_zero_of_le_zero h
        exact hz i hi
      have hlt := hmax _ he
      rw [Finset.card_insert_of_notMem hj] at hlt
      omega
    refine ⟨j,b,hfj,hb.positive,hb.included _ (Finset.mem_insert_self _ _),?_⟩
    intro i hi hfi
    exact hb.excluded i (fun he => (Finset.mem_insert.mp he).elim
      (fun e => hi e.symm) (fun e => hfi.ne' (hz i e)))
  exact ⟨k,D.α k,Nat.pos_of_ne_zero hfk,hk,D.self k,
    fun i hi _ => D.other i k hi.symm⟩

/-- A positive-grade root strictly below the highest root has
a complementary positive root. -/
lemma complement (D : SimpleRoots R K) (hV : 0 < V.cT)
    (ha : 0 < D.grade a) (hne : a ≠ D.θ) : ∃ b, R.N a b D.θ ≠ 0 := by
  have he : 0 < R.values (R.rootWeight a) D.θ := by rw [R.values_swap]; exact ha
  apply RootBasis.sub_of_positive hV (D.faithful _) (D.faithful _) he D.grading.add
    (fun k => (D.grading.bound k).1)
  rw [D.grading.two]
  rcases D.grading.other a hne with h | h <;> rw [h] <;> norm_num

end SimpleRoots

end Kpz.Yangian
