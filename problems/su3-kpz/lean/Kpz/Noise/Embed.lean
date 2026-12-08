import Kpz.Noise.Classical

/-! Embedding operators of a smaller system into the ring (thm:noise-diffusion (ii),
"Locality").

For an injective map `e : Fin N → Fin L` of sites, an operator `Y` on `N` sites is placed on the
sites `e 0, …, e (N-1)` of a ring of `L` sites, tensored with the identity elsewhere (`emb e Y`).
In the product basis, `(emb e Y)(u, u') = Y(u ∘ e, u' ∘ e)` if `u` and `u'` agree outside the
range of `e`, and `0` otherwise. The embedding is a unital algebra homomorphism, preserves the
normalized trace, maps one-site operators and permutation operators to the corresponding
operators of the ring, commutes with the permutation operators of sites outside the range of `e`,
and is orthogonal to traceless one-site operators outside its range. With `N = L` and `e` a
permutation it is the relabelling of the sites. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate

namespace Kpz.Noise

variable {d N L : ℕ}

/-! ### The embedding -/

/-- The configurations `u` and `u'` of the ring agree outside the range of `e`. -/
def AgreeOff (e : Fin N → Fin L) (u u' : Config d L) : Prop :=
  ∀ y : Fin L, (∀ i, e i ≠ y) → u y = u' y

instance (e : Fin N → Fin L) (u u' : Config d L) : Decidable (AgreeOff e u u') := by
  unfold AgreeOff; infer_instance

theorem AgreeOff.refl (e : Fin N → Fin L) (u : Config d L) : AgreeOff e u u := fun _ _ => rfl

theorem AgreeOff.symm {e : Fin N → Fin L} {u u' : Config d L} (h : AgreeOff e u u') :
    AgreeOff e u' u := fun y hy => (h y hy).symm

theorem AgreeOff.trans {e : Fin N → Fin L} {u u' u'' : Config d L} (h : AgreeOff e u u')
    (h' : AgreeOff e u' u'') : AgreeOff e u u'' := fun y hy => (h y hy).trans (h' y hy)

/-- The operator `Y` on `N` sites placed on the sites `e 0, …, e (N-1)` of the ring. -/
def emb (e : Fin N → Fin L) (Y : Op d N) : Op d L :=
  fun u u' => if AgreeOff e u u' then Y (u ∘ e) (u' ∘ e) else 0

theorem emb_apply (e : Fin N → Fin L) (Y : Op d N) (u u' : Config d L) :
    emb e Y u u' = if AgreeOff e u u' then Y (u ∘ e) (u' ∘ e) else 0 := rfl

/-- Summing over the configurations that agree with `u` outside the range of `e` is summing
over the configurations of the `N` sites. -/
theorem sum_agreeOff {e : Fin N → Fin L} (he : Function.Injective e) (u : Config d L)
    (g : Config d N → ℂ) :
    ∑ v : Config d L, (if AgreeOff e u v then g (v ∘ e) else 0) = ∑ c, g c := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => v ∘ e) (fun c => Function.extend e c u)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
    rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hy i hi]
  · intro v hv
    rw [Finset.mem_filter] at hv
    funext y
    by_cases h : ∃ i, e i = y
    · obtain ⟨i, rfl⟩ := h
      rw [he.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
      exact hv.2 y fun i hi => h ⟨i, hi⟩
  · intro c _
    funext i
    exact he.extend_apply c u i

theorem emb_mul {e : Fin N → Fin L} (he : Function.Injective e) (Y Z : Op d N) :
    emb e (Y * Z) = emb e Y * emb e Z := by
  ext u u'
  rw [Matrix.mul_apply]
  simp only [emb_apply]
  by_cases h : AgreeOff e u u'
  · rw [ite_eq_left h, Matrix.mul_apply, ← sum_agreeOff he u (fun c => Y (u ∘ e) c * Z c (u' ∘ e))]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : AgreeOff e u v
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (h1.symm.trans h)]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : AgreeOff e u v
    · rw [ite_eq_right (fun h2 => h (h1.trans h2)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem emb_one (e : Fin N → Fin L) :
    emb e (1 : Op d N) = 1 := by
  ext u u'
  change (if AgreeOff e u u' then (1 : Op d N) (u ∘ e) (u' ∘ e) else 0) = (1 : Op d L) u u'
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : u = u'
  · subst h
    rw [ite_eq_left (AgreeOff.refl e u), ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso
      apply h
      funext y
      by_cases hy : ∃ i, e i = y
      · obtain ⟨i, rfl⟩ := hy
        exact congrFun h2 i
      · exact h1 y fun i hi => hy ⟨i, hi⟩
    · rfl
    · rfl

theorem emb_add (e : Fin N → Fin L) (Y Z : Op d N) : emb e (Y + Z) = emb e Y + emb e Z := by
  ext u u'
  simp only [emb_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem emb_smul (e : Fin N → Fin L) (c : ℂ) (Y : Op d N) : emb e (c • Y) = c • emb e Y := by
  ext u u'
  simp only [emb_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem emb_sub (e : Fin N → Fin L) (Y Z : Op d N) : emb e (Y - Z) = emb e Y - emb e Z := by
  ext u u'
  simp only [emb_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem emb_zero (e : Fin N → Fin L) : emb e (0 : Op d N) = 0 := by
  ext u u'
  simp only [emb_apply, Matrix.zero_apply]
  split_ifs <;> rfl

theorem emb_sum {ι : Type*} (e : Fin N → Fin L) (s : Finset ι) (f : ι → Op d N) :
    emb e (∑ i ∈ s, f i) = ∑ i ∈ s, emb e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [emb_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, emb_add, ih]

/-- The embedding as a linear map. -/
def embLin (e : Fin N → Fin L) : Op d N →ₗ[ℂ] Op d L where
  toFun := emb e
  map_add' := emb_add e
  map_smul' := emb_smul e

theorem continuous_emb (e : Fin N → Fin L) : Continuous (emb e : Op d N → Op d L) := by
  refine continuous_matrix fun u u' => ?_
  simp only [emb_apply]
  split_ifs
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const

/-! ### The normalized trace -/

theorem card_config (d L : ℕ) : (Finset.univ : Finset (Config d L)).card = d ^ L := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Double counting: `d^N Σ_u g(u ∘ e) = d^L Σ_c g(c)`. -/
theorem sum_comp_eq {e : Fin N → Fin L} (he : Function.Injective e) (g : Config d N → ℂ) :
    (d : ℂ) ^ N * ∑ u : Config d L, g (u ∘ e) = (d : ℂ) ^ L * ∑ c, g c := by
  have h1 : ∑ u : Config d L, ∑ v : Config d L, (if AgreeOff e u v then g (v ∘ e) else 0)
      = (d : ℂ) ^ L * ∑ c, g c := by
    simp only [sum_agreeOff he]
    rw [Finset.sum_const, card_config, nsmul_eq_mul]
    push_cast
    rfl
  have h2 : ∀ v : Config d L,
      ∑ u : Config d L, (if AgreeOff e u v then g (v ∘ e) else 0) = (d : ℂ) ^ N * g (v ∘ e) := by
    intro v
    have h3 := sum_agreeOff he v (fun _ => (1 : ℂ))
    rw [Finset.sum_const, card_config, nsmul_eq_mul, mul_one] at h3
    push_cast at h3
    rw [← h3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : AgreeOff e u v
    · rw [ite_eq_left h, ite_eq_left h.symm, one_mul]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, zero_mul]
  rw [← h1, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => (h2 v).symm

theorem ntrace_emb [NeZero d] {e : Fin N → Fin L} (he : Function.Injective e) (Y : Op d N) :
    ntrace (emb e Y) = ntrace Y := by
  unfold ntrace
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h := sum_comp_eq he (fun c => Y c c)
  have htr : trace (emb e Y) = ∑ u : Config d L, Y (u ∘ e) (u ∘ e) := by
    unfold trace
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [diag_apply, emb_apply, ite_eq_left (AgreeOff.refl e u)]
  rw [htr]
  simp only [trace, diag_apply]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), mul_comm, h, mul_comm]

/-! ### One-site and permutation operators -/

theorem emb_siteOp {e : Fin N → Fin L} (he : Function.Injective e) (i : Fin N)
    (o : Matrix (Fin d) (Fin d) ℂ) : emb e (siteOp i o) = siteOp (e i) o := by
  ext u u'
  rw [emb_apply, siteOp_apply, siteOp_apply]
  simp only [Function.comp_apply]
  by_cases h : u' = Function.update u (e i) (u' (e i))
  · have hA : AgreeOff e u u' := by
      intro y hy
      have : y ≠ e i := fun h' => hy i h'.symm
      rw [h, Function.update_of_ne this]
    have hB : u' ∘ e = Function.update (u ∘ e) i (u' (e i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · have : e j ≠ e i := fun h' => hj (he h')
        rw [Function.comp_apply, Function.update_of_ne hj, Function.comp_apply]
        conv_lhs => rw [h]
        rw [Function.update_of_ne this]
    rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left h]
  · rw [ite_eq_right h]
    split_ifs with hA hB
    · exfalso
      apply h
      funext y
      by_cases hy : y = e i
      · subst hy
        simp
      · rw [Function.update_of_ne hy]
        by_cases hr : ∃ j, e j = y
        · obtain ⟨j, rfl⟩ := hr
          have hj : j ≠ i := fun h' => hy (by rw [h'])
          have := congrFun hB j
          rw [Function.comp_apply, Function.update_of_ne hj, Function.comp_apply] at this
          exact this
        · exact (hA y fun j hj => hr ⟨j, hj⟩).symm
    · rfl
    · rfl

theorem emb_swapOp {e : Fin N → Fin L} (he : Function.Injective e) (i j : Fin N) :
    emb e (swapOp i j : Op d N) = swapOp (e i) (e j) := by
  ext u u'
  rw [emb_apply, swapOp_apply, swapOp_apply]
  by_cases h : u' = u ∘ Equiv.swap (e i) (e j)
  · have hA : AgreeOff e u u' := by
      intro y hy
      rw [h, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h' => hy i h'.symm) (fun h' => hy j h'.symm)]
    have hB : u' ∘ e = (u ∘ e) ∘ Equiv.swap i j := by
      funext k
      rw [h]
      simp only [Function.comp_apply]
      rw [he.swap_apply]
    rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left h]
  · rw [ite_eq_right h]
    split_ifs with hA hB
    · exfalso
      apply h
      funext y
      by_cases hr : ∃ k, e k = y
      · obtain ⟨k, rfl⟩ := hr
        have := congrFun hB k
        simp only [Function.comp_apply] at this
        rw [this, Function.comp_apply, he.swap_apply]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h' => hr ⟨i, h'.symm⟩)
          (fun h' => hr ⟨j, h'.symm⟩)]
        exact (hA y fun k hk => hr ⟨k, hk⟩).symm
    · rfl
    · rfl

/-- A transposition of sites outside the range of `e` fixes the range pointwise. -/
theorem swap_apply_emb {e : Fin N → Fin L} {k l : Fin L} (hk : ∀ i, e i ≠ k) (hl : ∀ i, e i ≠ l)
    (i : Fin N) : Equiv.swap k l (e i) = e i :=
  Equiv.swap_apply_of_ne_of_ne (hk i) (hl i)

theorem swap_notMem_range {e : Fin N → Fin L} {k l y : Fin L} (hk : ∀ i, e i ≠ k)
    (hl : ∀ i, e i ≠ l) (hy : ∀ i, e i ≠ y) (i : Fin N) : e i ≠ Equiv.swap k l y := by
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact hl i
  · exact hk i
  · exact hy i

/-- The permutation operator of two sites outside the range of `e` commutes with `emb e Y`. -/
theorem swapOp_mul_emb {e : Fin N → Fin L} {k l : Fin L} (hk : ∀ i, e i ≠ k) (hl : ∀ i, e i ≠ l)
    (Y : Op d N) : swapOp k l * emb e Y = emb e Y * swapOp k l := by
  ext u u'
  rw [swapOp_mul_apply, mul_swapOp_apply, emb_apply, emb_apply]
  have h1 : ∀ w : Config d L, (w ∘ Equiv.swap k l) ∘ e = w ∘ e := fun w => by
    funext i
    simp only [Function.comp_apply]
    rw [swap_apply_emb hk hl]
  rw [h1, h1]
  refine if_congr ⟨fun h y hy => ?_, fun h y hy => ?_⟩ rfl rfl
  · have := h (Equiv.swap k l y) (swap_notMem_range hk hl hy)
    simp only [Function.comp_apply, Equiv.swap_apply_self] at this
    exact this
  · have := h (Equiv.swap k l y) (swap_notMem_range hk hl hy)
    simp only [Function.comp_apply, Equiv.swap_apply_self] at this
    simp only [Function.comp_apply]
    exact this

/-! ### Orthogonality to traceless one-site operators outside the range -/

theorem trace_siteOp_mul_emb {e : Fin N → Fin L} {y : Fin L} (hy : ∀ i, e i ≠ y)
    (o : Matrix (Fin d) (Fin d) ℂ) (Y : Op d N) :
    trace (siteOp y o * emb e Y) = ∑ u : Config d L, o (u y) (u y) * Y (u ∘ e) (u ∘ e) := by
  unfold trace
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [diag_apply, siteOp_mul_apply, Finset.sum_eq_single (u y)]
  · rw [Function.update_eq_self, emb_apply, ite_eq_left (AgreeOff.refl e u)]
  · intro a _ ha
    rw [emb_apply, ite_eq_right, mul_zero]
    intro h
    apply ha
    have := h y hy
    rwa [Function.update_self] at this
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A traceless one-site operator outside the range of `e` is orthogonal to `emb e Y`. -/
theorem ntrace_siteOp_mul_emb [NeZero d] {e : Fin N → Fin L} (he : Function.Injective e)
    {y : Fin L} (hy : ∀ i, e i ≠ y) (o : Matrix (Fin d) (Fin d) ℂ) (ho : trace o = 0)
    (Y : Op d N) : ntrace (siteOp y o * emb e Y) = 0 := by
  unfold ntrace
  rw [div_eq_zero_iff]
  left
  rw [trace_siteOp_mul_emb hy]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he' : Function.Injective (Fin.cons y e : Fin (N + 1) → Fin L) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hy i hi, he⟩
  have h := sum_comp_eq (d := d) he' (fun c => o (c 0) (c 0) * Y (Fin.tail c) (Fin.tail c))
  have hcomp : ∀ u : Config d L, u ∘ (Fin.cons y e : Fin (N + 1) → Fin L)
      = Fin.cons (u y) (u ∘ e) := fun u => Fin.comp_cons u y e
  simp only [hcomp, Fin.cons_zero, Fin.tail_cons] at h
  have hsum : ∑ c : Config d (N + 1), o (c 0) (c 0) * Y (Fin.tail c) (Fin.tail c) = 0 := by
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Fin d).sum_comp]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have : ∑ a : Fin d, o a a = 0 := ho
    rw [this, zero_mul]
  rw [hsum, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hd)

/-- The normalized trace of a one-site operator: `τ(o_x) = tr(o) / d`. -/
theorem ntrace_siteOp [NeZero d] (x : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) :
    ntrace (siteOp x o : Op d L) = trace o / d := by
  have he : Function.Injective (fun _ : Fin 1 => x) := fun i j _ => Subsingleton.elim i j
  rw [← emb_siteOp he 0 o, ntrace_emb he]
  unfold ntrace
  rw [pow_one]
  congr 1
  unfold trace
  simp only [diag_apply, siteOp_apply_self]
  exact (Equiv.funUnique (Fin 1) (Fin d)).sum_comp (fun a => o a a)

end Kpz.Noise
