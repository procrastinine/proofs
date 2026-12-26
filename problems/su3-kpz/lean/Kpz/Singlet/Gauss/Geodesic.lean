import Kpz.Singlet.Gauss.Tree
import Kpz.Singlet.Gauss.MarkovCLT
import Kpz.Singlet.ColourChain
import Kpz.Singlet.Lower

/-!
# The colours along the geodesic between two positions

For a pair of words `(w, w')` with the two-measurement weight `p_t`, let `x_j` be the position of the
first walk at the cut `j` and `x'_n` that of the second walk at the cut `n`. `geo x_j x'_n` is the word
of the colours read along the geodesic of the tree from `x_j` to `x'_n`. Given its length `M`, it is a
stationary colour chain, so that (lem:colour-chain, eq:colour-variance)

  `E_{p_t}[(F(x'_n) - F(x_j))²] = χ E_{p_t}[g(dist(x_j, x'_n))]`,  `g(M) = Σ_{i,i'<M} r₀^{|i-i'|}`

(`pairAvg_cut_sq_eq`). The symmetry behind this is a recolouring of the tree that fixes the first `s + 1`
edges of the geodesic and exchanges two colours beyond them (`geoLocFun`). On the part of the geodesic
that descends to `x'_n` this is an exchange of colours below one vertex. On the part that ascends from
`x_j` it is the exchange everywhere except below one vertex.
-/

noncomputable section

open Finset

namespace Kpz.Singlet

open Branch (rr chi)

variable {d L : ℕ}

/-! ### The word of a geodesic -/

/-- The colours along the geodesic from the vertex `u` to the vertex `v`. -/
def geo (u v : List (Fin d)) : List (Fin d) := (u.drop (cpl u v)).reverse ++ v.drop (cpl u v)

theorem length_geo (u v : List (Fin d)) : (geo u v).length = tdist u v := by
  have h1 := cpl_le_left u v
  have h2 := cpl_le_right u v
  unfold geo tdist
  rw [List.length_append, List.length_reverse, List.length_drop, List.length_drop]
  omega

/-- The ascending part. -/
theorem getElem?_geo_left (u v : List (Fin d)) {i : ℕ} (hi : i < u.length - cpl u v) :
    (geo u v)[i]? = u[u.length - 1 - i]? := by
  have h1 := cpl_le_left u v
  unfold geo
  rw [List.getElem?_append_left (by rw [List.length_reverse, List.length_drop]; exact hi),
    List.getElem?_reverse (by rw [List.length_drop]; exact hi), List.length_drop, List.getElem?_drop]
  congr 1; omega

/-- The descending part. -/
theorem getElem?_geo_right (u v : List (Fin d)) {i : ℕ} (hi : u.length - cpl u v ≤ i) :
    (geo u v)[i]? = v[cpl u v + (i - (u.length - cpl u v))]? := by
  unfold geo
  rw [List.getElem?_append_right (by rw [List.length_reverse, List.length_drop]; exact hi),
    List.length_reverse, List.length_drop, List.getElem?_drop]

theorem geo_map (π : Equiv.Perm (Fin d)) (u v : List (Fin d)) :
    geo (u.map π) (v.map π) = (geo u v).map π := by
  unfold geo
  rw [cpl_map, List.map_append, List.map_reverse, List.map_drop, List.map_drop]

/-- The first letters after the common prefix differ. -/
theorem getElem?_cpl_ne : ∀ (u v : List (Fin d)), cpl u v < u.length → cpl u v < v.length →
    u[cpl u v]? ≠ v[cpl u v]?
  | [], _, h, _ => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: u, b :: v, h1, h2 => by
    unfold cpl at h1 h2 ⊢
    split_ifs with h
    · rw [ite_eq_left h] at h1 h2
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h1 h2
      simpa using getElem?_cpl_ne u v h1 h2
    · simpa using h

/-- A geodesic does not backtrack. -/
theorem reduced_geo {u v : List (Fin d)} (hu : Reduced u) (hv : Reduced v) : Reduced (geo u v) := by
  have hu' := List.isChain_iff_getElem.1 hu
  have hv' := List.isChain_iff_getElem.1 hv
  have h1 := cpl_le_left u v
  have h2 := cpl_le_right u v
  have hl := length_geo u v
  have ht : tdist u v = u.length + v.length - 2 * cpl u v := rfl
  refine List.isChain_iff_getElem.2 fun i hi e => ?_
  have hi' : i + 1 < tdist u v := by rw [← hl]; exact hi
  have e' : (geo u v)[i]? = (geo u v)[i + 1]? := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi, e]
  rcases lt_trichotomy (i + 1) (u.length - cpl u v) with h | h | h
  · rw [getElem?_geo_left u v (by omega), getElem?_geo_left u v h] at e'
    have h3 := hu' (u.length - 1 - (i + 1)) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e'
    refine h3 (Eq.symm ?_)
    have h4 := Option.some.inj e'
    rw [← h4]; congr 1; omega
  · rw [getElem?_geo_left u v (by omega), getElem?_geo_right u v h.ge] at e'
    refine getElem?_cpl_ne u v (by omega) (by omega) ?_
    rw [show u.length - 1 - i = cpl u v by omega, show cpl u v + (i + 1 - (u.length - cpl u v)) = cpl u v by omega]
      at e'
    exact e'
  · rw [getElem?_geo_right u v (by omega), getElem?_geo_right u v h.le] at e'
    have h3 := hv' (cpl u v + (i - (u.length - cpl u v))) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e'
    refine h3 ?_
    have h4 := Option.some.inj e'
    rw [h4]; congr 1; omega

/-- The change of the staggered charge between two vertices is, up to a sign, the alternating sum along
the geodesic. -/
theorem altSum_sub_eq_geo (q : Fin d → ℝ) (u v : List (Fin d)) :
    altSum q v - altSum q u = (-1 : ℝ) ^ u.length * ∑ i ∈ range (tdist u v), (-1 : ℝ) ^ i * lv q (geo u v) i := by
  have h1 := cpl_le_left u v
  have h2 := cpl_le_right u v
  have ht : tdist u v = (u.length - cpl u v) + (v.length - cpl u v) := by unfold tdist; omega
  have hs : ∀ m k : ℕ, (-1 : ℝ) ^ (2 * m + k) = (-1 : ℝ) ^ k := fun m k => by
    rw [pow_add, pow_mul]; norm_num
  rw [altSum_sub_altSum, ht, Finset.sum_range_add, mul_add, sub_eq_add_neg, add_comm]
  congr 1
  · rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
      ← Finset.sum_range_reflect (fun i => (-1 : ℝ) ^ u.length * ((-1 : ℝ) ^ i * lv q (geo u v) i))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 : lv q (geo u v) (u.length - cpl u v - 1 - i) = lv q u (cpl u v + i) := by
      unfold lv
      rw [getElem?_geo_left u v (by omega)]
      congr 2; omega
    rw [e1, ← mul_assoc, ← pow_add, ← neg_mul]
    congr 1
    have e2 : u.length + (u.length - cpl u v - 1 - i) + 1 = 2 * (u.length - cpl u v - i) + (cpl u v + i) := by
      omega
    have e3 := hs (u.length - cpl u v - i) (cpl u v + i)
    rw [← e2, pow_succ] at e3
    rw [← e3]; ring
  · rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 : lv q (geo u v) (u.length - cpl u v + i) = lv q v (cpl u v + i) := by
      unfold lv
      rw [getElem?_geo_right u v (by omega)]
      congr 2; omega
    rw [e1, ← mul_assoc, ← pow_add]
    congr 1
    rw [show u.length + (u.length - cpl u v + i) = 2 * (u.length - cpl u v) + (cpl u v + i) by omega, hs]

/-! ### Recolouring beyond an edge of the geodesic -/

theorem globRecol_swap_swap (a b : Fin d) (w : Config d L) :
    globRecol (Equiv.swap a b) (globRecol (Equiv.swap a b) w) = w := by
  have h := recol_symm (d := d) (L := L) 0 (hCnil (Equiv.swap a b)) w
  rw [Equiv.symm_swap] at h
  exact h

/-- Exchange of the colours `a`, `b` on both configurations, everywhere except below the vertex `c₀` of depth
`m + 1`. If the last edge of `c₀` has the colour `a` or `b`, the exchange is made everywhere. -/
def pairOut (m : ℕ) (a b : Fin d) (c₀ : List (Fin d)) (ω : Config d L × Config d L) :
    Config d L × Config d L := pairGlob (Equiv.swap a b) (pairRec m a b c₀ ω)

theorem pairOut_inv (m : ℕ) (a b : Fin d) (c₀ : List (Fin d)) (ω : Config d L × Config d L) :
    pairRec m a b c₀ (pairGlob (Equiv.swap a b) (pairOut m a b c₀ ω)) = ω := by
  have e : pairGlob (Equiv.swap a b) (pairOut m a b c₀ ω) = pairRec m a b c₀ ω :=
    Prod.ext (globRecol_swap_swap a b _) (globRecol_swap_swap a b _)
  rw [e, pairRec_pairRec]

theorem stk_pairGlob_fst (π : Equiv.Perm (Fin d)) (ω : Config d L × Config d L) (l : ℕ) :
    stk (pairGlob π ω).1 l = (stk ω.1 l).map π := stk_globRecol π ω.1 l

theorem stk_pairGlob_snd (π : Equiv.Perm (Fin d)) (ω : Config d L × Config d L) (l : ℕ) :
    stk (pairGlob π ω).2 l = (stk ω.2 l).map π := stk_globRecol π ω.2 l

theorem tw_pairGlob (π : Equiv.Perm (Fin d)) (t : ℝ) (ω : Config d L × Config d L) :
    tw (tlH d L) t (pairGlob π ω).1 (pairGlob π ω).2 = tw (tlH d L) t ω.1 ω.2 := tw_globRecol π t ω.1 ω.2

/-- A vertex that branches off before `c₀` is not moved by the recolouring below `c₀`. -/
theorem recStack_take_of_cpl {u v : List (Fin d)} {m : ℕ} (hm : m < v.length) (h : cpl u v ≤ m) (a b : Fin d) :
    recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) u = u := by
  refine recStack_of_not_inReg _ _ _ fun hin => ?_
  have := le_cpl hin.1 (by omega) hin.2.1
  omega

/-- The recolouring below the vertex of depth `m + 1` of the branch of `v`. -/
theorem getElem?_recStack_take {v : List (Fin d)} {m : ℕ} (hm : m < v.length) {a b : Fin d}
    (ha : v[m]? ≠ some a) (hb : v[m]? ≠ some b) (i : ℕ) :
    (recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) v)[i]? =
      if m + 1 ≤ i then (v[i]?).map (Equiv.swap a b) else v[i]? := by
  have h : InReg (m + 1) (Cat (v.take (m + 1)) a b) v := by
    refine ⟨by omega, rfl, ?_⟩
    unfold Cab
    rw [getLast?_take_succ hm]
    exact ⟨ha, hb⟩
  rw [getElem?_recStack]
  simp only [h, true_and]

/-- The words of the two positions of a pair. -/
def posU (j : ℕ) (ω : Config d L × Config d L) : List (Fin d) := stk ω.1 j

/-- The words of the two positions of a pair. -/
def posV (n : ℕ) (ω : Config d L × Config d L) : List (Fin d) := stk ω.2 n

/-- The recolouring that fixes the first `s + 1` edges of the geodesic from `x_j(w)` to `x_n(w')` and
exchanges the colours `a`, `b` beyond them, if the last fixed edge has another colour. -/
def geoLocFun (j n s : ℕ) (a b : Fin d) (ω : Config d L × Config d L) : Config d L × Config d L :=
  if s + 1 < tdist (posU j ω) (posV n ω) ∧ (geo (posU j ω) (posV n ω))[s]? ≠ some a ∧
      (geo (posU j ω) (posV n ω))[s]? ≠ some b then
    if s < (posU j ω).length - cpl (posU j ω) (posV n ω) then
      pairOut ((posU j ω).length - s - 1) a b ((posU j ω).take ((posU j ω).length - s - 1 + 1)) ω
    else pairRec (cpl (posU j ω) (posV n ω) + (s - ((posU j ω).length - cpl (posU j ω) (posV n ω)))) a b
      ((posV n ω).take (cpl (posU j ω) (posV n ω) + (s - ((posU j ω).length - cpl (posU j ω) (posV n ω))) + 1)) ω
  else ω

/-- What the recolouring does to the two positions. -/
structure GeoRec (u v u' v' : List (Fin d)) (s : ℕ) (a b : Fin d) : Prop where
  lenU : u'.length = u.length
  lenV : v'.length = v.length
  cpl_eq : cpl u' v' = cpl u v
  low : ∀ i ≤ s, (geo u' v')[i]? = (geo u v)[i]?

theorem GeoRec.tdist_eq {u v u' v' : List (Fin d)} {s : ℕ} {a b : Fin d} (h : GeoRec u v u' v' s a b) :
    tdist u' v' = tdist u v := by unfold tdist; rw [h.lenU, h.lenV, h.cpl_eq]

/-- The ascending case. -/
theorem geoRec_out {u v : List (Fin d)} {s : ℕ} {a b : Fin d} (hs : s < u.length - cpl u v)
    (hst : s + 1 < tdist u v) (ha : (geo u v)[s]? ≠ some a) (hb : (geo u v)[s]? ≠ some b) :
    GeoRec u v
      ((recStack (u.length - s - 1 + 1) (Cat (u.take (u.length - s - 1 + 1)) a b) (Equiv.swap a b) u).map
        (Equiv.swap a b))
      ((recStack (u.length - s - 1 + 1) (Cat (u.take (u.length - s - 1 + 1)) a b) (Equiv.swap a b) v).map
        (Equiv.swap a b)) s a b ∧
    (geo ((recStack (u.length - s - 1 + 1) (Cat (u.take (u.length - s - 1 + 1)) a b) (Equiv.swap a b) u).map
        (Equiv.swap a b))
      ((recStack (u.length - s - 1 + 1) (Cat (u.take (u.length - s - 1 + 1)) a b) (Equiv.swap a b) v).map
        (Equiv.swap a b)))[s + 1]? = ((geo u v)[s + 1]?).map (Equiv.swap a b) := by
  obtain ⟨m, hm⟩ : ∃ m, m = u.length - s - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hmu : m < u.length := by omega
  have hcm : cpl u v ≤ m := by omega
  have hsm : u.length - 1 - s = m := by omega
  rw [getElem?_geo_left u v hs, hsm] at ha hb
  have hV := recStack_take_of_cpl (u := v) (v := u) hmu (by rw [cpl_comm]; exact hcm) a b
  have hU := getElem?_recStack_take hmu ha hb
  have hUt := take_recStack (m + 1) (Cat (u.take (m + 1)) a b) (Equiv.swap a b) u
  have hUl := length_recStack (m + 1) (Cat (u.take (m + 1)) a b) (Equiv.swap a b) u
  rw [hV]
  obtain ⟨u', hu'⟩ : ∃ u', u' = recStack (m + 1) (Cat (u.take (m + 1)) a b) (Equiv.swap a b) u := ⟨_, rfl⟩
  rw [← hu'] at hU hUt hUl ⊢
  have hc : cpl u' v = cpl u v := by
    rw [cpl_comm u' v, cpl_comm u v]
    exact cpl_congr_right (m := m + 1) (by rw [cpl_comm]; omega) hUt
  have hσσ : ∀ x : Option (Fin d), (x.map (Equiv.swap a b)).map (Equiv.swap a b) = x := fun x => by
    rw [Option.map_map]
    have : (⇑(Equiv.swap a b) ∘ ⇑(Equiv.swap a b)) = id := by
      funext y; exact congrArg (fun e : Equiv.Perm (Fin d) => e y) (Equiv.swap_swap a b)
    rw [this, Option.map_id, id]
  refine ⟨⟨by rw [List.length_map, hUl], by rw [List.length_map], by rw [cpl_map, hc], fun i hi => ?_⟩, ?_⟩
  · rw [geo_map, List.getElem?_map, getElem?_geo_left u v (by omega),
      getElem?_geo_left u' v (by rw [hUl, hc]; omega), hUl, hU]
    split_ifs with h
    · exact hσσ _
    · have hi' : u.length - 1 - i = m := by omega
      rw [hi']
      cases hx : u[m]? with
      | none => rfl
      | some x =>
        rw [hx] at ha hb
        simp only [Option.map_some]
        rw [Equiv.swap_apply_of_ne_of_ne (fun e => ha (by rw [e])) (fun e => hb (by rw [e]))]
  · rw [geo_map, List.getElem?_map]
    congr 1
    by_cases h : s + 1 < u.length - cpl u v
    · rw [getElem?_geo_left u v h, getElem?_geo_left u' v (by rw [hUl, hc]; exact h), hUl, hU,
        ite_eq_right (by omega)]
    · rw [getElem?_geo_right u v (by omega), getElem?_geo_right u' v (by rw [hUl, hc]; omega), hUl, hc]

/-- The descending case. -/
theorem geoRec_in {u v : List (Fin d)} {s : ℕ} {a b : Fin d} (hs : ¬ s < u.length - cpl u v)
    (hst : s + 1 < tdist u v) (ha : (geo u v)[s]? ≠ some a) (hb : (geo u v)[s]? ≠ some b) {m : ℕ}
    (hm : m = cpl u v + (s - (u.length - cpl u v))) :
    GeoRec u v
      (recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) u)
      (recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) v) s a b ∧
    (geo (recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) u)
      (recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) v))[s + 1]? =
        ((geo u v)[s + 1]?).map (Equiv.swap a b) := by
  have h1 := cpl_le_left u v
  have h2 := cpl_le_right u v
  have ht : tdist u v = u.length + v.length - 2 * cpl u v := rfl
  have hmv : m < v.length := by omega
  rw [getElem?_geo_right u v (by omega), ← hm] at ha hb
  have hU := recStack_take_of_cpl (u := u) (v := v) hmv (by omega) a b
  have hV := getElem?_recStack_take hmv ha hb
  have hVt := take_recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) v
  have hVl := length_recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) v
  rw [hU]
  obtain ⟨v', hv'⟩ : ∃ v', v' = recStack (m + 1) (Cat (v.take (m + 1)) a b) (Equiv.swap a b) v := ⟨_, rfl⟩
  rw [← hv'] at hV hVt hVl ⊢
  have hc : cpl u v' = cpl u v := cpl_congr_right (m := m + 1) (by omega) hVt
  refine ⟨⟨rfl, hVl, hc, fun i hi => ?_⟩, ?_⟩
  · by_cases h : i < u.length - cpl u v
    · rw [getElem?_geo_left u v h, getElem?_geo_left u v' (by rw [hc]; exact h)]
    · rw [getElem?_geo_right u v (by omega), getElem?_geo_right u v' (by rw [hc]; omega), hc, hV,
        ite_eq_right (by omega)]
  · rw [getElem?_geo_right u v (by omega), getElem?_geo_right u v' (by rw [hc]; omega), hc, hV,
      ite_eq_left (by omega)]

section GeoLoc

variable (j n s : ℕ) (a b : Fin d) (ω : Config d L × Config d L)

/-- The condition under which the recolouring is not trivial. -/
def geoOk : Prop :=
  s + 1 < tdist (posU j ω) (posV n ω) ∧ (geo (posU j ω) (posV n ω))[s]? ≠ some a ∧
    (geo (posU j ω) (posV n ω))[s]? ≠ some b

theorem geoLocFun_of_not_ok (h : ¬ geoOk j n s a b ω) : geoLocFun j n s a b ω = ω := ite_eq_right h

theorem geoLocFun_out (h : geoOk j n s a b ω) (hs : s < (posU j ω).length - cpl (posU j ω) (posV n ω)) :
    geoLocFun j n s a b ω =
      pairOut ((posU j ω).length - s - 1) a b ((posU j ω).take ((posU j ω).length - s - 1 + 1)) ω := by
  unfold geoLocFun
  rw [ite_eq_left (show _ ∧ _ ∧ _ from h), ite_eq_left hs]

theorem geoLocFun_in (h : geoOk j n s a b ω) (hs : ¬ s < (posU j ω).length - cpl (posU j ω) (posV n ω)) :
    geoLocFun j n s a b ω =
      pairRec (cpl (posU j ω) (posV n ω) + (s - ((posU j ω).length - cpl (posU j ω) (posV n ω)))) a b
        ((posV n ω).take
          (cpl (posU j ω) (posV n ω) + (s - ((posU j ω).length - cpl (posU j ω) (posV n ω))) + 1)) ω := by
  unfold geoLocFun
  rw [ite_eq_left (show _ ∧ _ ∧ _ from h), ite_eq_right hs]

/-- The recolouring fixes the first `s + 1` edges of the geodesic and exchanges `a`, `b` on the next. -/
theorem geoLocFun_spec :
    GeoRec (posU j ω) (posV n ω) (posU j (geoLocFun j n s a b ω)) (posV n (geoLocFun j n s a b ω)) s a b ∧
      (geoOk j n s a b ω → (geo (posU j (geoLocFun j n s a b ω)) (posV n (geoLocFun j n s a b ω)))[s + 1]? =
        ((geo (posU j ω) (posV n ω))[s + 1]?).map (Equiv.swap a b)) := by
  by_cases h : geoOk j n s a b ω
  · by_cases hs : s < (posU j ω).length - cpl (posU j ω) (posV n ω)
    · have h1 := geoRec_out hs h.1 h.2.1 h.2.2
      rw [geoLocFun_out j n s a b ω h hs]
      have eU : ∀ m c₀, posU j (pairOut m a b c₀ ω) =
          (recStack (m + 1) (Cat c₀ a b) (Equiv.swap a b) (posU j ω)).map (Equiv.swap a b) := fun m c₀ => by
        unfold posU pairOut; rw [stk_pairGlob_fst, stk_pairRec_fst]
      have eV : ∀ m c₀, posV n (pairOut m a b c₀ ω) =
          (recStack (m + 1) (Cat c₀ a b) (Equiv.swap a b) (posV n ω)).map (Equiv.swap a b) := fun m c₀ => by
        unfold posV pairOut; rw [stk_pairGlob_snd, stk_pairRec_snd]
      rw [eU, eV]
      exact ⟨h1.1, fun _ => h1.2⟩
    · have h1 := geoRec_in hs h.1 h.2.1 h.2.2 rfl
      rw [geoLocFun_in j n s a b ω h hs]
      have eU : ∀ m c₀, posU j (pairRec m a b c₀ ω) =
          recStack (m + 1) (Cat c₀ a b) (Equiv.swap a b) (posU j ω) := fun m c₀ => stk_pairRec_fst m a b c₀ ω j
      have eV : ∀ m c₀, posV n (pairRec m a b c₀ ω) =
          recStack (m + 1) (Cat c₀ a b) (Equiv.swap a b) (posV n ω) := fun m c₀ => stk_pairRec_snd m a b c₀ ω n
      rw [eU, eV]
      exact ⟨h1.1, fun _ => h1.2⟩
  · rw [geoLocFun_of_not_ok j n s a b ω h]
    exact ⟨⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun h' => absurd h' h⟩

theorem geoOk_geoLocFun : geoOk j n s a b (geoLocFun j n s a b ω) ↔ geoOk j n s a b ω := by
  have h := (geoLocFun_spec j n s a b ω).1
  unfold geoOk
  rw [h.tdist_eq, h.low s le_rfl]

theorem tw_geoLocFun (t : ℝ) :
    tw (tlH d L) t (geoLocFun j n s a b ω).1 (geoLocFun j n s a b ω).2 = tw (tlH d L) t ω.1 ω.2 := by
  by_cases h : geoOk j n s a b ω
  · by_cases hs : s < (posU j ω).length - cpl (posU j ω) (posV n ω)
    · rw [geoLocFun_out j n s a b ω h hs, pairOut, tw_pairGlob, tw_pairRec]
    · rw [geoLocFun_in j n s a b ω h hs, tw_pairRec]
  · rw [geoLocFun_of_not_ok j n s a b ω h]

end GeoLoc

theorem geoLocFun_injective (j n s : ℕ) (a b : Fin d) :
    Function.Injective (geoLocFun (d := d) (L := L) j n s a b) := by
  intro ω₁ ω₂ e
  -- the data that select the case are the same
  have r₁ := (geoLocFun_spec j n s a b ω₁).1
  have r₂ := (geoLocFun_spec j n s a b ω₂).1
  have ok₁ := geoOk_geoLocFun j n s a b ω₁
  have ok₂ := geoOk_geoLocFun j n s a b ω₂
  rw [e] at r₁ ok₁
  have hlen : (posU j ω₁).length = (posU j ω₂).length := r₁.lenU.symm.trans r₂.lenU
  have hcpl : cpl (posU j ω₁) (posV n ω₁) = cpl (posU j ω₂) (posV n ω₂) := r₁.cpl_eq.symm.trans r₂.cpl_eq
  by_cases h₁ : geoOk j n s a b ω₁
  · have h₂ : geoOk j n s a b ω₂ := ok₂.1 (ok₁.2 h₁)
    by_cases hs : s < (posU j ω₁).length - cpl (posU j ω₁) (posV n ω₁)
    · have hs₂ : s < (posU j ω₂).length - cpl (posU j ω₂) (posV n ω₂) := by rw [← hlen, ← hcpl]; exact hs
      rw [geoLocFun_out j n s a b ω₁ h₁ hs, geoLocFun_out j n s a b ω₂ h₂ hs₂, ← hlen] at e
      obtain ⟨m, hm⟩ : ∃ m, m = (posU j ω₁).length - s - 1 := ⟨_, rfl⟩
      rw [← hm] at e
      -- the vertices below which nothing changes agree
      have hc : (posU j ω₁).take (m + 1) = (posU j ω₂).take (m + 1) := by
        have e1 := congrArg (fun x => posU j (pairGlob (Equiv.swap a b) x)) e
        have e2 : ∀ (ω : Config d L × Config d L) c₀, posU j (pairGlob (Equiv.swap a b) (pairOut m a b c₀ ω)) =
            recStack (m + 1) (Cat c₀ a b) (Equiv.swap a b) (posU j ω) := fun ω c₀ => by
          have e3 : pairGlob (Equiv.swap a b) (pairOut m a b c₀ ω) = pairRec m a b c₀ ω :=
            Prod.ext (globRecol_swap_swap a b _) (globRecol_swap_swap a b _)
          rw [e3]; exact stk_pairRec_fst m a b c₀ ω j
        simp only [e2] at e1
        have e4 := congrArg (List.take (m + 1)) e1
        rwa [take_recStack, take_recStack] at e4
      rw [← hc] at e
      have := congrArg (fun x => pairRec m a b ((posU j ω₁).take (m + 1)) (pairGlob (Equiv.swap a b) x)) e
      simpa only [pairOut_inv] using this
    · have hs₂ : ¬ s < (posU j ω₂).length - cpl (posU j ω₂) (posV n ω₂) := by rw [← hlen, ← hcpl]; exact hs
      rw [geoLocFun_in j n s a b ω₁ h₁ hs, geoLocFun_in j n s a b ω₂ h₂ hs₂, ← hlen, ← hcpl] at e
      obtain ⟨m, hm⟩ : ∃ m, m = cpl (posU j ω₁) (posV n ω₁) +
        (s - ((posU j ω₁).length - cpl (posU j ω₁) (posV n ω₁))) := ⟨_, rfl⟩
      rw [← hm] at e
      have hc : (posV n ω₁).take (m + 1) = (posV n ω₂).take (m + 1) := by
        have e1 := congrArg (fun x => (posV n x).take (m + 1)) e
        have e2 : ∀ (ω : Config d L × Config d L) c₀, (posV n (pairRec m a b c₀ ω)).take (m + 1) =
            (posV n ω).take (m + 1) := fun ω c₀ => by
          unfold posV; rw [stk_pairRec_snd, take_recStack]
        simpa only [e2] using e1
      rw [← hc] at e
      have := congrArg (pairRec m a b ((posV n ω₁).take (m + 1))) e
      simpa only [pairRec_pairRec] using this
  · have h₂ : ¬ geoOk j n s a b ω₂ := fun h => h₁ (ok₁.1 (ok₂.2 h))
    rwa [geoLocFun_of_not_ok j n s a b ω₁ h₁, geoLocFun_of_not_ok j n s a b ω₂ h₂] at e

/-- The recolouring as a bijection. -/
def geoLoc (j n s : ℕ) (a b : Fin d) : Equiv.Perm (Config d L × Config d L) :=
  Equiv.ofBijective (geoLocFun j n s a b) (Finite.injective_iff_bijective.1 (geoLocFun_injective j n s a b))

/-- **The geodesic from `x_j(w)` to `x_n(w')`** with the two-measurement weight, as a branch whose colours are
free along its whole length. -/
def geoBranch (d L j n : ℕ) (t : ℝ) : Branch d (Config d L × Config d L) where
  P := fun ω => tw (tlH d L) t ω.1 ω.2 / (d : ℝ) ^ L
  y := fun ω => geo (posU j ω) (posV n ω)
  kk := fun _ => 0
  ll := fun ω => tdist (posU j ω) (posV n ω)
  loc := fun s a b => geoLoc j n s a b
  glob := fun π => pairGlob π
  P_nonneg := fun ω => div_nonneg (tw_nonneg _ _ _ _) (by positivity)
  reduced := fun ω => reduced_geo (reduced_stk ω.1 j) (reduced_stk ω.2 n)
  ll_le := fun ω => (length_geo _ _).ge
  loc_P := fun s a b ω => by
    show tw (tlH d L) t (geoLocFun j n s a b ω).1 (geoLocFun j n s a b ω).2 / (d : ℝ) ^ L = _
    rw [tw_geoLocFun]
  loc_kk := fun _ _ _ _ => rfl
  loc_ll := fun s a b ω => (geoLocFun_spec j n s a b ω).1.tdist_eq
  loc_take := fun s a b ω => by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with h
    · exact (geoLocFun_spec j n s a b ω).1.low i (by omega)
    · rfl
  loc_get := fun s a b ω _ h2 ha hb => (geoLocFun_spec j n s a b ω).2 ⟨h2, ha, hb⟩
  glob_P := fun π ω => by
    show tw (tlH d L) t (globRecol π ω.1) (globRecol π ω.2) / (d : ℝ) ^ L = _
    rw [tw_globRecol]
  glob_kk := fun _ _ => rfl
  glob_ll := fun π ω => by
    show tdist (posU j (pairGlob π ω)) (posV n (pairGlob π ω)) = _
    unfold posU posV tdist
    rw [stk_pairGlob_fst, stk_pairGlob_snd, cpl_map, List.length_map, List.length_map]
  glob_y := fun π ω => by
    show geo (posU j (pairGlob π ω)) (posV n (pairGlob π ω)) = _
    unfold posU posV
    rw [stk_pairGlob_fst, stk_pairGlob_snd, geo_map]

/-! ### The conditional law of the charge -/

section Law

variable [NeZero d]

/-- A finite word as a sequence. -/
def ext {M : ℕ} (c : Fin M → Fin d) (i : ℕ) : Fin d := if h : i < M then c ⟨i, h⟩ else 0

lemma ext_tail {M : ℕ} (c : Fin (M + 1) → Fin d) (i : ℕ) : ext (Fin.tail c) i = ext c (i + 1) := by
  unfold ext Fin.tail
  by_cases h : i < M
  · rw [dite_eq_left h, dite_eq_left (by omega)]; rfl
  · rw [dite_eq_right h, dite_eq_right (by omega)]

omit [NeZero d] in
lemma statW_eq_prod (e : ℕ → Fin d) (M : ℕ) :
    statW d e (M + 1) = 1 / d * ∏ i ∈ range M, Colour.tr (e i) (e (i + 1)) := by
  induction M with
  | zero => simp [statW]
  | succ M ih =>
    rw [statW, ih, Finset.prod_range_succ, Colour.tr]
    by_cases h : e (M + 1) = e M
    · rw [ite_eq_left h, ite_eq_left h.symm]; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring

lemma cw_eq_prod (M : ℕ) : ∀ (a : Fin d) (c : Fin (M + 1) → Fin d),
    Colour.cw (M + 1) a c = Colour.tr a (c 0) * ∏ i ∈ range M, Colour.tr (ext c i) (ext c (i + 1)) := by
  induction M with
  | zero => intro a c; simp [Colour.cw]
  | succ M ih =>
    intro a c
    rw [Colour.cw, ih, Finset.prod_range_succ']
    simp only [ext_tail]
    have h0 : ext c 0 = c 0 := by unfold ext; rw [dite_eq_left (by omega)]; rfl
    have h1 : ext c (0 + 1) = Fin.tail c 0 := by unfold ext; rw [dite_eq_left (by omega)]; rfl
    rw [h0, h1]; ring

/-- The two descriptions of the stationary colour chain agree. -/
lemma sum_cw_eq_statW (hd : 2 ≤ d) (M : ℕ) (c : Fin M → Fin d) :
    1 / (d : ℝ) * ∑ a, Colour.cw M a c = statW d (ext c) M := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  cases M with
  | zero => simp [Colour.cw, statW, hd0]
  | succ M =>
    simp only [cw_eq_prod]
    rw [← Finset.sum_mul, statW_eq_prod]
    have h : ∑ a, Colour.tr a (c 0) = 1 := by
      simp only [Colour.tr_comm _ (c 0)]; exact Colour.sum_tr hd (c 0)
    rw [h, one_mul]

lemma cE_eq_sum_statW (hd : 2 ≤ d) (M : ℕ) (F : (Fin M → Fin d) → ℂ) :
    Colour.cE M F = ∑ c, (statW d (ext c) M : ℂ) * F c := by
  unfold Colour.cE
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_cw_eq_statW hd, ← Finset.sum_mul]
  push_cast; ring

/-- The sum over all words of a function times the indicator of the word is the value at the word read
along the branch. -/
lemma Branch.sum_mul_word {Ω : Type*} [Fintype Ω] (B : Branch d Ω) {M : ℕ} {ω : Ω} (h : M ≤ (B.y ω).length)
    (F : (Fin M → Fin d) → ℂ) :
    ∑ c : Fin M → Fin d, F c * (B.word 0 M (ext c) ω : ℂ) =
      F fun i : Fin M => (B.y ω)[(i : ℕ)]'(lt_of_lt_of_le i.2 h) := by
  obtain ⟨e, he⟩ : ∃ e : Fin M → Fin d, e = fun i : Fin M => (B.y ω)[(i : ℕ)]'(lt_of_lt_of_le i.2 h) := ⟨_, rfl⟩
  have hw : ∀ c : Fin M → Fin d, B.word 0 M (ext c) ω = if c = e then 1 else 0 := fun c => by
    unfold Branch.word
    rw [← Fin.prod_univ_eq_prod_range (fun i => lv (ind (ext c i)) (B.y ω) (0 + i)) M]
    have h1 : ∀ i : Fin M, lv (ind (ext c i)) (B.y ω) (0 + i) = if e i = c i then 1 else 0 := fun i => by
      rw [zero_add, lv_of_lt (lt_of_lt_of_le i.2 h), ind, he]
      unfold ext; rw [dite_eq_left i.2]
    simp only [h1]
    by_cases hc : c = e
    · rw [ite_eq_left hc, hc]; simp
    · rw [ite_eq_right hc]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (Ne.symm hi))
  rw [← he, Finset.sum_eq_single e]
  · rw [hw, ite_eq_left rfl]; simp
  · intro c _ hc; rw [hw, ite_eq_right hc]; simp
  · intro h'; exact absurd (Finset.mem_univ e) h'

/-- **lem:colour-chain, the conditional law**: given coarse data on which the branch has `M` free colours, the
word of these colours is a stationary colour chain. -/
theorem Branch.sum_law {Ω : Type*} [Fintype Ω] (B : Branch d Ω) (hd : 2 ≤ d) {T : Ω → ℝ} (hT : B.Coarse T) (M : ℕ)
    (hsupp : ∀ ω, T ω ≠ 0 → B.kk ω = 0 ∧ B.ll ω = M) (G : Ω → ℂ) (F : (Fin M → Fin d) → ℂ)
    (hG : ∀ ω (h : M ≤ (B.y ω).length), T ω ≠ 0 → G ω = F fun i : Fin M => (B.y ω)[(i : ℕ)]'(lt_of_lt_of_le i.2 h)) :
    ∑ ω, ((B.P ω * T ω : ℝ) : ℂ) * G ω = Colour.cE M F * ((∑ ω, B.P ω * T ω : ℝ) : ℂ) := by
  have h1 : ∀ ω, ((B.P ω * T ω : ℝ) : ℂ) * G ω =
      ∑ c : Fin M → Fin d, F c * ((B.P ω * T ω * B.word 0 M (ext c) ω : ℝ) : ℂ) := fun ω => by
    by_cases h0 : T ω = 0
    · simp [h0]
    · have hl : M ≤ (B.y ω).length := by rw [← (hsupp ω h0).2]; exact B.ll_le ω
      rw [hG ω hl h0, ← B.sum_mul_word hl F, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by push_cast; ring
  simp only [h1]
  rw [Finset.sum_comm, cE_eq_sum_statW hd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, ← Complex.ofReal_sum,
    B.sum_word hd hT 0 (ext c) M fun ω hω => ⟨(hsupp ω hω).1.le, by rw [(hsupp ω hω).2]; omega⟩]
  push_cast; ring

/-- The mean of a complex function over pairs of configurations. -/
def pairC (t : ℝ) (F : Config d L → Config d L → ℂ) : ℂ :=
  (∑ w, ∑ w', (tw (tlH d L) t w w' : ℂ) * F w w') / (d : ℂ) ^ L

/-- **The law of the charge between two cuts** (lem:colour-chain): given the distance `M` of the two positions, the
charge `F(x'_n) - F(x_j)` has the law of `± S_M`, the alternating sum along the stationary colour chain. -/
theorem pairC_cut_law (hd : 2 ≤ d) (q : Fin d → ℝ) {j : ℕ} (hj : j ≤ L) (n : ℕ) (t : ℝ) (f : ℝ → ℂ) :
    pairC (d := d) (L := L) t (fun w w' => f (altSum q (stk w' n) - altSum q (stk w j))) =
      pairC (d := d) (L := L) t (fun w w' => Colour.cE (tdist (stk w j) (stk w' n))
        (fun c => f ((-1) ^ (j + 1) * Colour.Sm q _ c))) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, B = geoBranch d L j n t := ⟨_, rfl⟩
  have hbr : ∀ f : Config d L × Config d L → ℂ, pairC t (fun w w' => f (w, w')) = ∑ ω, (B.P ω : ℂ) * f ω := by
    intro f
    unfold pairC
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [hB]
    show _ = ((tw (tlH d L) t w w' / (d : ℝ) ^ L : ℝ) : ℂ) * f (w, w')
    push_cast; ring
  have hll : ∀ ω, B.ll ω ≤ j + n := by
    intro ω
    rw [hB]
    show tdist (stk ω.1 j) (stk ω.2 n) ≤ j + n
    have h1 := length_stk_le ω.1 j
    have h2 := length_stk_le ω.2 n
    unfold tdist; omega
  have hM : ∀ ω, (1 : ℂ) = ∑ M ∈ range (j + n + 1), ((if B.ll ω = M then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    intro ω
    rw [← Complex.ofReal_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le (hll ω)))]
    simp
  have hsplit : ∀ G : Config d L × Config d L → ℂ, ∑ ω, (B.P ω : ℂ) * G ω =
      ∑ M ∈ range (j + n + 1), ∑ ω, ((B.P ω * (if B.ll ω = M then (1 : ℝ) else 0) : ℝ) : ℂ) * G ω := fun G => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    conv_lhs => rw [← mul_one (B.P ω : ℂ), hM ω, Finset.mul_sum]
    exact Finset.sum_congr rfl fun M _ => by push_cast; ring
  rw [hbr fun ω => f (altSum q (stk ω.2 n) - altSum q (stk ω.1 j)),
    hbr fun ω => Colour.cE (tdist (stk ω.1 j) (stk ω.2 n)) (fun c => f ((-1) ^ (j + 1) * Colour.Sm q _ c)),
    hsplit, hsplit]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hT : B.Coarse fun ω => if B.ll ω = M then (1 : ℝ) else 0 :=
    ⟨fun s a b ω => by simp only [B.loc_ll], fun π ω => by simp only [B.glob_ll]⟩
  have hkk : ∀ ω, B.kk ω = 0 := fun ω => by rw [hB]; rfl
  have hlM : ∀ ω, (if B.ll ω = M then (1 : ℝ) else 0) ≠ 0 → B.ll ω = M := fun ω h => by
    by_contra h'; exact h (ite_eq_right h')
  rw [B.sum_law hd hT M (fun ω hω => ⟨hkk ω, hlM ω hω⟩) _
    (fun c => f ((-1) ^ (j + 1) * Colour.Sm q M c)) fun ω hl hω => ?_]
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : B.ll ω = M
    · subst h
      have : tdist (stk ω.1 j) (stk ω.2 n) = B.ll ω := by rw [hB]; rfl
      rw [this]; ring
    · rw [ite_eq_right h]; simp
  · -- the charge is read off the colours
    have hMω : tdist (stk ω.1 j) (stk ω.2 n) = M := by rw [← hlM ω hω, hB]; rfl
    rw [altSum_sub_eq_geo, neg_one_pow_length_stk ω.1 hj, hMω]
    refine congrArg f ?_
    unfold Colour.Sm Colour.sg
    rw [← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i * lv q (geo (stk ω.1 j) (stk ω.2 n)) i) M,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy : B.y ω = geo (stk ω.1 j) (stk ω.2 n) := by rw [hB]; rfl
    have hi : (i : ℕ) < (geo (stk ω.1 j) (stk ω.2 n)).length := by rw [length_geo, hMω]; exact i.2
    rw [lv_of_lt hi]
    simp only [hy]
    rw [pow_succ, pow_succ]; ring

/-- Real functions of the charge between two cuts. -/
theorem pairAvg_cut_law (hd : 2 ≤ d) (q : Fin d → ℝ) {j : ℕ} (hj : j ≤ L) (n : ℕ) (t : ℝ) (f : ℝ → ℝ) :
    pairAvg (d := d) (L := L) t (fun w w' => f (altSum q (stk w' n) - altSum q (stk w j))) =
      pairAvg (d := d) (L := L) t (fun w w' => Colour.cER (tdist (stk w j) (stk w' n))
        (fun c => f ((-1) ^ (j + 1) * Colour.Sm q _ c))) := by
  have h := pairC_cut_law (L := L) hd q hj n t fun x => (f x : ℂ)
  have e : ∀ F : Config d L → Config d L → ℝ, pairC t (fun w w' => (F w w' : ℂ)) = ((pairAvg t F : ℝ) : ℂ) := by
    intro F; unfold pairC pairAvg; push_cast; rfl
  simp only [Colour.cE_ofReal] at h
  rw [e, e] at h
  exact Complex.ofReal_injective h

/-- **lem:colour-chain, eq:colour-variance**, for the cut `j` at time `0` and the cut `n` at time `t`:
`E_{p_t}[(F(x'_n) - F(x_j))²] = χ E_{p_t}[g(dist(x_j, x'_n))]`. -/
theorem pairAvg_cut_sq_eq (hd : 2 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) {j : ℕ} (hj : j ≤ L) (n : ℕ) (t : ℝ) :
    pairAvg (d := d) (L := L) t (fun w w' => (altSum q (stk w' n) - altSum q (stk w j)) ^ 2) =
      chi q * pairAvg (d := d) (L := L) t (fun w w' => Colour.gl d (tdist (stk w j) (stk w' n))) := by
  rw [pairAvg_cut_law hd q hj n t fun x => x ^ 2, ← pairAvg_mul_left]
  congr 1; funext w w'
  rw [← Colour.cER_Sm_sq q hd hq]
  congr 1; funext c
  rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
  norm_num

end Law

end Kpz.Singlet
