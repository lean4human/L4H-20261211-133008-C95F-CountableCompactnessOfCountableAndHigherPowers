import Mathlib
import Target

/-- The subspace of free (non-principal) ultrafilters on \`ℕ\`. -/
private abbrev FreeU := { p : Ultrafilter ℕ // ∀ n : ℕ, p ≠ pure n }

private lemma isTopologicalBasis_ultrafilter :
    TopologicalSpace.IsTopologicalBasis (ultrafilterBasis ℕ) :=
  ultrafilterBasis_is_basis

private lemma isClosed_freeU : IsClosed { p : Ultrafilter ℕ | ∀ n : ℕ, p ≠ pure n } := by
  have h : { p : Ultrafilter ℕ | ∀ n : ℕ, p ≠ pure n } =
      (⋃ n : ℕ, { u : Ultrafilter ℕ | ({n} : Set ℕ) ∈ u })ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro hp n hmem
      apply hp n
      ext s
      constructor
      · intro hs
        by_contra hn
        have hdisj : ({n} : Set ℕ) ∩ s = ∅ := by
          ext m
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro rfl hms
          exact hn hms
        have hempty : (∅ : Set ℕ) ∈ p := hdisj ▸ Filter.inter_mem hmem hs
        exact p.empty_notMem hempty
      · intro hs
        exact Filter.mem_of_superset hmem (Set.singleton_subset_iff.mpr hs)
    · intro hp n hEq
      subst hEq
      exact hp n (Set.mem_singleton n)
  rw [h]
  exact (isOpen_iUnion fun n => ultrafilter_isOpen_basic {n}).isClosed_compl

private instance : CompactSpace FreeU :=
  isCompact_iff_compactSpace.mp isClosed_freeU.isCompact

private instance : BaireSpace FreeU :=
  BaireSpace.of_t2Space_locallyCompactSpace

private lemma mem_bind_iff_c95f (q : Ultrafilter ℕ) (x : ℕ → Ultrafilter ℕ) (s : Set ℕ) :
    s ∈ q.bind x ↔ { n : ℕ | s ∈ x n } ∈ q := Iff.rfl

private lemma free_le_atTop (p : FreeU) : (p.1 : Filter ℕ) ≤ Filter.atTop := by
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨N, hN⟩
  have hfin : (sᶜ : Set ℕ).Finite := by
    apply (Set.finite_lt_nat N).subset
    intro n hn
    by_contra hge
    exact hn (hN n (Nat.le_of_not_lt hge))
  by_contra hnot
  have hcompl : sᶜ ∈ p.1 := Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hex : ∀ F : Finset ℕ, (↑F : Set ℕ) ∈ p.1 → ∃ n ∈ F, ({n} : Set ℕ) ∈ p.1 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro hmem
      simp only [Finset.coe_empty] at hmem
      exact absurd hmem p.1.empty_notMem
    | @insert a t ha ih =>
      intro hmem
      rw [Finset.coe_insert, Set.insert_eq] at hmem
      rcases Ultrafilter.union_mem_iff.mp hmem with ha' | ht'
      · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
      · rcases ih ht' with ⟨n, hnt, hn⟩
        exact ⟨n, Finset.mem_insert_of_mem hnt, hn⟩
  have hFmem : (↑hfin.toFinset : Set ℕ) ∈ p.1 := by
    simpa [Set.Finite.coe_toFinset] using hcompl
  rcases hex hfin.toFinset hFmem with ⟨n, _, hsing⟩
  apply p.2 n
  ext u
  constructor
  · intro hu
    by_contra hn
    have hdisj : ({n} : Set ℕ) ∩ u = ∅ := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl hmu
      exact hn hmu
    exact p.1.empty_notMem (hdisj ▸ Filter.inter_mem hsing hu)
  · intro hu
    exact Filter.mem_of_superset hsing (Set.singleton_subset_iff.mpr hu)

private lemma le_atTop_free {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ Filter.atTop) (n : ℕ) :
    q ≠ pure n := by
  intro hEq
  subst hEq
  have hmem : Set.Ici (n + 1) ∈ (pure n : Ultrafilter ℕ) :=
    hq (Filter.Ici_mem_atTop (n + 1))
  have : n + 1 ≤ n := hmem
  omega

private lemma exists_freeU_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    ∃ q : FreeU, A ∈ q.1 := by
  have hne : (Filter.principal A ⊓ Filter.atTop).NeBot := by
    rw [inf_comm, Filter.inf_principal_neBot_iff]
    intro s hs
    rw [Filter.mem_atTop_sets] at hs
    rcases hs with ⟨N, hN⟩
    have hsub : (A \ Set.Iio N).Nonempty := (hA.sdiff (Set.finite_lt_nat N)).nonempty
    rcases hsub with ⟨n, hnA, hnN⟩
    exact ⟨n, hN n (Nat.le_of_not_lt hnN), hnA⟩
  let q := Ultrafilter.of (Filter.principal A ⊓ Filter.atTop)
  have hqle : (q : Filter ℕ) ≤ Filter.principal A ⊓ Filter.atTop := Ultrafilter.of_le _
  have hqAt : (q : Filter ℕ) ≤ Filter.atTop := hqle.trans inf_le_right
  have hqA : A ∈ q := (hqle.trans inf_le_left) (Filter.mem_principal_self A)
  exact ⟨⟨q, le_atTop_free hqAt⟩, hqA⟩

private lemma freeU_nonempty : Nonempty FreeU :=
  let ⟨q, _⟩ := exists_freeU_of_infinite Set.infinite_univ
  ⟨q⟩

private lemma freeU_no_isolated (p : FreeU) : ¬ IsOpen ({p} : Set FreeU) := by
  intro hopen
  rw [isOpen_induced_iff] at hopen
  rcases hopen with ⟨U, hUopen, hUeq⟩
  have hpU : p.1 ∈ U := by
    have : p ∈ (Subtype.val ⁻¹' U : Set FreeU) := by rw [hUeq]; exact rfl
    exact this
  have hmem : U ∈ nhds p.1 := hUopen.mem_nhds hpU
  rw [isTopologicalBasis_ultrafilter.mem_nhds_iff] at hmem
  rcases hmem with ⟨_, ⟨A, rfl⟩, hpA, hAU⟩
  have hAinf : A.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hcompl : Aᶜ ∈ Filter.atTop := by
      rw [Filter.mem_atTop_sets]
      rcases hfin.bddAbove with ⟨N, hN⟩
      exact ⟨N + 1, fun n hn hnA => by have := hN hnA; omega⟩
    have : Aᶜ ∈ p.1 := free_le_atTop p hcompl
    exact p.1.empty_notMem (by rw [← Set.inter_compl_self A]; exact Filter.inter_mem hpA this)
  let e : ℕ ↪ A := hAinf.natEmbedding
  let A1 : Set ℕ := Set.range (fun k => (e (2 * k)).1)
  let A2 : Set ℕ := Set.range (fun k => (e (2 * k + 1)).1)
  have hA1inf : A1.Infinite := Set.infinite_range_of_injective (fun a b h => by
    have := e.injective (Subtype.ext h); omega)
  have hA2inf : A2.Infinite := Set.infinite_range_of_injective (fun a b h => by
    have := e.injective (Subtype.ext h); omega)
  rcases exists_freeU_of_infinite hA1inf with ⟨q1, hq1⟩
  rcases exists_freeU_of_infinite hA2inf with ⟨q2, hq2⟩
  have hA1sub : A1 ⊆ A := by rintro _ ⟨k, rfl⟩; exact (e (2 * k)).2
  have hA2sub : A2 ⊆ A := by rintro _ ⟨k, rfl⟩; exact (e (2 * k + 1)).2
  have hq1U : q1 ∈ ({p} : Set FreeU) := by
    rw [← hUeq]; exact hAU (Filter.mem_of_superset hq1 hA1sub)
  have hq2U : q2 ∈ ({p} : Set FreeU) := by
    rw [← hUeq]; exact hAU (Filter.mem_of_superset hq2 hA2sub)
  have hqeq : q1 = q2 := by
    rw [Set.mem_singleton_iff.mp hq1U, Set.mem_singleton_iff.mp hq2U]
  have hdisj : A1 ∩ A2 = ∅ := by
    ext x
    simp only [A1, A2, Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨a, rfl⟩ ⟨b, hb⟩
    have := e.injective (Subtype.ext hb); omega
  have : (∅ : Set ℕ) ∈ q1.1 := hdisj ▸ Filter.inter_mem hq1 (hqeq ▸ hq2)
  exact q1.1.empty_notMem this

private lemma not_countable_freeU : ¬ Countable FreeU := by
  intro hcnt
  have : Countable FreeU := hcnt
  have hopen : ∀ p : FreeU, IsOpen (({p} : Set FreeU)ᶜ) := fun p => isClosed_singleton.isOpen_compl
  have hdense : ∀ p : FreeU, Dense (({p} : Set FreeU)ᶜ) := by
    intro p
    rw [dense_iff_inter_open]
    intro U hUopen hUne
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : U ⊆ {p} := by
      intro x hx
      by_contra hxp
      have : x ∈ U ∩ ({p} : Set FreeU)ᶜ := ⟨hx, hxp⟩
      rw [hdisj] at this; exact this
    rcases hUne with ⟨x, hx⟩
    have hxp : x = p := Set.mem_singleton_iff.mp (hsub hx)
    have hUeq : U = {p} :=
      Set.Subset.antisymm hsub (by rw [← hxp]; exact Set.singleton_subset_iff.mpr hx)
    exact freeU_no_isolated p (hUeq ▸ hUopen)
  have hd : Dense (⋂ p : FreeU, ({p} : Set FreeU)ᶜ) := dense_iInter_of_isOpen hopen hdense
  have hempty : (⋂ p : FreeU, ({p} : Set FreeU)ᶜ) = ∅ := by
    ext p; simp
  rw [hempty] at hd
  have : Nonempty FreeU := freeU_nonempty
  rcases hd.nonempty with ⟨p, hp⟩
  exact hp

private lemma tendsto_bind_c95f (q : Ultrafilter ℕ) (x : ℕ → Ultrafilter ℕ) :
    Filter.Tendsto x (q : Filter ℕ) (nhds (q.bind x)) := by
  intro U hU
  rw [isTopologicalBasis_ultrafilter.mem_nhds_iff] at hU
  rcases hU with ⟨_, ⟨s, rfl⟩, hs, hsU⟩
  exact Filter.mem_of_superset hs (fun n hn => hsU hn)

private lemma continuous_bind_c95f (x : ℕ → Ultrafilter ℕ) :
    Continuous (fun q : Ultrafilter ℕ => q.bind x) := by
  rw [isTopologicalBasis_ultrafilter.continuous_iff]
  rintro _ ⟨s, rfl⟩
  exact ultrafilter_isOpen_basic { n : ℕ | s ∈ x n }

private lemma bad_set_open_dense (p : FreeU) (x : ℕ → Ultrafilter ℕ) (hx : ∀ n, x n ≠ p.1) :
    IsOpen { q : FreeU | q.1.bind x ≠ p.1 } ∧ Dense { q : FreeU | q.1.bind x ≠ p.1 } := by
  have hclosed : IsClosed { q : FreeU | q.1.bind x = p.1 } :=
    isClosed_singleton.preimage ((continuous_bind_c95f x).comp continuous_subtype_val)
  refine ⟨hclosed.isOpen_compl, ?_⟩
  rw [dense_iff_inter_open]
  intro U hUopen hUne
  by_contra hnone
  rw [Set.not_nonempty_iff_eq_empty] at hnone
  rcases hUne with ⟨q0, hq0U⟩
  rw [isOpen_induced_iff] at hUopen
  rcases hUopen with ⟨V, hVopen, rfl⟩
  have hVmem : V ∈ nhds q0.1 := hVopen.mem_nhds hq0U
  rw [isTopologicalBasis_ultrafilter.mem_nhds_iff] at hVmem
  rcases hVmem with ⟨_, ⟨A, rfl⟩, hq0A, hAV⟩
  have hAinf : A.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hcompl : Aᶜ ∈ Filter.atTop := by
      rw [Filter.mem_atTop_sets]
      rcases hfin.bddAbove with ⟨N, hN⟩
      exact ⟨N + 1, fun n hn hnA => by have := hN hnA; omega⟩
    exact q0.1.empty_notMem (by
      rw [← Set.inter_compl_self A]; exact Filter.inter_mem hq0A (free_le_atTop q0 hcompl))
  have hAllEq : ∀ q : FreeU, A ∈ q.1 → q.1.bind x = p.1 := by
    intro q hqA
    by_contra hne
    have : q ∈ (Subtype.val ⁻¹' V) ∩ { q : FreeU | q.1.bind x ≠ p.1 } := ⟨hAV hqA, hne⟩
    rw [hnone] at this; exact this
  have hFinBad : ∀ S : Set ℕ, S ∈ p.1 → (A ∩ { n : ℕ | S ∉ x n }).Finite := by
    intro S hSp
    by_contra hInf
    have hInf' : (A ∩ { n : ℕ | S ∉ x n }).Infinite := hInf
    rcases exists_freeU_of_infinite hInf' with ⟨q, hq⟩
    have hqA : A ∈ q.1 := Filter.mem_of_superset hq Set.inter_subset_left
    have hqBad : { n : ℕ | S ∉ x n } ∈ q.1 := Filter.mem_of_superset hq Set.inter_subset_right
    have hEq : q.1.bind x = p.1 := hAllEq q hqA
    have hGood : { n : ℕ | S ∈ x n } ∈ q.1 := by
      rw [← mem_bind_iff_c95f, hEq]
      exact hSp
    have hdisj : { n : ℕ | S ∈ x n } ∩ { n : ℕ | S ∉ x n } = ∅ := by
      ext n; simp
    exact q.1.empty_notMem (hdisj ▸ Filter.inter_mem hGood hqBad)
  let step : (k : ℕ) → (Fin k → ℕ × Set ℕ) → ℕ × Set ℕ := fun k prev => by
    classical
    let U_prev : Set ℕ := ⋃ j : Fin k, (prev j).2
    let bad : Set ℕ := (A ∩ { n : ℕ | U_prevᶜ ∉ x n }) ∪ (Set.range fun j : Fin k => (prev j).1)
    exact if h : ∃ n ∈ A, n ∉ bad then
      let n := Classical.choose h
      let T := Classical.choose (show ∃ T : Set ℕ, T ∈ x n ∧ T ∉ p.1 by
        by_contra hall
        push Not at hall
        apply hx n
        ext T
        exact ⟨fun hT => hall T hT, fun hTp => by
          by_contra hTn
          exact p.1.empty_notMem (by
            rw [← Set.inter_compl_self T]
            exact Filter.inter_mem hTp (hall Tᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hTn)))⟩)
      (n, T ∩ U_prevᶜ)
    else (0, ∅)
  let seq : ℕ → ℕ × Set ℕ :=
    WellFounded.fix Nat.lt_wfRel.wf (fun k ih => step k (fun j => ih j.1 j.2))
  have hseq_prop : ∀ k : ℕ,
      (seq k).1 ∈ A ∧
      (seq k).2 ∈ x (seq k).1 ∧
      (seq k).2 ∉ p.1 ∧
      (∀ j < k, (seq j).1 ≠ (seq k).1 ∧ Disjoint (seq j).2 (seq k).2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hU_not : (⋃ j : Fin k, (seq j.1).2) ∉ p.1 := by
        intro hmem
        have hfinU : ∀ F : Finset (Fin k),
            (⋃ j ∈ F, (seq j.1).2) ∈ p.1 → ∃ j ∈ F, (seq j.1).2 ∈ p.1 := by
          intro F
          induction F using Finset.induction_on with
          | empty =>
            intro h
            simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h
            exact absurd h p.1.empty_notMem
          | @insert a t ha ihF =>
            intro h
            rw [Finset.set_biUnion_insert] at h
            rcases Ultrafilter.union_mem_iff.mp h with ha' | ht'
            · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
            · rcases ihF ht' with ⟨j, hjt, hj⟩
              exact ⟨j, Finset.mem_insert_of_mem hjt, hj⟩
        have hsub : (⋃ j : Fin k, (seq j.1).2) =
            ⋃ j ∈ (Finset.univ : Finset (Fin k)), (seq j.1).2 := by
          ext m; simp
        rw [hsub] at hmem
        rcases hfinU Finset.univ hmem with ⟨j, _, hj⟩
        exact (ih j.1 j.2).2.2.1 hj
      have hU_compl : (⋃ j : Fin k, (seq j.1).2)ᶜ ∈ p.1 :=
        Ultrafilter.compl_mem_iff_notMem.mpr hU_not
      have hbad_fin : ((A ∩ { n : ℕ | (⋃ j : Fin k, (seq j.1).2)ᶜ ∉ x n }) ∪
          (Set.range fun j : Fin k => (seq j.1).1)).Finite :=
        (hFinBad _ hU_compl).union (Set.finite_range _)
      have hex : ∃ n ∈ A, n ∉ ((A ∩ { n : ℕ | (⋃ j : Fin k, (seq j.1).2)ᶜ ∉ x n }) ∪
          (Set.range fun j : Fin k => (seq j.1).1)) := by
        rcases (hAinf.sdiff hbad_fin).nonempty with ⟨n, hnA, hnbad⟩
        exact ⟨n, hnA, hnbad⟩
      have hseq_eq : seq k = step k (fun j => seq j.1) := by
        exact WellFounded.fix_eq Nat.lt_wfRel.wf (fun k ih => step k (fun j => ih j.1 j.2)) k
      rw [hseq_eq]
      simp only [step, dite_eq_left_of_eq_true (eq_true hex)]
      set n := Classical.choose hex
      have hn_spec : n ∈ A ∧ n ∉ ((A ∩ { n : ℕ | (⋃ j : Fin k, (seq j.1).2)ᶜ ∉ x n }) ∪
          (Set.range fun j : Fin k => (seq j.1).1)) := Classical.choose_spec hex
      have hnA : n ∈ A := hn_spec.1
      have hU_xn : (⋃ j : Fin k, (seq j.1).2)ᶜ ∈ x n := by
        by_contra hnot
        exact hn_spec.2 (Or.inl ⟨hnA, hnot⟩)
      have hT_ex : ∃ T : Set ℕ, T ∈ x n ∧ T ∉ p.1 := by
        by_contra hall
        push Not at hall
        apply hx n
        ext T
        exact ⟨fun hT => hall T hT, fun hTp => by
          by_contra hTn
          exact p.1.empty_notMem (by
            rw [← Set.inter_compl_self T]
            exact Filter.inter_mem hTp (hall Tᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hTn)))⟩
      set T := Classical.choose hT_ex
      have hT_spec : T ∈ x n ∧ T ∉ p.1 := Classical.choose_spec hT_ex
      refine ⟨hnA, Filter.inter_mem hT_spec.1 hU_xn,
        fun hmem => hT_spec.2 (Filter.mem_of_superset hmem Set.inter_subset_left), ?_⟩
      intro j hjk
      refine ⟨?_, ?_⟩
      · intro hEq
        exact hn_spec.2 (Or.inr ⟨⟨j, hjk⟩, hEq⟩)
      · rw [Set.disjoint_left]
        intro m hmj ⟨_, hmUc⟩
        exact hmUc (Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, hmj⟩)
  let E : Set ℕ := ⋃ k : ℕ, (seq (2 * k)).2
  let O : Set ℕ := ⋃ k : ℕ, (seq (2 * k + 1)).2
  have hEO : Disjoint E O := by
    rw [Set.disjoint_left]
    intro m hmE hmO
    rcases Set.mem_iUnion.mp hmE with ⟨k1, hk1⟩
    rcases Set.mem_iUnion.mp hmO with ⟨k2, hk2⟩
    by_cases hlt : 2 * k1 < 2 * k2 + 1
    · exact Set.disjoint_left.mp ((hseq_prop (2 * k2 + 1)).2.2.2 (2 * k1) hlt).2 hk1 hk2
    · have hgt : 2 * k2 + 1 < 2 * k1 := by omega
      exact Set.disjoint_left.mp ((hseq_prop (2 * k1)).2.2.2 (2 * k2 + 1) hgt).2 hk2 hk1
  have hInj : Function.Injective (fun k => (seq k).1) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((hseq_prop b).2.2.2 a hlt).1 hab
    · exact ((hseq_prop a).2.2.2 b hgt).1 hab.symm
  have hNotBoth : Eᶜ ∈ p.1 ∨ Oᶜ ∈ p.1 := by
    by_cases hE : E ∈ p.1
    · right
      exact Filter.mem_of_superset hE hEO.subset_compl_right
    · left
      exact Ultrafilter.compl_mem_iff_notMem.mpr hE
  rcases hNotBoth with hEc | hOc
  · have hInfE : (A ∩ { n : ℕ | Eᶜ ∉ x n }).Infinite := by
      apply (Set.infinite_range_of_injective (fun a b h => by
        have := hInj h; omega : Function.Injective (fun k => (seq (2 * k)).1))).mono
      rintro _ ⟨k, rfl⟩
      refine ⟨(hseq_prop (2 * k)).1, fun hmem => ?_⟩
      have hE_in : E ∈ x (seq (2 * k)).1 :=
        Filter.mem_of_superset (hseq_prop (2 * k)).2.1
          (Set.subset_iUnion (fun j => (seq (2 * j)).2) k)
      exact (x (seq (2 * k)).1).empty_notMem (by
        rw [← Set.inter_compl_self E]; exact Filter.inter_mem hE_in hmem)
    exact hInfE (hFinBad Eᶜ hEc)
  · have hInfO : (A ∩ { n : ℕ | Oᶜ ∉ x n }).Infinite := by
      apply (Set.infinite_range_of_injective (fun a b h => by
        have := hInj h; omega : Function.Injective (fun k => (seq (2 * k + 1)).1))).mono
      rintro _ ⟨k, rfl⟩
      refine ⟨(hseq_prop (2 * k + 1)).1, fun hmem => ?_⟩
      have hO_in : O ∈ x (seq (2 * k + 1)).1 :=
        Filter.mem_of_superset (hseq_prop (2 * k + 1)).2.1
          (Set.subset_iUnion (fun j => (seq (2 * j + 1)).2) k)
      exact (x (seq (2 * k + 1)).1).empty_notMem (by
        rw [← Set.inter_compl_self O]; exact Filter.inter_mem hO_in hmem)
    exact hInfO (hFinBad Oᶜ hOc)

/-- The Σ-product of \`βℕ \ {p}\` over \`p ∈ FreeU\`. -/
private abbrev SigmaSpace :=
  { x : FreeU → Ultrafilter ℕ // (∀ p : FreeU, x p ≠ p.1) ∧ { p : FreeU | x p ≠ pure 0 }.Countable }

private lemma countablyCompact_nat_sigma : CountablyCompactSpace (ℕ → SigmaSpace) := by
  refine ⟨fun f hfNeBot hfCG _ => ?_⟩
  rcases f.exists_antitone_basis with ⟨B, hB⟩
  have hBne : ∀ n, (B n).Nonempty := fun n => Filter.nonempty_of_mem (hB.mem n)
  let seq : ℕ → (ℕ → SigmaSpace) := fun n => Classical.choose (hBne n)
  have hseq_mem : ∀ n, seq n ∈ B n := fun n => Classical.choose_spec (hBne n)
  let S : Set FreeU := ⋃ (n : ℕ) (k : ℕ), { p : FreeU | (seq n k).1 p ≠ pure 0 }
  have hS_cnt : S.Countable :=
    Set.countable_iUnion fun n => Set.countable_iUnion fun k => (seq n k).2.2
  have : Countable S := hS_cnt.to_subtype
  let G : ℕ × S → Set FreeU := fun kp =>
    { q : FreeU | q.1.bind (fun n => (seq n kp.1).1 kp.2.1) ≠ kp.2.1.1 }
  have hGopen : ∀ kp, IsOpen (G kp) := fun kp =>
    (bad_set_open_dense kp.2.1 (fun n => (seq n kp.1).1 kp.2.1) (fun n => (seq n kp.1).2.1 kp.2.1)).1
  have hGdense : ∀ kp, Dense (G kp) := fun kp =>
    (bad_set_open_dense kp.2.1 (fun n => (seq n kp.1).1 kp.2.1) (fun n => (seq n kp.1).2.1 kp.2.1)).2
  have hInterDense : Dense (⋂ kp : ℕ × S, G kp) := dense_iInter_of_isOpen hGopen hGdense
  have : Nonempty FreeU := freeU_nonempty
  rcases hInterDense.nonempty with ⟨q, hq⟩
  let g_raw : ℕ → FreeU → Ultrafilter ℕ := fun k p => q.1.bind (fun n => (seq n k).1 p)
  have hg_const : ∀ k (p : FreeU), p ∉ S → g_raw k p = pure 0 := by
    intro k p hpS
    have hall : ∀ n, (seq n k).1 p = pure 0 := by
      intro n
      by_contra hne
      exact hpS (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, hne⟩⟩)
    ext s
    simp only [g_raw, mem_bind_iff_c95f, hall]
    by_cases h0 : (0 : ℕ) ∈ s
    · have : { n : ℕ | s ∈ (pure 0 : Ultrafilter ℕ) } = Set.univ := by
        ext n; exact iff_true_intro h0
      rw [this]
      exact ⟨fun _ => h0, fun _ => Filter.univ_mem⟩
    · have : { n : ℕ | s ∈ (pure 0 : Ultrafilter ℕ) } = ∅ := by
        ext n; exact iff_false_intro h0
      rw [this]
      exact ⟨fun h => absurd h q.1.empty_notMem, fun h => absurd h h0⟩
  have hg_ne : ∀ k (p : FreeU), g_raw k p ≠ p.1 := by
    intro k p
    by_cases hpS : p ∈ S
    · exact Set.mem_iInter.mp hq (k, ⟨p, hpS⟩)
    · rw [hg_const k p hpS]
      exact (p.2 0).symm
  have hg_cnt : ∀ k, { p : FreeU | g_raw k p ≠ pure 0 }.Countable := by
    intro k
    refine hS_cnt.mono fun p hp => ?_
    by_contra hpS
    exact hp (hg_const k p hpS)
  let g : ℕ → SigmaSpace := fun k => ⟨g_raw k, hg_ne k, hg_cnt k⟩
  have htend : Filter.Tendsto seq (q.1 : Filter ℕ) (nhds g) := by
    rw [tendsto_pi_nhds]
    intro k
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro p
    exact tendsto_bind_c95f q.1 (fun n => (seq n k).1 p)
  have hle_f : Filter.map seq (q.1 : Filter ℕ) ≤ f := by
    intro U hU
    change seq ⁻¹' U ∈ (q.1 : Filter ℕ)
    rcases hB.mem_iff.mp hU with ⟨N, hBN⟩
    have hAt : Set.Ici N ∈ (q.1 : Filter ℕ) := free_le_atTop q (Filter.Ici_mem_atTop N)
    exact Filter.mem_of_superset hAt fun n (hn : N ≤ n) => hBN (hB.antitone hn (hseq_mem n))
  refine ⟨g, Set.mem_univ g, ?_⟩
  rw [ClusterPt]
  have hne : (Filter.map seq (q.1 : Filter ℕ)).NeBot := Filter.map_neBot
  exact hne.mono (le_inf htend hle_f)

private lemma not_countablyCompact_freeU_sigma : ¬ CountablyCompactSpace (FreeU → SigmaSpace) := by
  classical
  intro hcc
  let f : ℕ → (FreeU → SigmaSpace) := fun n p =>
    ⟨fun r => if r = p then pure n else pure 0,
     fun r => by dsimp only; split_ifs <;> exact (r.2 _).symm,
     (Set.finite_singleton p).countable.mono fun r hr => by
       by_contra hne
       have hrp : r ≠ p := hne
       exact hr (by simp [hrp])⟩
  have : (Filter.map f Filter.atTop).NeBot := Filter.map_neBot
  have : (Filter.map f Filter.atTop).IsCountablyGenerated := inferInstance
  rcases hcc.isCountablyCompact_univ (f := Filter.map f Filter.atTop)
      (by rw [Filter.principal_univ]; exact le_top) with ⟨g, _, hcl⟩
  have hmcp : MapClusterPt g Filter.atTop f := hcl
  rcases mapClusterPt_iff_ultrafilter.mp hmcp with ⟨q, hqAt, hqTend⟩
  let q' : FreeU := ⟨q, le_atTop_free hqAt⟩
  have hcont : Continuous (fun h : FreeU → SigmaSpace => (h q').1 q') :=
    (continuous_apply q').comp (continuous_subtype_val.comp (continuous_apply q'))
  have hcoord : Filter.Tendsto (fun n => (f n q').1 q') (q : Filter ℕ) (nhds ((g q').1 q')) :=
    hcont.continuousAt.tendsto.comp hqTend
  have hsimp : (fun n => (f n q').1 q') = pure := by
    ext n; simp [f]
  rw [hsimp] at hcoord
  have hEq : (g q').1 q' = q := tendsto_nhds_unique hcoord (Ultrafilter.tendsto_pure_self q)
  exact (g q').2.1 q' hEq

theorem wishpool_solution : wishpool_target_prop :=
  ⟨SigmaSpace, inferInstance, FreeU,
   not_countable_freeU,
   countablyCompact_nat_sigma,
   not_countablyCompact_freeU_sigma⟩
