import MDefs

/-!
# Relativised definability library for limit levels `Vof β`

Closure rules (`c_rdf`) for the tactic `rdefinable` over the ground set `Vof β`, `β` a limit ordinal,
together with the plain closure facts of `Vof β`.  Every rule takes `(hβ : IsLimit β)`; the tactic
leaves it as a side goal which is closed by `assumption`.  Use the macro `vdef` (below) instead of
`rdefinable`: it also discharges the side goals `TransSet (Vof β)` and `IsLimit _`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {β : V} {Γ : Ctx V}

/-! ## Plain closure facts of limit levels -/

theorem Vof_lim_app (hβ : IsLimit β) {g x : V} (hg : g ∈ Vof β) : app g x ∈ Vof β :=
  app_mem_Vof hβ.1 hβ.2.1 hg
theorem Vof_lim_un (hβ : IsLimit β) {x : V} (hx : x ∈ Vof β) : un x ∈ Vof β := un_mem_Vof hx
theorem Vof_lim_bin (hβ : IsLimit β) {x y : V} (hx : x ∈ Vof β) (hy : y ∈ Vof β) :
    bin x y ∈ Vof β := un_mem_Vof (Vof_lim_up hβ hx hy)
theorem Vof_lim_cap (hβ : IsLimit β) {x y : V} (hx : x ∈ Vof β) : cap x y ∈ Vof β :=
  Vof_sub_mem hx (fun _ hz => (mem_cap.mp hz).1)
theorem Vof_lim_diff (hβ : IsLimit β) {x y : V} (hx : x ∈ Vof β) : diff x y ∈ Vof β :=
  Vof_sub_mem hx (fun _ hz => (mem_diff.mp hz).1)
theorem Vof_lim_empty (hβ : IsLimit β) : (∅ : V) ∈ Vof β := empty_mem_Vof hβ.1 hβ.2.1
theorem Vof_lim_ord (hβ : IsLimit β) {x : V} (hx : Ord x) : x ∈ Vof β ↔ x ∈ β :=
  ord_mem_Vof_iff hβ.1 hx
theorem Vof_lim_Vof (hβ : IsLimit β) {ξ : V} (hξ : ξ ∈ Vof β) : Vof ξ ∈ Vof β := by
  by_cases h : Ord ξ
  · exact Vof_mem_Vof hβ.1 ((Vof_lim_ord hβ h).mp hξ)
  · rw [Vof_not_ord h]
    exact Vof_lim_empty hβ
/-- A subset of a level `Vof γ` with `γ ∈ β` is an element of `Vof β`. -/
theorem Vof_lim_of_subset (hβ : IsLimit β) {γ x : V} (hγ : γ ∈ β) (hx : x ⊆ Vof γ) :
    x ∈ Vof β :=
  (Vof_limit hβ).mpr ⟨succ γ, hβ.2.2 γ hγ, (mem_Vof_succ (hβ.1.mem hγ)).mpr hx⟩
/-- A function between two elements of a limit level is an element of it. -/
theorem Vof_lim_fun (hβ : IsLimit β) {f A B : V} (hf : IsFun f A B) (hA : A ∈ Vof β)
    (hB : B ∈ Vof β) : f ∈ Vof β := by
  obtain ⟨γ, hγ, hAγ, hBγ⟩ := Vof_lim_common hβ hA hB
  have h3 := fun_mem_Vof (hβ.1.mem hγ) hf (Vof_trans γ A hAγ) (Vof_trans γ B hBγ)
  exact (Vof_limit hβ).mpr ⟨_, hβ.2.2 _ (hβ.2.2 _ (hβ.2.2 _ hγ)), h3⟩
theorem Vof_lim_funcs (hβ : IsLimit β) {A B : V} (hA : A ∈ Vof β) (hB : B ∈ Vof β) :
    funcs A B ∈ Vof β := by
  obtain ⟨γ, hγ, hAγ, hBγ⟩ := Vof_lim_common hβ hA hB
  apply Vof_lim_of_subset hβ (hβ.2.2 _ (hβ.2.2 _ (hβ.2.2 _ hγ)))
  intro f hf
  exact fun_mem_Vof (hβ.1.mem hγ) (mem_funcs.mp hf) (Vof_trans γ A hAγ) (Vof_trans γ B hBγ)
theorem Vof_lim_omega (hβ : IsLimit β) (hω : omega V ∈ β) : omega V ∈ Vof β :=
  omega_mem_Vof hβ.1 hω
theorem Vof_lim_nat (hβ : IsLimit β) {n : V} (hn : n ∈ omega V) : n ∈ Vof β :=
  (Vof_lim_ord hβ (ord_of_mem_omega hn)).mpr (hβ.omega_subset n hn)
/-- An elementary (indeed any) self-map of a lower level is an element. -/
theorem Vof_lim_selfmap (hβ : IsLimit β) {γ t : V} (hγ : γ ∈ β) (ht : IsFun t (Vof γ) (Vof γ)) :
    t ∈ Vof β :=
  (Vof_limit hβ).mpr ⟨_, hβ.2.2 _ (hβ.2.2 _ (hβ.2.2 _ hγ)),
    fun_mem_Vof (hβ.1.mem hγ) ht (subset_refl' _) (subset_refl' _)⟩
theorem restr_mem_Vof (hβ : IsLimit β) {j W : V} (hj : j ∈ Vof β) (hW : W ∈ Vof β) :
    restr j W ∈ Vof β := by
  obtain ⟨γ, hγ, hjγ, hWγ⟩ := Vof_lim_common hβ hj hW
  have oγ := hβ.1.mem hγ
  have ne : γ ≠ ∅ := by
    intro e
    rw [e, Vof_empty] at hjγ
    exact not_mem_empty _ hjγ
  apply Vof_lim_of_subset hβ (hβ.2.2 _ (hβ.2.2 _ hγ))
  intro z hz
  have df : T₁ (fun x : V => app j x) := by definable
  obtain ⟨x, hx, rfl⟩ := (mem_graph df).mp hz
  exact op_mem_Vof_succ2 oγ (Vof_trans γ W hWγ x hx) (app_mem_Vof oγ ne hjγ)

/-! ## Term rules -/

/-- `rdefinable` with the side goal `TransSet (Vof β)` (local version of `vdef`). -/
local macro "rdf!" : tactic =>
  `(tactic| (rdefinable <;> first | assumption | exact Vof_trans _ | skip))

/-- A term given by a relativised membership condition. -/
private theorem rt_of_mem {f : Γ.I → V} {q : Γ.I → V → Prop}
    (hq : RP (Vof β) Γ.more (fun i => q i.1 i.2))
    (hf : ∀ i, Γ.inside (Vof β) i → f i ∈ Vof β ∧ ∀ z, z ∈ Vof β → (z ∈ f i ↔ q i z)) :
    RT (Vof β) Γ f := by
  refine RT.unique (p := fun i y => ∀ z, z ∈ Vof β → (z ∈ y ↔ q i z)) ?_ ?_
  · exact RP.all (p := fun (i : Γ.more.I) z => z ∈ i.2 ↔ q i.1 z)
      (.iff (.mem .last RT.last.old) hq.skip)
  · intro i hi
    obtain ⟨h1, h2⟩ := hf i hi
    refine ⟨h1, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
    · apply ext
      intro z
      constructor
      · intro hz
        have hz' := Vof_trans β y hy z hz
        exact (h2 z hz').mpr ((h z hz').mp hz)
      · intro hz
        have hz' := Vof_trans β _ h1 z hz
        exact (h z hz').mpr ((h2 z hz').mp hz)
    · subst h
      exact h2

theorem empty_rdf (hβ : IsLimit β) : RT (Vof β) Γ (fun _ => (∅ : V)) := by
  refine rt_of_mem (q := fun _ _ => False) (RP.const False) ?_
  intro i _
  exact ⟨Vof_lim_empty hβ, fun z _ => ⟨fun h => not_mem_empty z h, False.elim⟩⟩
theorem up_rdf (hβ : IsLimit β) {x y : Γ.I → V} (hx : RT (Vof β) Γ x) (hy : RT (Vof β) Γ y) :
    RT (Vof β) Γ (fun i => up (x i) (y i)) := by
  refine rt_of_mem (q := fun i z => z = x i ∨ z = y i) ?_ ?_
  · exact .or (.eq .last hx.old) (.eq .last hy.old)
  · intro i hi
    exact ⟨Vof_lim_up hβ (hx.mem_of_inside hi) (hy.mem_of_inside hi), fun z _ => mem_up⟩
theorem op_rdf (hβ : IsLimit β) {x y : Γ.I → V} (hx : RT (Vof β) Γ x) (hy : RT (Vof β) Γ y) :
    RT (Vof β) Γ (fun i => op (x i) (y i)) :=
  up_rdf hβ (up_rdf hβ hx hx) (up_rdf hβ hx hy)
theorem un_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RT (Vof β) Γ (fun i => un (x i)) := by
  refine rt_of_mem (q := fun i z => ∃ w, w ∈ x i ∧ z ∈ w) ?_ ?_
  · exact RP.bex (Vof_trans β) (p := fun (i : Γ.more.I) w => i.2 ∈ w) hx.old
      (.mem RT.last.old .last)
  · intro i hi
    exact ⟨Vof_lim_un hβ (hx.mem_of_inside hi), fun z _ => mem_un⟩
theorem pow_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RT (Vof β) Γ (fun i => pow (x i)) := by
  refine rt_of_mem (q := fun i z => z ⊆ x i) ?_ ?_
  · exact RT.sub (Vof_trans β) .last hx.old
  · intro i hi
    exact ⟨Vof_lim_pow hβ (hx.mem_of_inside hi), fun z _ => mem_pow⟩
theorem succ_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RT (Vof β) Γ (fun i => succ (x i)) :=
  un_rdf hβ (up_rdf hβ hx (up_rdf hβ hx hx))
theorem bin_rdf (hβ : IsLimit β) {x y : Γ.I → V} (hx : RT (Vof β) Γ x) (hy : RT (Vof β) Γ y) :
    RT (Vof β) Γ (fun i => bin (x i) (y i)) :=
  un_rdf hβ (up_rdf hβ hx hy)
theorem cap_rdf (hβ : IsLimit β) {x y : Γ.I → V} (hx : RT (Vof β) Γ x) (hy : RT (Vof β) Γ y) :
    RT (Vof β) Γ (fun i => cap (x i) (y i)) := by
  refine rt_of_mem (q := fun i z => z ∈ x i ∧ z ∈ y i) ?_ ?_
  · exact .and (.mem .last hx.old) (.mem .last hy.old)
  · intro i hi
    exact ⟨Vof_lim_cap hβ (hx.mem_of_inside hi), fun z _ => mem_cap⟩
theorem diff_rdf (hβ : IsLimit β) {x y : Γ.I → V} (hx : RT (Vof β) Γ x) (hy : RT (Vof β) Γ y) :
    RT (Vof β) Γ (fun i => diff (x i) (y i)) := by
  refine rt_of_mem (q := fun i z => z ∈ x i ∧ z ∉ y i) ?_ ?_
  · exact .and (.mem .last hx.old) (.neg (.mem .last hy.old))
  · intro i hi
    exact ⟨Vof_lim_diff hβ (hx.mem_of_inside hi), fun z _ => mem_diff⟩
private theorem desc_of_not {p : V → Prop} (h : ¬ ∃ x : V, ∀ y : V, p y ↔ y = x) :
    desc p = ∅ := by
  rw [desc, dif_neg h]

/-- The two cases in the definition of `app`. -/
private theorem app_cases (g x : V) :
    (op x (app g x) ∈ g ∧ ∀ y, op x y ∈ g → y = app g x) ∨
    (app g x = ∅ ∧ ¬ ∃ y0, op x y0 ∈ g ∧ ∀ y, op x y ∈ g → y = y0) := by
  by_cases h : ∃ y0, op x y0 ∈ g ∧ ∀ y, op x y ∈ g → y = y0
  · obtain ⟨y0, h1, h2⟩ := h
    have e : app g x = y0 := desc_eq (p := fun y => op x y ∈ g) h1 h2
    left
    rw [e]
    exact ⟨h1, h2⟩
  · right
    refine ⟨?_, h⟩
    apply desc_of_not (p := fun y => op x y ∈ g)
    rintro ⟨x0, hx0⟩
    exact h ⟨x0, (hx0 x0).mpr rfl, fun y hy => (hx0 y).mp hy⟩

private theorem op_right_mem {g x y : V} (hg : g ∈ Vof β) (h : op x y ∈ g) : y ∈ Vof β := by
  have t := Vof_trans β
  have h1 : op x y ∈ Vof β := t g hg _ h
  have h2 : up x y ∈ Vof β := t _ h1 _ (mem_up.mpr (.inr rfl))
  exact t _ h2 _ (mem_up.mpr (.inr rfl))

theorem app_rdf (hβ : IsLimit β) {g x : Γ.I → V} (hg : RT (Vof β) Γ g) (hx : RT (Vof β) Γ x) :
    RT (Vof β) Γ (fun i => app (g i) (x i)) := by
  refine RT.unique (p := fun i y =>
    (op (x i) y ∈ g i ∧ ∀ y', y' ∈ Vof β → op (x i) y' ∈ g i → y' = y) ∨
    ((¬ ∃ y0, y0 ∈ Vof β ∧ (op (x i) y0 ∈ g i ∧
        ∀ y', y' ∈ Vof β → op (x i) y' ∈ g i → y' = y0)) ∧ y = ∅)) ?_ ?_
  · rdf!
  · intro i hi
    have hgi := hg.mem_of_inside hi
    have key : ∀ y', op (x i) y' ∈ g i → y' ∈ Vof β := fun y' h => op_right_mem hgi h
    refine ⟨Vof_lim_app hβ hgi, fun y hy => ?_⟩
    rcases app_cases (g i) (x i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
        · exact h2 y a1
        · exact (a1 ⟨_, key _ h1, h1, fun y' _ hy' => h2 y' hy'⟩).elim
      · intro e
        subst e
        exact .inl ⟨h1, fun y' _ hy' => h2 y' hy'⟩
    · constructor
      · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
        · exact (h2 ⟨y, a1, fun y' hy' => a2 y' (key y' hy') hy'⟩).elim
        · rw [a2, h1]
      · intro e
        refine .inr ⟨?_, e.trans h1⟩
        rintro ⟨y0, _, b1, b2⟩
        exact h2 ⟨y0, b1, fun y' hy' => b2 y' (key y' hy') hy'⟩

/-- `IsFun` on a limit level, with the graph equation relativised. -/
private theorem isFun_iff (hβ : IsLimit β) {f a b : V} (hf : f ∈ Vof β) (ha : a ∈ Vof β) :
    IsFun f a b ↔ (∀ z, z ∈ Vof β → (z ∈ f ↔ ∃ x, x ∈ a ∧ z = op x (app f x))) ∧
      ∀ x, x ∈ a → app f x ∈ b := by
  have df : T₁ (fun x : V => app f x) := by definable
  constructor
  · intro h
    exact ⟨fun z _ => h.mem, h.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    apply ext
    intro z
    rw [mem_graph df]
    constructor
    · intro hz
      exact (h1 z (Vof_trans β f hf z hz)).mp hz
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Vof β := Vof_trans β a ha x hx
      exact (h1 _ (Vof_lim_op hβ hx' (Vof_lim_app hβ hf))).mpr ⟨x, hx, rfl⟩

theorem IsFun_rdf (hβ : IsLimit β) {f a b : Γ.I → V} (hf : RT (Vof β) Γ f) (ha : RT (Vof β) Γ a)
    (hb : RT (Vof β) Γ b) : RP (Vof β) Γ (fun i => IsFun (f i) (a i) (b i)) := by
  have d : RP (Vof β) Γ (fun i =>
      (∀ z, z ∈ Vof β → (z ∈ f i ↔ ∃ x, x ∈ a i ∧ z = op x (app (f i) x))) ∧
      ∀ x, x ∈ a i → app (f i) x ∈ b i) := by rdf!
  exact d.congr fun i hi => (isFun_iff hβ (hf.mem_of_inside hi) (ha.mem_of_inside hi)).symm

theorem funcs_rdf (hβ : IsLimit β) {x y : Γ.I → V} (hx : RT (Vof β) Γ x) (hy : RT (Vof β) Γ y) :
    RT (Vof β) Γ (fun i => funcs (x i) (y i)) := by
  refine rt_of_mem (q := fun i z => IsFun z (x i) (y i)) ?_ ?_
  · exact IsFun_rdf hβ .last hx.old hy.old
  · intro i hi
    exact ⟨Vof_lim_funcs hβ (hx.mem_of_inside hi) (hy.mem_of_inside hi), fun z _ => mem_funcs⟩
theorem restr_rdf (hβ : IsLimit β) {x y : Γ.I → V} (hx : RT (Vof β) Γ x) (hy : RT (Vof β) Γ y) :
    RT (Vof β) Γ (fun i => restr (x i) (y i)) := by
  refine rt_of_mem (q := fun i z => ∃ u, u ∈ y i ∧ z = op u (app (x i) u)) ?_ ?_
  · rdf!
  · intro i hi
    refine ⟨restr_mem_Vof hβ (hx.mem_of_inside hi) (hy.mem_of_inside hi), fun z _ => ?_⟩
    have df : T₁ (fun u : V => app (x i) u) := by definable
    exact mem_graph df
/-! ## Predicate rules -/

theorem TransSet_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RP (Vof β) Γ (fun i => TransSet (x i)) := by
  unfold TransSet
  rdf!
theorem Ord_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RP (Vof β) Γ (fun i => Ord (x i)) := by
  unfold Ord
  rdf!
theorem IsLimit_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RP (Vof β) Γ (fun i => IsLimit (x i)) := by
  unfold IsLimit
  rdf!
theorem CriticalAt_rdf (hβ : IsLimit β) {t c : Γ.I → V} (ht : RT (Vof β) Γ t)
    (hc : RT (Vof β) Γ c) : RP (Vof β) Γ (fun i => CriticalAt (t i) (c i)) := by
  unfold CriticalAt
  rdf!
theorem Unbounded_rdf (hβ : IsLimit β) {d c : Γ.I → V} (hd : RT (Vof β) Γ d)
    (hc : RT (Vof β) Γ c) : RP (Vof β) Γ (fun i => Unbounded (d i) (c i)) := by
  unfold Unbounded
  rdf!
theorem ClubAt_rdf (hβ : IsLimit β) {d c : Γ.I → V} (hd : RT (Vof β) Γ d)
    (hc : RT (Vof β) Γ c) : RP (Vof β) Γ (fun i => ClubAt (d i) (c i)) := by
  unfold ClubAt
  rdf!
theorem Onto_rdf (hβ : IsLimit β) {f a b : Γ.I → V} (hf : RT (Vof β) Γ f) (ha : RT (Vof β) Γ a)
    (hb : RT (Vof β) Γ b) : RP (Vof β) Γ (fun i => Onto (f i) (a i) (b i)) := by
  unfold Onto
  rdf!
/-- `Cardinal` and `RegularUncountable` quantify over all functions; for an element `δ` of a limit
level all the relevant functions are elements of the level, so the notions are absolute. -/
theorem Cardinal_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RP (Vof β) Γ (fun i => Cardinal (x i)) := by
  have d : RP (Vof β) Γ (fun i =>
      Ord (x i) ∧ ∀ u, u ∈ x i → ∀ g, g ∈ Vof β → ¬ Onto g u (x i)) := by rdf!
  refine d.congr fun i hi => ?_
  have hxi := hx.mem_of_inside hi
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu g hg =>
      h2 u hu g (Vof_lim_fun hβ hg.1 (Vof_trans β _ hxi u hu) hxi) hg⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu g _ => h2 u hu g⟩

/-! ## The level function, `omega`, regularity and `G` -/

private theorem Vof_char (hβ : IsLimit β) {ξ W : V} (hξ : ξ ∈ Vof β) :
    ((¬ Ord ξ ∧ W = ∅) ∨ (Ord ξ ∧ ∃ f, f ∈ Vof β ∧
      (∀ i, i ∈ succ ξ → ∀ z, z ∈ Vof β → (z ∈ app f i ↔ ∃ k, k ∈ i ∧ z ⊆ app f k)) ∧
      W = app f ξ)) ↔ W = Vof ξ := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, f, hf, hc, h2⟩)
    · rw [h2, Vof_not_ord h1]
    · have hξβ : ξ ∈ β := (Vof_lim_ord hβ h1).mp hξ
      have key : ∀ i, i ∈ succ ξ → app f i = Vof i := by
        refine h1.succ.induction (fun i => app f i = Vof i) (by definable) ?_
        intro i hi ih
        have oi := h1.succ.mem hi
        apply ext
        intro z
        rw [mem_Vof oi]
        constructor
        · intro hz
          have hz' : z ∈ Vof β := Vof_trans β _ (Vof_lim_app hβ hf) z hz
          obtain ⟨k, hk, hzk⟩ := (hc i hi z hz').mp hz
          exact ⟨k, hk, by rw [← ih k hk]; exact hzk⟩
        · rintro ⟨k, hk, hzk⟩
          have hiβ : i ∈ β := hβ.1.subset_mem oi hξβ ((oi.mem_succ_iff h1).mp hi)
          have hz' : z ∈ Vof β := Vof_lim_of_subset hβ (hβ.1.mem_trans hiβ hk) hzk
          exact (hc i hi z hz').mpr ⟨k, hk, by rw [ih k hk]; exact hzk⟩
      rw [h2, key ξ (self_mem_succ ξ)]
  · intro e
    by_cases h1 : Ord ξ
    · right
      have hξβ : ξ ∈ β := (Vof_lim_ord hβ h1).mp hξ
      refine ⟨h1, graph (succ ξ) Vof, Vof_graph_mem hβ hξβ, ?_, ?_⟩
      · intro i hi z _
        exact ((Vof_graph_char h1).mp rfl).2 i hi z
      · rw [e, app_graph defVof (self_mem_succ ξ)]
    · left
      exact ⟨h1, by rw [e, Vof_not_ord h1]⟩

/-- The level function is a total operation of a limit level (`Vof ξ = ∅` for non-ordinals). -/
theorem Vof_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RT (Vof β) Γ (fun i => Vof (x i)) := by
  refine RT.unique (p := fun i W => (¬ Ord (x i) ∧ W = ∅) ∨ (Ord (x i) ∧ ∃ f, f ∈ Vof β ∧
      (∀ k, k ∈ succ (x i) → ∀ z, z ∈ Vof β → (z ∈ app f k ↔ ∃ l, l ∈ k ∧ z ⊆ app f l)) ∧
      W = app f (x i))) ?_ ?_
  · rdf!
  · intro i hi
    exact ⟨Vof_lim_Vof hβ (hx.mem_of_inside hi), fun W _ => Vof_char hβ (hx.mem_of_inside hi)⟩

theorem omega_rdf (hβ : IsLimit β) (hω : omega V ∈ β) : RT (Vof β) Γ (fun _ => omega V) := by
  refine RT.unique (p := fun _ y => ((∅ : V) ∈ y ∧ ∀ n, n ∈ y → succ n ∈ y) ∧
      ∀ b, b ∈ Vof β → ((∅ : V) ∈ b ∧ ∀ n, n ∈ b → succ n ∈ b) → y ⊆ b) ?_ ?_
  · rdf!
  · intro i _
    have hω' := Vof_lim_omega hβ hω
    refine ⟨hω', fun y hy => ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      exact eq_of_subset_subset (h2 _ hω' (omega_least V).1) (omega_subset h1)
    · rintro rfl
      exact ⟨(omega_least V).1, fun b _ hb => omega_subset hb⟩

theorem RegularUncountable_rdf (hβ : IsLimit β) {x : Γ.I → V} (hx : RT (Vof β) Γ x) :
    RP (Vof β) Γ (fun i => RegularUncountable (x i)) := by
  by_cases hω : omega V ∈ β
  · have d : RP (Vof β) Γ (fun i => Cardinal (x i) ∧ omega V ∈ x i ∧ Unbounded (x i) (x i) ∧
        ∀ a, a ∈ x i → ∀ g, g ∈ Vof β → IsFun g a (x i) →
          ∃ b, b ∈ x i ∧ ∀ u, u ∈ a → app g u ∈ b) := by rdf!
    refine d.congr fun i hi => ?_
    have hxi := hx.mem_of_inside hi
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun a ha g hg =>
        h4 a ha g (Vof_lim_fun hβ hg (Vof_trans β _ hxi a ha) hxi) hg⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun a ha g _ hg => h4 a ha g hg⟩
  · refine (RP.const False).congr fun i hi => ⟨False.elim, ?_⟩
    rintro ⟨_, h2, _⟩
    have hxi := hx.mem_of_inside hi
    exact hω ((Vof_lim_ord hβ ord_omega).mp (Vof_trans β _ hxi _ h2))

private theorem IsG_char (hβ : IsLimit β) {γ x : V} (hγ : γ ∈ Vof β) :
    (Ord x ∧ ∃ g, g ∈ Vof β ∧ (∀ i, i ∈ succ x →
        IsLimit (app g i) ∧ i ∈ app g i ∧ (∀ k, k ∈ i → app g k ∈ app g i) ∧
        ∀ ρ, ρ ∈ app g i → ¬ (IsLimit ρ ∧ i ∈ ρ ∧ ∀ k, k ∈ i → app g k ∈ ρ)) ∧ γ = app g x)
    ↔ IsG γ x := by
  constructor
  · rintro ⟨ox, g, hg, hc, e⟩
    refine ⟨ox, ?_⟩
    have key : ∀ i, i ∈ succ x → app g i = G i := by
      refine ox.succ.induction (fun i => app g i = G i) (by definable) ?_
      intro i hi ih
      have oi := ox.succ.mem hi
      obtain ⟨c1, c2, c3, c4⟩ := hc i hi
      obtain ⟨h1, h2, h3, h4⟩ := G_spec oi
      have s1 : G i ⊆ app g i := h4 _ c1 c2 (fun k hk => by rw [← ih k hk]; exact c3 k hk)
      apply Classical.byContradiction
      intro hne
      have hm : G i ∈ app g i := h1.1.mem_of_subset_ne c1.1 s1 (fun e => hne e.symm)
      exact c4 (G i) hm ⟨h1, h2, fun k hk => by rw [ih k hk]; exact h3 k hk⟩
    rw [e, key x (self_mem_succ x)]
  · rintro ⟨ox, e⟩
    have hG : G x ∈ β := (Vof_lim_ord hβ (G_ord ox)).mp (e ▸ hγ)
    refine ⟨ox, graph (succ x) G, G_graph_mem hβ ox hG, (G_graph_clause ox).2, ?_⟩
    rw [e, app_graph defG (self_mem_succ x)]

/-- `γ = G x` (for an ordinal `x`) is definable in a limit level: for `γ, x ∈ Vof β` it holds iff
the graph of `G` on `succ x` (which then lies in `Vof β`, by `G_graph_mem`) witnesses it. -/
theorem IsG_rdf (hβ : IsLimit β) {g x : Γ.I → V} (hg : RT (Vof β) Γ g) (hx : RT (Vof β) Γ x) :
    RP (Vof β) Γ (fun i => IsG (g i) (x i)) := by
  have d : RP (Vof β) Γ (fun i => Ord (x i) ∧ ∃ f, f ∈ Vof β ∧ (∀ k, k ∈ succ (x i) →
      IsLimit (app f k) ∧ k ∈ app f k ∧ (∀ l, l ∈ k → app f l ∈ app f k) ∧
      ∀ ρ, ρ ∈ app f k → ¬ (IsLimit ρ ∧ k ∈ ρ ∧ ∀ l, l ∈ k → app f l ∈ ρ)) ∧
      g i = app f (x i)) := by rdf!
  exact d.congr fun i hi => IsG_char hβ (hg.mem_of_inside hi)

/-- `rdefinable`, then the standard side goals. -/
macro "vdef" : tactic =>
  `(tactic| (rdefinable <;> first
      | assumption
      | exact Vof_trans _
      | exact G_isLimit (by assumption)
      | exact isLimit_nextLim (by assumption)
      | skip))

end
end Bk
