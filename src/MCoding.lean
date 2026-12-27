import MElem

/-!
# Fixing two ordinals by coding them into the height

From class maps of all limit heights with small critical point (`ProtoRank`) we obtain class maps
fixing two given ordinals `a ∈ y` (`FP2`).  The pair is coded into the ordinal
`b = add (Gam y) a`; a map of the level `Vof (nextLim b)` fixes the top ordinal `b`, hence the
decoded `y` and `a`, hence `G y`, and is then restricted to `Vof (G y)`.
-/
set_option autoImplicit false
namespace Bk
namespace MCoding
noncomputable section
variable {V : Type} [ZF V]
variable {u v w x y z k a b β j : V}

/-! ## Ordinal addition -/

/-- One step of the recursion defining ordinal addition. -/
def addStep (u v g : V) : V := bin u (repl v (app g))

theorem addStep_df {Γ : Ctx V} {s t r : Γ.I → V} (ds : DT Γ s) (dt : DT Γ t) (dr : DT Γ r) :
    DT Γ (fun i => addStep (s i) (t i) (r i)) := by
  unfold addStep
  definable

/-- Ordinal addition: `add u v = u ∪ {add u k : k ∈ v}`. -/
def add (u v : V) : V := ordRec (addStep u) v

theorem add_df {Γ : Ctx V} {s t : Γ.I → V} (ds : DT Γ s) (dt : DT Γ t) :
    DT Γ (fun i => add (s i) (t i)) := by
  unfold add
  definable

theorem defAdd (u : V) : T₁ (add u) := by
  intro Γ x dx
  exact add_df (.par u) dx

theorem mem_add (hv : Ord v) : z ∈ add u v ↔ z ∈ u ∨ ∃ k, k ∈ v ∧ z = add u k := by
  have dS : T₂ (addStep u) := by
    intro Γ s t ds dt
    exact addStep_df (.par u) ds dt
  have dA : T₁ (app (graph v (add u))) := by definable
  have e : add u v = addStep u v (graph v (add u)) := ordRec_eq dS hv
  rw [e]
  unfold addStep
  rw [mem_bin, mem_repl dA]
  constructor
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact .inl h
    · exact .inr ⟨k, hk, app_graph (defAdd u) hk⟩
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact .inl h
    · exact .inr ⟨k, hk, (app_graph (defAdd u) hk).symm⟩

theorem subset_add (hv : Ord v) : u ⊆ add u v :=
  fun _ hz => (mem_add hv).mpr (.inl hz)

theorem add_mem_add (hv : Ord v) (hk : k ∈ v) : add u k ∈ add u v :=
  (mem_add hv).mpr (.inr ⟨k, hk, rfl⟩)

theorem add_mono (hk : Ord k) (hv : Ord v) (h : k ⊆ v) : add u k ⊆ add u v := by
  intro z hz
  rcases (mem_add hk).mp hz with h1 | ⟨i, hi, rfl⟩
  · exact (mem_add hv).mpr (.inl h1)
  · exact add_mem_add hv (h i hi)

theorem add_ord (hu : Ord u) (hv : Ord v) : Ord (add u v) := by
  refine ord_induction (fun v => Ord (add u v)) (by definable) ?_ v hv
  intro v hv ih
  constructor
  · intro z hz w hw
    rcases (mem_add hv).mp hz with h1 | ⟨k, hk, rfl⟩
    · exact (mem_add hv).mpr (.inl (hu.mem_trans h1 hw))
    · rcases (mem_add (hv.mem hk)).mp hw with h2 | ⟨i, hi, rfl⟩
      · exact (mem_add hv).mpr (.inl h2)
      · exact add_mem_add hv (hv.mem_trans hk hi)
  · intro z hz
    rcases (mem_add hv).mp hz with h1 | ⟨k, hk, rfl⟩
    · exact (hu.mem h1).1
    · exact (ih k hk).1

theorem add_inj (hv : Ord v) (hw : Ord w) (h : add u v = add u w) : v = w := by
  rcases hv.trichotomy hw with h' | h' | h'
  · have := add_mem_add (u := u) hw h'
    rw [h] at this
    exact (mem_not_self _ this).elim
  · exact h'
  · have := add_mem_add (u := u) hv h'
    rw [h] at this
    exact (mem_not_self _ this).elim

/-! ## The sparse marker function -/

/-- One step of the recursion defining `Gam`. -/
def gamStep (x g : V) : V :=
  least (fun ρ => IsLimit ρ ∧ x ∈ ρ ∧ ∀ k, k ∈ x → add (app g k) (app g k) ∈ ρ)

theorem gamStep_df {Γ : Ctx V} {s t : Γ.I → V} (ds : DT Γ s) (dt : DT Γ t) :
    DT Γ (fun i => gamStep (s i) (t i)) := by
  unfold gamStep
  definable

theorem defGamStep : T₂ (gamStep (V := V)) := by
  intro Γ s t ds dt
  exact gamStep_df ds dt

/-- `Gam x` is the least limit ordinal above `x` and above `Gam k + Gam k` for all `k ∈ x`. -/
def Gam (x : V) : V := ordRec gamStep x

theorem Gam_df {Γ : Ctx V} {s : Γ.I → V} (ds : DT Γ s) : DT Γ (fun i => Gam (s i)) := by
  unfold Gam
  definable

theorem defGam : T₁ (Gam (V := V)) := by
  intro Γ s ds
  exact Gam_df ds

theorem Gam_eq_least (hy : Ord y) :
    Gam y = least (fun ρ => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → add (Gam x) (Gam x) ∈ ρ) := by
  have e : Gam y = gamStep y (graph y Gam) := ordRec_eq defGamStep hy
  have e2 : (fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧
        ∀ x, x ∈ y → add (app (graph y Gam) x) (app (graph y Gam) x) ∈ ρ) =
      (fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → add (Gam x) (Gam x) ∈ ρ) := by
    funext ρ
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun x hx => by rw [← app_graph defGam hx]; exact h3 x hx⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun x hx => by rw [app_graph defGam hx]; exact h3 x hx⟩
  rw [e]
  exact congrArg least e2

theorem Gam_exists_aux (hy : Ord y) (ih : ∀ x, x ∈ y → Ord (Gam x)) :
    ∃ ρ : V, Ord ρ ∧ (IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → add (Gam x) (Gam x) ∈ ρ) := by
  have dF : T₁ (fun x : V => add (Gam x) (Gam x)) := by definable
  have hA : ∀ a, a ∈ bin (up y y) (repl y (fun x : V => add (Gam x) (Gam x))) → Ord a := by
    intro a ha
    rcases mem_bin.mp ha with h | h
    · have : a = y := (mem_up.mp h).elim id id
      exact this ▸ hy
    · obtain ⟨x, hx, rfl⟩ := (mem_repl dF).mp h
      exact add_ord (ih x hx) (ih x hx)
  have oβ : Ord (un (bin (up y y) (repl y (fun x : V => add (Gam x) (Gam x))))) :=
    ord_un_of_ord_members hA
  obtain ⟨hl, hm, _⟩ := nextLim_spec oβ
  refine ⟨_, hl.1, hl, ?_, ?_⟩
  · exact hl.1.subset_mem hy hm
      (subset_un_of_mem (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))))
  · intro x hx
    exact hl.1.subset_mem (add_ord (ih x hx) (ih x hx)) hm
      (subset_un_of_mem (mem_bin.mpr (.inr ((mem_repl dF).mpr ⟨x, hx, rfl⟩))))

theorem Gam_spec_aux (hy : Ord y) (ih : ∀ x, x ∈ y → Ord (Gam x)) :
    IsLimit (Gam y) ∧ y ∈ Gam y ∧ (∀ x, x ∈ y → add (Gam x) (Gam x) ∈ Gam y) ∧
    ∀ ρ, IsLimit ρ → y ∈ ρ → (∀ x, x ∈ y → add (Gam x) (Gam x) ∈ ρ) → Gam y ⊆ ρ := by
  have dp : D₁ (fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → add (Gam x) (Gam x) ∈ ρ) := by
    definable
  obtain ⟨_, ⟨h1, h2, h3⟩, h4⟩ :=
    least_spec (p := fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → add (Gam x) (Gam x) ∈ ρ) dp
      (Gam_exists_aux hy ih)
  rw [← Gam_eq_least hy] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, fun ρ hρ hyρ hxρ => h4 ρ hρ.1 ⟨hρ, hyρ, hxρ⟩⟩

theorem Gam_isLimit (hy : Ord y) : IsLimit (Gam y) := by
  refine ord_induction (fun y => IsLimit (Gam y)) (by definable) ?_ y hy
  intro a ha ih
  exact (Gam_spec_aux ha (fun x hx => (ih x hx).1)).1

theorem Gam_ord (hy : Ord y) : Ord (Gam y) := (Gam_isLimit hy).1

theorem Gam_spec (hy : Ord y) :
    IsLimit (Gam y) ∧ y ∈ Gam y ∧ (∀ x, x ∈ y → add (Gam x) (Gam x) ∈ Gam y) ∧
    ∀ ρ, IsLimit ρ → y ∈ ρ → (∀ x, x ∈ y → add (Gam x) (Gam x) ∈ ρ) → Gam y ⊆ ρ :=
  Gam_spec_aux hy (fun _ hx => Gam_ord (hy.mem hx))

theorem self_mem_Gam (hy : Ord y) : y ∈ Gam y := (Gam_spec hy).2.1

theorem Gam_mem_Gam (hy : Ord y) (hx : x ∈ y) : Gam x ∈ Gam y := by
  have ox := Gam_ord (hy.mem hx)
  exact (Gam_ord hy).subset_mem ox ((Gam_spec hy).2.2.1 x hx) (subset_add ox)

theorem Gam_mono (hx : Ord x) (hy : Ord y) (h : x ⊆ y) : Gam x ⊆ Gam y := by
  obtain ⟨h1, h2, h3, _⟩ := Gam_spec hy
  exact (Gam_spec hx).2.2.2 _ h1 (h1.1.subset_mem hx h2 h) (fun z hz => h3 z (h z hz))

theorem G_subset_Gam (hy : Ord y) : G y ⊆ Gam y := by
  refine ord_induction (fun y => G y ⊆ Gam y) (by definable) ?_ y hy
  intro y hy ih
  refine (G_spec hy).2.2.2 _ (Gam_isLimit hy) (self_mem_Gam hy) ?_
  intro x hx
  exact (Gam_ord hy).subset_mem (G_ord (hy.mem hx)) (Gam_mem_Gam hy hx) (ih x hx)

/-! ## The code of a pair -/

/-- For `b = add (Gam y) a` with `a ∈ y`, the ordinals `y'` with `Gam y' ⊆ b` are those `⊆ y`. -/
theorem Gam_subset_code_iff {y' : V} (hy : Ord y) (ha : a ∈ y) (hy' : Ord y') :
    Gam y' ⊆ add (Gam y) a ↔ y' ⊆ y := by
  have oa : Ord a := hy.mem ha
  have oG := Gam_ord hy
  constructor
  · intro h
    apply (hy.not_mem_iff hy').mp
    intro hyy'
    have h1 : add (Gam y) (Gam y) ∈ add (Gam y) a := h _ ((Gam_spec hy').2.2.1 y hyy')
    have h2 : add (Gam y) a ∈ add (Gam y) (Gam y) :=
      add_mem_add oG (oG.mem_trans (self_mem_Gam hy) ha)
    exact mem_asymm h1 h2
  · intro h z hz
    exact subset_add oa z (Gam_mono hy' hy h z hz)

/-! ## The relations inside a limit level -/

/-- `z = add u v` as a relation. -/
def IsAdd (z u v : V) : Prop := Ord v ∧ z = add u v

theorem isFun_graph_add (hv : Ord v) :
    IsFun (graph (succ v) (add u)) (succ v) (pow (add u v)) := by
  apply isFun_graph (defAdd u)
  intro i hi
  have oi := hv.succ.mem hi
  exact mem_pow.mpr (add_mono oi hv ((oi.mem_succ_iff hv).mp hi))

/-- Inside a limit level, `z = add u v` is witnessed by the graph of `add u` on `succ v`. -/
theorem IsAdd_iff (hβ : IsLimit β) (hz : z ∈ Vof β) (hu : u ∈ Vof β) (hv : v ∈ Vof β) :
    (Ord v ∧ ∃ g, g ∈ Vof β ∧ IsFun g (succ v) (pow z) ∧
      (∀ i, i ∈ succ v → ∀ w, w ∈ Vof β → (w ∈ app g i ↔ w ∈ u ∨ ∃ k, k ∈ i ∧ w = app g k)) ∧
      z = app g v) ↔ IsAdd z u v := by
  constructor
  · rintro ⟨ov, g, hg, hf, hc, rfl⟩
    refine ⟨ov, ?_⟩
    have key : ∀ i, i ∈ succ v → app g i = add u i := by
      refine ov.succ.induction (fun i => app g i = add u i) (by definable) ?_
      intro i hi ih
      have oi := ov.succ.mem hi
      apply ext
      intro w
      rw [mem_add oi]
      constructor
      · intro hw
        have hwβ : w ∈ Vof β := Vof_trans β _ (Vof_lim_app hβ hg) w hw
        rcases (hc i hi w hwβ).mp hw with h | ⟨k, hk, rfl⟩
        · exact .inl h
        · exact .inr ⟨k, hk, ih k hk⟩
      · rintro (h | ⟨k, hk, rfl⟩)
        · exact (hc i hi w (Vof_trans β _ hu w h)).mpr (.inl h)
        · rw [← ih k hk]
          exact (hc i hi _ (Vof_lim_app hβ hg)).mpr (.inr ⟨k, hk, rfl⟩)
    exact key v (self_mem_succ v)
  · rintro ⟨ov, rfl⟩
    refine ⟨ov, graph (succ v) (add u), ?_, isFun_graph_add ov, ?_, ?_⟩
    · exact Vof_lim_fun hβ (isFun_graph_add ov) (Vof_lim_succ hβ hv) (Vof_lim_pow hβ hz)
    · intro i hi w _
      have oi := ov.succ.mem hi
      rw [app_graph (defAdd u) hi, mem_add oi]
      constructor
      · rintro (h | ⟨k, hk, rfl⟩)
        · exact .inl h
        · exact .inr ⟨k, hk, (app_graph (defAdd u) (ov.succ.mem_trans hi hk)).symm⟩
      · rintro (h | ⟨k, hk, rfl⟩)
        · exact .inl h
        · exact .inr ⟨k, hk, app_graph (defAdd u) (ov.succ.mem_trans hi hk)⟩
    · exact (app_graph (defAdd u) (self_mem_succ v)).symm

theorem IsAdd_rd (hβ : IsLimit β) : RD₃ (Vof β) (IsAdd (V := V)) := by
  have d : RD₃ (Vof β) (fun z u v : V => Ord v ∧ ∃ g, g ∈ Vof β ∧ IsFun g (succ v) (pow z) ∧
      (∀ i, i ∈ succ v → ∀ w, w ∈ Vof β → (w ∈ app g i ↔ w ∈ u ∨ ∃ k, k ∈ i ∧ w = app g k)) ∧
      z = app g v) := by vdef
  apply d.congr
  intro z u v hz hu hv
  exact IsAdd_iff hβ hz hu hv

theorem IsAdd_rdf (hβ : IsLimit β) {Γ : Ctx V} {s t r : Γ.I → V} (hs : RT (Vof β) Γ s)
    (ht : RT (Vof β) Γ t) (hr : RT (Vof β) Γ r) :
    RP (Vof β) Γ (fun i => IsAdd (s i) (t i) (r i)) :=
  IsAdd_rd hβ hs ht hr

/-- `z = Gam x` as a relation. -/
def IsGam (z x : V) : Prop := Ord x ∧ z = Gam x

theorem isFun_graph_Gam (hy : Ord y) : IsFun (graph (succ y) Gam) (succ y) (succ (Gam y)) := by
  apply isFun_graph defGam
  intro i hi
  have oi := hy.succ.mem hi
  exact ((Gam_ord oi).mem_succ_iff (Gam_ord hy)).mpr
    (Gam_mono oi hy ((oi.mem_succ_iff hy).mp hi))

/-- Inside a limit level, `z = Gam x` is witnessed by the graph of `Gam` on `succ x`. -/
theorem IsGam_iff (hβ : IsLimit β) (hz : z ∈ Vof β) (hx : x ∈ Vof β) :
    (Ord x ∧ ∃ g, g ∈ Vof β ∧ IsFun g (succ x) (succ z) ∧
      (∀ i, i ∈ succ x → IsLimit (app g i) ∧ i ∈ app g i ∧
        (∀ k, k ∈ i → ∃ s, s ∈ Vof β ∧ IsAdd s (app g k) (app g k) ∧ s ∈ app g i) ∧
        ∀ ρ, ρ ∈ app g i → ¬ (IsLimit ρ ∧ i ∈ ρ ∧
          ∀ k, k ∈ i → ∃ s, s ∈ Vof β ∧ IsAdd s (app g k) (app g k) ∧ s ∈ ρ)) ∧
      z = app g x) ↔ IsGam z x := by
  constructor
  · rintro ⟨ox, g, hg, hf, hc, rfl⟩
    refine ⟨ox, ?_⟩
    have key : ∀ i, i ∈ succ x → app g i = Gam i := by
      refine ox.succ.induction (fun i => app g i = Gam i) (by definable) ?_
      intro i hi ih
      have oi := ox.succ.mem hi
      obtain ⟨c1, c2, c3, c4⟩ := hc i hi
      obtain ⟨h1, h2, h3, h4⟩ := Gam_spec oi
      have s1 : Gam i ⊆ app g i := by
        refine h4 _ c1 c2 ?_
        intro k hk
        obtain ⟨s, _, ⟨_, rfl⟩, hs⟩ := c3 k hk
        rw [ih k hk] at hs
        exact hs
      apply Classical.byContradiction
      intro hne
      have hm : Gam i ∈ app g i := h1.1.mem_of_subset_ne c1.1 s1 (fun e => hne e.symm)
      refine c4 (Gam i) hm ⟨h1, h2, ?_⟩
      intro k hk
      refine ⟨add (Gam k) (Gam k), ?_, ?_, h3 k hk⟩
      · exact Vof_trans β _ (Vof_trans β _ (Vof_lim_app hβ hg) _ hm) _ (h3 k hk)
      · rw [ih k hk]
        exact ⟨Gam_ord (oi.mem hk), rfl⟩
    exact key x (self_mem_succ x)
  · rintro ⟨ox, rfl⟩
    have hgβ : graph (succ x) Gam ∈ Vof β :=
      Vof_lim_fun hβ (isFun_graph_Gam ox) (Vof_lim_succ hβ hx) (Vof_lim_succ hβ hz)
    refine ⟨ox, graph (succ x) Gam, hgβ, isFun_graph_Gam ox, ?_, ?_⟩
    · intro i hi
      have oi := ox.succ.mem hi
      obtain ⟨h1, h2, h3, h4⟩ := Gam_spec oi
      have ek : ∀ k, k ∈ i → app (graph (succ x) Gam) k = Gam k :=
        fun k hk => app_graph defGam (ox.succ.mem_trans hi hk)
      have hiβ : Gam i ∈ Vof β := by
        have := Vof_lim_app hβ hgβ (x := i)
        rwa [app_graph defGam hi] at this
      rw [app_graph defGam hi]
      refine ⟨h1, h2, ?_, ?_⟩
      · intro k hk
        rw [ek k hk]
        exact ⟨_, Vof_trans β _ hiβ _ (h3 k hk), ⟨Gam_ord (oi.mem hk), rfl⟩, h3 k hk⟩
      · rintro ρ hρ ⟨l1, l2, l3⟩
        have hsub : Gam i ⊆ ρ := by
          refine h4 ρ l1 l2 ?_
          intro k hk
          obtain ⟨s, _, ⟨_, rfl⟩, hs⟩ := l3 k hk
          rw [ek k hk] at hs
          exact hs
        exact mem_not_self ρ (hsub ρ hρ)
    · exact (app_graph defGam (self_mem_succ x)).symm

theorem IsGam_rd (hβ : IsLimit β) : RD₂ (Vof β) (IsGam (V := V)) := by
  have d : RD₂ (Vof β) (fun z x : V => Ord x ∧ ∃ g, g ∈ Vof β ∧ IsFun g (succ x) (succ z) ∧
      (∀ i, i ∈ succ x → IsLimit (app g i) ∧ i ∈ app g i ∧
        (∀ k, k ∈ i → ∃ s, s ∈ Vof β ∧ IsAdd s (app g k) (app g k) ∧ s ∈ app g i) ∧
        ∀ ρ, ρ ∈ app g i → ¬ (IsLimit ρ ∧ i ∈ ρ ∧
          ∀ k, k ∈ i → ∃ s, s ∈ Vof β ∧ IsAdd s (app g k) (app g k) ∧ s ∈ ρ)) ∧
      z = app g x) := by vdef
  apply d.congr
  intro z x hz hx
  exact IsGam_iff hβ hz hx

theorem IsGam_rdf (hβ : IsLimit β) {Γ : Ctx V} {s t : Γ.I → V} (hs : RT (Vof β) Γ s)
    (ht : RT (Vof β) Γ t) : RP (Vof β) Γ (fun i => IsGam (s i) (t i)) :=
  IsGam_rd hβ hs ht

/-! ## The top ordinal of a level `Vof (b + ω)` is fixed -/

/-- If `β` is the least limit ordinal above `b`, every elementary self-map of `Vof β` fixes `b`. -/
theorem top_fixed (hβ : IsLimit β) (e : Elementary (Vof β) j) (hb : Ord b) (hbβ : b ∈ β)
    (hmin : ∀ ρ, IsLimit ρ → b ∈ ρ → β ⊆ ρ) : app j b = b := by
  have dQ : RD₁ (Vof β) (fun z : V => (Ord z ∧ ∀ ρ, ρ ∈ Vof β → IsLimit ρ → z ∉ ρ) ∧
      ∀ z', z' ∈ z → ¬ (Ord z' ∧ ∀ ρ, ρ ∈ Vof β → IsLimit ρ → z' ∉ ρ)) := by vdef
  have Pb : ∀ ρ, ρ ∈ Vof β → IsLimit ρ → b ∉ ρ := by
    intro ρ hρ hl hbρ
    have : ρ ∈ β := (Vof_lim_ord hβ hl.1).mp hρ
    exact mem_not_self ρ (hmin ρ hl hbρ ρ this)
  have dp : D₁ (fun z : V => ∀ ρ, ρ ∈ Vof β → IsLimit ρ → z ∉ ρ) := by definable
  obtain ⟨z₀, o0, P0, min0⟩ := exists_least_ord
    (p := fun z : V => ∀ ρ, ρ ∈ Vof β → IsLimit ρ → z ∉ ρ) dp ⟨b, hb, Pb⟩
  have h0b : z₀ ⊆ b := min0 b hb Pb
  have h0β : z₀ ∈ β := hβ.1.subset_mem o0 hbβ h0b
  have h0V : z₀ ∈ Vof β := (Vof_lim_ord hβ o0).mpr h0β
  have Q0 : (Ord z₀ ∧ ∀ ρ, ρ ∈ Vof β → IsLimit ρ → z₀ ∉ ρ) ∧
      ∀ z', z' ∈ z₀ → ¬ (Ord z' ∧ ∀ ρ, ρ ∈ Vof β → IsLimit ρ → z' ∉ ρ) := by
    refine ⟨⟨o0, P0⟩, ?_⟩
    rintro z' hz' ⟨oz', Pz'⟩
    exact mem_not_self z' (min0 z' oz' Pz' z' hz')
  have Q1 : (Ord (app j z₀) ∧ ∀ ρ, ρ ∈ Vof β → IsLimit ρ → app j z₀ ∉ ρ) ∧
      ∀ z', z' ∈ app j z₀ → ¬ (Ord z' ∧ ∀ ρ, ρ ∈ Vof β → IsLimit ρ → z' ∉ ρ) :=
    (dQ.transfer e h0V).mp Q0
  have fix0 : app j z₀ = z₀ := by
    obtain ⟨⟨o1, P1⟩, m1⟩ := Q1
    have s : z₀ ⊆ app j z₀ := min0 _ o1 P1
    apply Classical.byContradiction
    intro hne
    have hm : z₀ ∈ app j z₀ := o0.mem_of_subset_ne o1 s (fun h => hne h.symm)
    exact m1 z₀ hm ⟨o0, P0⟩
  have key : ∀ z, z ∈ β → z₀ ⊆ z → app j z = z := by
    refine hβ.1.induction (fun z => z₀ ⊆ z → app j z = z) (by definable) ?_
    intro z hz ih h0z
    have oz := hβ.1.mem hz
    rcases Classical.em (z₀ = z) with hzz | hzz
    · rw [← hzz]
      exact fix0
    · have hm : z₀ ∈ z := o0.mem_of_subset_ne oz h0z hzz
      rcases oz.cases with h | ⟨z', oz', rfl⟩ | h
      · rw [h] at hm
        exact (not_mem_empty _ hm).elim
      · have hz'z : z' ∈ succ z' := self_mem_succ z'
        have hz'β : z' ∈ β := hβ.1.mem_trans hz hz'z
        have h0z' : z₀ ⊆ z' := (o0.mem_succ_iff oz').mp hm
        rw [Elementary.map_succ hβ e ((Vof_lim_ord hβ oz').mpr hz'β), ih z' hz'z h0z']
      · exact (P0 z ((Vof_lim_ord hβ oz).mpr hz) h hm).elim
  exact key b hbβ h0b

/-! ## Decoding -/

/-- Inside the level, the ordinals whose `Gam` lies below the code are the ordinals `⊆ y`. -/
theorem hasGam_iff (hβ : IsLimit β) (hy : Ord y) (ha : a ∈ y) (hbβ : add (Gam y) a ∈ β)
    {y' : V} :
    (∃ z, z ∈ Vof β ∧ IsGam z y' ∧ z ⊆ add (Gam y) a) ↔ Ord y' ∧ y' ⊆ y := by
  constructor
  · rintro ⟨z, _, ⟨oy', rfl⟩, hz⟩
    exact ⟨oy', (Gam_subset_code_iff hy ha oy').mp hz⟩
  · rintro ⟨oy', h⟩
    have hs := (Gam_subset_code_iff hy ha oy').mpr h
    exact ⟨Gam y', (Vof_lim_ord hβ (Gam_ord oy')).mpr
      (hβ.1.subset_mem (Gam_ord oy') hbβ hs), ⟨oy', rfl⟩, hs⟩

/-- A map fixing the code `add (Gam y) a` fixes `y` and `a`. -/
theorem decode (hβ : IsLimit β) (e : Elementary (Vof β) j) (hy : Ord y) (ha : a ∈ y)
    (hbβ : add (Gam y) a ∈ β) (hfix : app j (add (Gam y) a) = add (Gam y) a) :
    app j y = y ∧ app j a = a := by
  have oa : Ord a := hy.mem ha
  have ob : Ord (add (Gam y) a) := add_ord (Gam_ord hy) oa
  have hbV : add (Gam y) a ∈ Vof β := (Vof_lim_ord hβ ob).mpr hbβ
  have hGb : Gam y ⊆ add (Gam y) a := subset_add oa
  have hGβ : Gam y ∈ β := hβ.1.subset_mem (Gam_ord hy) hbβ hGb
  have hGV : Gam y ∈ Vof β := (Vof_lim_ord hβ (Gam_ord hy)).mpr hGβ
  have hyβ : y ∈ β := hβ.1.mem_trans hGβ (self_mem_Gam hy)
  have hyV : y ∈ Vof β := (Vof_lim_ord hβ hy).mpr hyβ
  have haV : a ∈ Vof β := (Vof_lim_ord hβ oa).mpr (hβ.1.mem_trans hyβ ha)
  have dD : RD₂ (Vof β) (fun ys b : V => Ord ys ∧ (∃ z, z ∈ Vof β ∧ IsGam z ys ∧ z ⊆ b) ∧
      ∀ y', y' ∈ Vof β → (∃ z, z ∈ Vof β ∧ IsGam z y' ∧ z ⊆ b) → y' ⊆ ys) := by vdef
  have D0 : Ord y ∧ (∃ z, z ∈ Vof β ∧ IsGam z y ∧ z ⊆ add (Gam y) a) ∧
      ∀ y', y' ∈ Vof β → (∃ z, z ∈ Vof β ∧ IsGam z y' ∧ z ⊆ add (Gam y) a) → y' ⊆ y :=
    ⟨hy, (hasGam_iff hβ hy ha hbβ).mpr ⟨hy, subset_refl' y⟩,
      fun y' _ h => ((hasGam_iff hβ hy ha hbβ).mp h).2⟩
  have D1 : Ord (app j y) ∧
      (∃ z, z ∈ Vof β ∧ IsGam z (app j y) ∧ z ⊆ app j (add (Gam y) a)) ∧
      ∀ y', y' ∈ Vof β → (∃ z, z ∈ Vof β ∧ IsGam z y' ∧ z ⊆ app j (add (Gam y) a)) →
        y' ⊆ app j y :=
    (dD.transfer e hyV hbV).mp D0
  rw [hfix] at D1
  obtain ⟨_, g1, m1⟩ := D1
  have fy : app j y = y := eq_of_subset_subset ((hasGam_iff hβ hy ha hbβ).mp g1).2
    (m1 y hyV ((hasGam_iff hβ hy ha hbβ).mpr ⟨hy, subset_refl' y⟩))
  have dG : RD₂ (Vof β) (IsGam (V := V)) := IsGam_rd hβ
  have dA : RD₃ (Vof β) (IsAdd (V := V)) := IsAdd_rd hβ
  have G1 : IsGam (app j (Gam y)) (app j y) := (dG.transfer e hGV hyV).mp ⟨hy, rfl⟩
  rw [fy] at G1
  have fG : app j (Gam y) = Gam y := G1.2
  have A1 : IsAdd (app j (add (Gam y) a)) (app j (Gam y)) (app j a) :=
    (dA.transfer e hbV hGV haV).mp ⟨oa, rfl⟩
  rw [hfix, fG] at A1
  exact ⟨fy, (add_inj oa A1.1 A1.2).symm⟩

/-! ## Assembly -/

theorem fp2_aux {C : V → V → Prop} {lam : V} (hC : GoodClass C) (hR : RestrClosed C)
    (hl : ProtoRank C lam) (hla : lam ⊆ a) (hy : Ord y) (hay : a ∈ y) (hβ : IsLimit β)
    (hbβ : add (Gam y) a ∈ β) (hmin : ∀ ρ, IsLimit ρ → add (Gam y) a ∈ ρ → β ⊆ ρ) :
    ∃ t : V, DCls C a y t := by
  have oa : Ord a := hy.mem hay
  have oG := Gam_ord hy
  have ob : Ord (add (Gam y) a) := add_ord oG oa
  have hGb : Gam y ⊆ add (Gam y) a := subset_add oa
  have hGβ : Gam y ∈ β := hβ.1.subset_mem oG hbβ hGb
  have hyβ : y ∈ β := hβ.1.mem_trans hGβ (self_mem_Gam hy)
  have haβ : a ∈ β := hβ.1.mem_trans hyβ hay
  have hlβ : lam ∈ β := hβ.1.subset_mem hl.1 haβ hla
  obtain ⟨j, c, hCj, hcrit, hc⟩ := hl.2 β hβ hlβ
  have e : Elementary (Vof β) j := hC.elem hCj
  have fb : app j (add (Gam y) a) = add (Gam y) a := top_fixed hβ e ob hbβ hmin
  obtain ⟨fy, fa⟩ := decode hβ e hy hay hbβ fb
  have hGyβ : G y ∈ β := hβ.1.subset_mem (G_ord hy) hGβ (G_subset_Gam hy)
  have fG : app j (G y) = G y := by
    have h := (Elementary.map_G hβ e hyβ hGyβ).2
    rw [fy] at h
    exact h
  have hCt : C (G y) (restr j (Vof (G y))) := hR β j (G y) hCj (G_isLimit hy) hGyβ fG
  have sub : G y ⊆ Vof (G y) := ord_subset_Vof (G_ord hy)
  have hyG : y ∈ G y := self_mem_G hy
  have haG : a ∈ G y := (G_ord hy).mem_trans hyG hay
  have hca : c ∈ a := hla c hc
  have hcG : c ∈ G y := (G_ord hy).mem_trans haG hca
  refine ⟨restr j (Vof (G y)), hy, hay, hCt, ?_, ?_, c, hca, hcrit.1, ?_, ?_⟩
  · rw [app_restr (sub a haG)]
    exact fa
  · rw [app_restr (sub y hyG)]
    exact fy
  · rw [app_restr (sub c hcG)]
    exact hcrit.2.1
  · intro x hx
    rw [app_restr (sub x ((G_ord hy).mem_trans hcG hx))]
    exact hcrit.2.2 x hx

end
end MCoding

section
variable {V : Type} [ZF V]

open MCoding in
/-- From class maps of all limit heights with small critical point to class maps fixing two
given ordinals: the pair `(a, y)` is coded into the height. -/
theorem fp2_of_protoRank {C : V → V → Prop} {lam a : V} (hC : GoodClass C) (hR : RestrClosed C)
    (hl : ProtoRank C lam) (ha : Ord a) (hla : lam ⊆ a) : FP2 C a := by
  intro y hy hay
  have ob : Ord (add (Gam y) a) := add_ord (Gam_ord hy) ha
  obtain ⟨hβ, hbβ, hmin⟩ := nextLim_spec ob
  exact fp2_aux hC hR hl hla hy hay hβ hbβ hmin

end
end Bk
