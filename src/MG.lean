import MVof

/-!
# The room function `G`

`G y` is the least limit ordinal `ρ` with `y ∈ ρ` and `G x ∈ ρ` for all `x ∈ y`.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]
variable {x y z β : V}

/-- One step of the recursion defining `G`. -/
def GStep (y g : V) : V :=
  least (fun ρ => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → app g x ∈ ρ)

theorem GStep_df {Γ : Ctx V} {u v : Γ.I → V} (du : DT Γ u) (dv : DT Γ v) :
    DT Γ (fun i => GStep (u i) (v i)) := by
  unfold GStep
  definable

theorem defGStep : T₂ (GStep (V := V)) := by
  intro Γ u v du dv
  exact GStep_df du dv

/-- The room function. -/
def G (y : V) : V := ordRec GStep y

theorem G_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) : DT Γ (fun i => G (u i)) := by
  unfold G
  definable

theorem defG : T₁ (G (V := V)) := by
  intro Γ u du
  exact G_df du

theorem G_eq_least (hy : Ord y) :
    G y = least (fun ρ => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → G x ∈ ρ) := by
  have e : G y = GStep y (graph y G) := ordRec_eq defGStep hy
  have e2 : (fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → app (graph y G) x ∈ ρ) =
      (fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → G x ∈ ρ) := by
    funext ρ
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun x hx => by rw [← app_graph defG hx]; exact h3 x hx⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun x hx => by rw [app_graph defG hx]; exact h3 x hx⟩
  rw [e]
  exact congrArg least e2

private theorem G_exists_aux (hy : Ord y) (ih : ∀ x, x ∈ y → Ord (G x)) :
    ∃ ρ : V, Ord ρ ∧ (IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → G x ∈ ρ) := by
  have hA : ∀ a, a ∈ bin (up y y) (repl y G) → Ord a := by
    intro a ha
    rcases mem_bin.mp ha with h | h
    · have : a = y := (mem_up.mp h).elim id id
      exact this ▸ hy
    · obtain ⟨x, hx, rfl⟩ := (mem_repl defG).mp h
      exact ih x hx
  have oβ : Ord (un (bin (up y y) (repl y G))) := ord_un_of_ord_members hA
  obtain ⟨hl, hm, _⟩ := nextLim_spec oβ
  refine ⟨_, hl.1, hl, ?_, ?_⟩
  · exact hl.1.subset_mem hy hm
      (subset_un_of_mem (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))))
  · intro x hx
    exact hl.1.subset_mem (ih x hx) hm
      (subset_un_of_mem (mem_bin.mpr (.inr ((mem_repl defG).mpr ⟨x, hx, rfl⟩))))

private theorem G_spec_aux (hy : Ord y) (ih : ∀ x, x ∈ y → Ord (G x)) :
    IsLimit (G y) ∧ y ∈ G y ∧ (∀ x, x ∈ y → G x ∈ G y) ∧
    ∀ ρ, IsLimit ρ → y ∈ ρ → (∀ x, x ∈ y → G x ∈ ρ) → G y ⊆ ρ := by
  have dp : D₁ (fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → G x ∈ ρ) := by definable
  obtain ⟨_, ⟨h1, h2, h3⟩, h4⟩ :=
    least_spec (p := fun ρ : V => IsLimit ρ ∧ y ∈ ρ ∧ ∀ x, x ∈ y → G x ∈ ρ) dp
      (G_exists_aux hy ih)
  rw [← G_eq_least hy] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, fun ρ hρ hyρ hxρ => h4 ρ hρ.1 ⟨hρ, hyρ, hxρ⟩⟩

theorem G_isLimit (hy : Ord y) : IsLimit (G y) := by
  refine ord_induction (fun y => IsLimit (G y)) (by definable) ?_ y hy
  intro a ha ih
  exact (G_spec_aux ha (fun x hx => (ih x hx).1)).1

theorem G_ord (hy : Ord y) : Ord (G y) := (G_isLimit hy).1

theorem G_spec (hy : Ord y) : IsLimit (G y) ∧ y ∈ G y ∧ (∀ x, x ∈ y → G x ∈ G y) ∧
    ∀ ρ, IsLimit ρ → y ∈ ρ → (∀ x, x ∈ y → G x ∈ ρ) → G y ⊆ ρ :=
  G_spec_aux hy (fun _ hx => G_ord (hy.mem hx))

theorem self_mem_G (hy : Ord y) : y ∈ G y := (G_spec hy).2.1

theorem G_mem_G (hy : Ord y) (hx : x ∈ y) : G x ∈ G y := (G_spec hy).2.2.1 x hx

theorem G_room (hy : Ord y) (hx : x ∈ y) : nextLim (G x) ⊆ G y :=
  (nextLim_spec (G_ord (hy.mem hx))).2.2 _ (G_isLimit hy) (G_mem_G hy hx)

theorem G_mono (hx : Ord x) (hy : Ord y) (h : x ⊆ y) : G x ⊆ G y := by
  obtain ⟨h1, h2, h3, _⟩ := G_spec hy
  exact (G_spec hx).2.2.2 _ h1 (h1.1.subset_mem hx h2 h) (fun z hz => h3 z (h z hz))

theorem G_mem_iff (hx : Ord x) (hy : Ord y) : G x ∈ G y ↔ x ∈ y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact mem_not_self _ (G_mono hy hx (hy.of_not_mem hx hn) _ h)
  · exact G_mem_G hy

theorem G_inj (hx : Ord x) (hy : Ord y) (h : G x = G y) : x = y := by
  rcases hx.trichotomy hy with h' | h' | h'
  · have := G_mem_G hy h'
    rw [h] at this
    exact (mem_not_self _ this).elim
  · exact h'
  · have := G_mem_G hx h'
    rw [h] at this
    exact (mem_not_self _ this).elim

theorem G_subset_iff (hx : Ord x) (hy : Ord y) : G x ⊆ G y ↔ x ⊆ y := by
  constructor
  · intro h
    apply (hy.not_mem_iff hx).mp
    intro hyx
    exact mem_not_self _ (h _ (G_mem_G hx hyx))
  · exact G_mono hx hy

/-! ### local characterisation of the graph of `G` -/

def GClause (g y : V) : Prop :=
  IsFun g (succ y) (succ (G y)) ∧ ∀ i, i ∈ succ y →
    IsLimit (app g i) ∧ i ∈ app g i ∧ (∀ k, k ∈ i → app g k ∈ app g i) ∧
    ∀ ρ, ρ ∈ app g i → ¬ (IsLimit ρ ∧ i ∈ ρ ∧ ∀ k, k ∈ i → app g k ∈ ρ)

theorem GClause_df {Γ : Ctx V} {u v : Γ.I → V} (du : DT Γ u) (dv : DT Γ v) :
    DP Γ (fun i => GClause (u i) (v i)) := by
  unfold GClause
  definable

theorem isFun_graph_G (hy : Ord y) : IsFun (graph (succ y) G) (succ y) (succ (G y)) := by
  apply isFun_graph defG
  intro i hi
  have oi := hy.succ.mem hi
  exact ((G_ord oi).mem_succ_iff (G_ord hy)).mpr (G_mono oi hy ((oi.mem_succ_iff hy).mp hi))

theorem G_graph_clause (hy : Ord y) : GClause (graph (succ y) G) y := by
  refine ⟨isFun_graph_G hy, ?_⟩
  intro i hi
  have oi := hy.succ.mem hi
  obtain ⟨h1, h2, h3, h4⟩ := G_spec oi
  have ek : ∀ k, k ∈ i → app (graph (succ y) G) k = G k :=
    fun k hk => app_graph defG (hy.succ.mem_trans hi hk)
  rw [app_graph defG hi]
  refine ⟨h1, h2, ?_, ?_⟩
  · intro k hk
    rw [ek k hk]
    exact h3 k hk
  · rintro ρ hρ ⟨l1, l2, l3⟩
    have hsub : G i ⊆ ρ := h4 ρ l1 l2 (fun k hk => by rw [← ek k hk]; exact l3 k hk)
    exact mem_not_self ρ (hsub ρ hρ)

theorem GClause.eq (hy : Ord y) {g : V} (h : GClause g y) : g = graph (succ y) G := by
  obtain ⟨hf, hc⟩ := h
  have key : ∀ i, i ∈ succ y → app g i = G i := by
    refine hy.succ.induction (fun i => app g i = G i) (by definable) ?_
    intro i hi ih
    have oi := hy.succ.mem hi
    obtain ⟨c1, c2, c3, c4⟩ := hc i hi
    obtain ⟨h1, h2, h3, h4⟩ := G_spec oi
    have s1 : G i ⊆ app g i := h4 _ c1 c2 (fun k hk => by rw [← ih k hk]; exact c3 k hk)
    apply Classical.byContradiction
    intro hne
    have hm : G i ∈ app g i := h1.1.mem_of_subset_ne c1.1 s1 (fun e => hne e.symm)
    exact c4 (G i) hm ⟨h1, h2, fun k hk => by rw [ih k hk]; exact h3 k hk⟩
  apply hf.ext (isFun_graph_G hy)
  intro i hi
  rw [app_graph defG hi]
  exact key i hi

theorem G_graph_mem (hβ : IsLimit β) (hy : Ord y) (h : G y ∈ β) :
    graph (succ y) G ∈ Vof β := by
  have oG := G_ord hy
  have hA : succ y ⊆ Vof (succ (G y)) := by
    intro z hz
    apply ord_subset_Vof oG.succ
    exact mem_succ.mpr (.inl ((hy.succ_subset_iff oG).mpr (self_mem_G hy) z hz))
  have hB : succ (G y) ⊆ Vof (succ (G y)) := ord_subset_Vof oG.succ
  have h3 := fun_mem_Vof oG.succ (isFun_graph_G hy) hA hB
  have h4 : succ (succ (succ (succ (G y)))) ∈ β :=
    hβ.2.2 _ (hβ.2.2 _ (hβ.2.2 _ (hβ.2.2 _ h)))
  exact (Vof_limit hβ).mpr ⟨_, h4, h3⟩

end
end Bk
