import MElem

/-!
# The images of the ordinals under the class maps cannot all be bounded

`not_all_bdd : GoodClass C → Ord a → FP2 C a → ¬ ∀ x, Ord x → BddIm C a x`.

Assume all images are bounded.
1. uniform bounds `B x`, `Bs w`;
2. a global sequence `bq i` (the sup of the `Bs (bq k)`, `k ∈ i`), `θ = bq a`;
3. a closure ordinal `y ⊇ θ`: every value `app t x` (`x ∈ y`) is realised by a map of height below `y`;
4. a class map `j` of `Vof (G y)` fixing `a` and `y`, with critical point `c ∈ a`;
5. a local sequence `sq i` defined from the maps of height below `y`;
6. its graph `S` is definable in `Vof (G y)` from `a, y`, hence fixed by `j`;
7. `app j (sq c) = sq (app j c)` contains the value `app t' (sq c) = app j (sq c)`: contradiction.

All auxiliary definitions and lemmas live in the namespace `Bk.MBdd`.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

namespace MBdd

variable {C : V → V → Prop} {a x y z w i k u v t : V}

/-! ## Generalities -/

/-- `least p` is always an ordinal (`∅` when there is no witness). -/
theorem ord_least (p : V → Prop) : Ord (least p) := by
  unfold least
  rcases desc_empty_or (p := fun x => Ord x ∧ p x ∧ ∀ y, Ord y → p y → x ⊆ y) with h | h
  · rw [h]; exact ord_empty
  · exact h.1

/-- Two ordinals have a common strict upper bound. -/
theorem exists_above (hx : Ord x) (hy : Ord y) : ∃ z : V, Ord z ∧ x ∈ z ∧ y ∈ z := by
  rcases hx.mem_or_subset hy.succ with h | h
  · exact ⟨succ y, hy.succ, h, self_mem_succ y⟩
  · exact ⟨succ x, hx.succ, self_mem_succ x, mem_succ.mpr (.inl (h y (self_mem_succ y)))⟩

/-! ## Step 1: uniform bounds -/

/-- The least bound of the images of `x`. -/
def B (C : V → V → Prop) (a x : V) : V :=
  least (fun u => ∀ y t, x ∈ y → DCls C a y t → app t x ∈ u)

theorem B_spec (hC : GoodClass C) (H : ∀ x : V, Ord x → BddIm C a x) (hx : Ord x) :
    ∀ y t, x ∈ y → DCls C a y t → app t x ∈ B C a x := by
  have hdf : D₂ C := hC.df
  have dp : D₁ (fun u : V => ∀ y t, x ∈ y → DCls C a y t → app t x ∈ u) := by definable
  exact (least_spec (p := fun u : V => ∀ y t, x ∈ y → DCls C a y t → app t x ∈ u) dp (H x hx)).2.1

theorem defB (hC : GoodClass C) (a : V) : T₁ (fun x : V => B C a x) := by
  have hdf : D₂ C := hC.df
  have d : T₁ (fun x : V => B C a x) := by definable
  exact @d

/-- The least strict bound of the successors of the images of the ordinals `x ⊆ w`. -/
def Bs (C : V → V → Prop) (a w : V) : V :=
  least (fun u => ∀ x, Ord x → x ⊆ w → ∀ y t, x ∈ y → DCls C a y t → succ (app t x) ∈ u)

theorem Bs_spec (hC : GoodClass C) (H : ∀ x : V, Ord x → BddIm C a x) (hw : Ord w) :
    ∀ x, Ord x → x ⊆ w → ∀ y t, x ∈ y → DCls C a y t → succ (app t x) ∈ Bs C a w := by
  have hdf : D₂ C := hC.df
  have dB : T₁ (fun x : V => B C a x) := defB hC a
  have dp : D₁ (fun u : V => ∀ x, Ord x → x ⊆ w → ∀ y t, x ∈ y → DCls C a y t →
      succ (app t x) ∈ u) := by definable
  have hU : Ord (un (repl (succ w) (fun x : V => B C a x))) := by
    apply ord_un_of_ord_members
    intro m hm
    obtain ⟨x, _, rfl⟩ := (mem_repl dB).mp hm
    exact ord_least _
  have hex : ∃ u : V, Ord u ∧ ∀ x, Ord x → x ⊆ w → ∀ y t, x ∈ y → DCls C a y t →
      succ (app t x) ∈ u := by
    refine ⟨succ (un (repl (succ w) (fun x : V => B C a x))), hU.succ, ?_⟩
    intro x hx hxw y t hxy ht
    have h1 : app t x ∈ B C a x := B_spec hC H hx y t hxy ht
    have h2 : app t x ∈ un (repl (succ w) (fun x : V => B C a x)) :=
      mem_un.mpr ⟨B C a x, (mem_repl dB).mpr ⟨x, (hx.mem_succ_iff hw).mpr hxw, rfl⟩, h1⟩
    exact (hU.mem h2).succ_mem_of_mem hU h2
  exact (least_spec (p := fun u : V => ∀ x, Ord x → x ⊆ w → ∀ y t, x ∈ y → DCls C a y t →
      succ (app t x) ∈ u) dp hex).2.1

theorem self_mem_Bs (hC : GoodClass C) (ha : Ord a) (hfp : FP2 C a)
    (H : ∀ x : V, Ord x → BddIm C a x) (hw : Ord w) : w ∈ Bs C a w := by
  obtain ⟨y, hy, hwy, hay⟩ := exists_above hw ha
  obtain ⟨t, ht⟩ := hfp y hy hay
  have hβ : IsLimit (G y) := G_isLimit hy
  have e : Elementary (Vof (G y)) t := ht.elem hC
  have h1 : succ (app t w) ∈ Bs C a w := Bs_spec hC H hw w hw (subset_refl' w) y t hwy ht
  have h2 : w ⊆ app t w := e.ord_le hβ (hβ.1.mem_trans (self_mem_G hy) hwy)
  have oB : Ord (Bs C a w) := ord_least _
  exact oB.subset_mem hw (oB.mem_trans h1 (self_mem_succ _)) h2

theorem defBs (hC : GoodClass C) (a : V) : T₁ (fun w : V => Bs C a w) := by
  have hdf : D₂ C := hC.df
  have d : T₁ (fun w : V => Bs C a w) := by definable
  exact @d

/-! ## Step 2: the global sequence -/

def bStep (C : V → V → Prop) (a i g : V) : V :=
  least (fun u => ∀ k, k ∈ i → Bs C a (app g k) ⊆ u)

/-- `bq i` is the sup of the `Bs (bq k)`, `k ∈ i`. -/
def bq (C : V → V → Prop) (a i : V) : V := ordRec (bStep C a) i

theorem defbStep (hC : GoodClass C) (a : V) : T₂ (bStep C a) := by
  have hdf : D₂ C := hC.df
  have d : T₂ (fun i g : V => bStep C a i g) := by definable
  exact @d

theorem defbq (hC : GoodClass C) (a : V) : T₁ (fun i : V => bq C a i) :=
  defOrdRec (defbStep hC a)

theorem bq_eq (hC : GoodClass C) (hi : Ord i) :
    bq C a i = least (fun u => ∀ k, k ∈ i → Bs C a (bq C a k) ⊆ u) := by
  have hF : T₂ (bStep C a) := defbStep hC a
  have e : bq C a i = bStep C a i (graph i (ordRec (bStep C a))) := ordRec_eq hF hi
  have e2 : (fun u : V => ∀ k, k ∈ i → Bs C a (app (graph i (ordRec (bStep C a))) k) ⊆ u) =
      (fun u : V => ∀ k, k ∈ i → Bs C a (bq C a k) ⊆ u) := by
    funext u
    apply propext
    constructor
    · intro h k hk
      have := h k hk
      rw [app_graph_ordRec hF hk] at this
      exact this
    · intro h k hk
      rw [app_graph_ordRec hF hk]
      exact h k hk
  rw [e]
  exact congrArg least e2

theorem ord_bq (hC : GoodClass C) (hi : Ord i) : Ord (bq C a i) := by
  rw [bq_eq hC hi]
  exact ord_least _

theorem bq_spec (hC : GoodClass C) (hi : Ord i) (hk : k ∈ i) :
    Bs C a (bq C a k) ⊆ bq C a i := by
  have hdf : D₂ C := hC.df
  have dq : T₁ (fun k : V => Bs C a (bq C a k)) := by definable
  have dp : D₁ (fun u : V => ∀ k, k ∈ i → Bs C a (bq C a k) ⊆ u) := by definable
  have hU : Ord (un (repl i (fun k : V => Bs C a (bq C a k)))) := by
    apply ord_un_of_ord_members
    intro m hm
    obtain ⟨x, _, rfl⟩ := (mem_repl dq).mp hm
    exact ord_least _
  have hex : ∃ u : V, Ord u ∧ ∀ k, k ∈ i → Bs C a (bq C a k) ⊆ u :=
    ⟨_, hU, fun k hk => subset_un_of_mem ((mem_repl dq).mpr ⟨k, hk, rfl⟩)⟩
  rw [bq_eq hC hi]
  exact (least_spec (p := fun u : V => ∀ k, k ∈ i → Bs C a (bq C a k) ⊆ u) dp hex).2.1 k hk

theorem bq_mem (hC : GoodClass C) (ha : Ord a) (hfp : FP2 C a)
    (H : ∀ x : V, Ord x → BddIm C a x) (hi : Ord i) (hk : k ∈ i) : bq C a k ∈ bq C a i :=
  bq_spec hC hi hk _ (self_mem_Bs hC ha hfp H (ord_bq hC (hi.mem hk)))

/-! ## Step 3: a closure ordinal -/

/-- The least height realising the value `v` at `x`. -/
def hgt (C : V → V → Prop) (a x v : V) : V :=
  least (fun y' => ∃ t', x ∈ y' ∧ DCls C a y' t' ∧ app t' x = v)

/-- A strict bound of the least heights realising the values at `x`. -/
def Hx (C : V → V → Prop) (a x : V) : V :=
  un (repl (B C a x) (fun v => succ (hgt C a x v)))

theorem defhgt (hC : GoodClass C) (a x : V) : T₁ (fun v : V => succ (hgt C a x v)) := by
  have hdf : D₂ C := hC.df
  have d : T₁ (fun v : V => succ (hgt C a x v)) := by definable
  exact @d

theorem defHx (hC : GoodClass C) (a : V) : T₁ (fun x : V => Hx C a x) := by
  have hdf : D₂ C := hC.df
  have d : T₁ (fun x : V => Hx C a x) := by definable
  exact @d

theorem ord_Hx (hC : GoodClass C) (a x : V) : Ord (Hx C a x) := by
  apply ord_un_of_ord_members
  intro m hm
  obtain ⟨v, _, rfl⟩ := (mem_repl (defhgt hC a x)).mp hm
  exact (ord_least _).succ

theorem Hx_spec (hC : GoodClass C) (H : ∀ x : V, Ord x → BddIm C a x) (hx : Ord x)
    (hxy : x ∈ y) (ht : DCls C a y t) :
    ∃ y', y' ∈ Hx C a x ∧ ∃ t', x ∈ y' ∧ DCls C a y' t' ∧ app t' x = app t x := by
  have hdf : D₂ C := hC.df
  have dp : D₁ (fun y' : V => ∃ t', x ∈ y' ∧ DCls C a y' t' ∧ app t' x = app t x) := by
    definable
  have hv : app t x ∈ B C a x := B_spec hC H hx y t hxy ht
  have hl := (least_spec (p := fun y' : V => ∃ t', x ∈ y' ∧ DCls C a y' t' ∧ app t' x = app t x)
    dp ⟨y, ht.1, t, hxy, ht, rfl⟩).2.1
  refine ⟨hgt C a x (app t x), ?_, hl⟩
  exact mem_un.mpr ⟨succ (hgt C a x (app t x)),
    (mem_repl (defhgt hC a x)).mpr ⟨app t x, hv, rfl⟩, self_mem_succ _⟩

/-- One step of the closure: add the bounds `Hx x`, `x ∈ z`. -/
def clStep (C : V → V → Prop) (a z : V) : V :=
  un (bin (up z z) (repl z (fun x => Hx C a x)))

def clSeq (C : V → V → Prop) (a y₀ : V) : V := omegaRec y₀ (clStep C a)

def clo (C : V → V → Prop) (a y₀ : V) : V :=
  un (repl (omega V) (fun n => app (clSeq C a y₀) n))

theorem defclStep (hC : GoodClass C) (a : V) : T₁ (clStep C a) := by
  have hdf : D₂ C := hC.df
  have d : T₁ (fun z : V => clStep C a z) := by definable
  exact @d

theorem ord_clStep (hC : GoodClass C) (hz : Ord z) : Ord (clStep C a z) := by
  apply ord_un_of_ord_members
  intro m hm
  rcases mem_bin.mp hm with h | h
  · have : m = z := (mem_up.mp h).elim id id
    exact this ▸ hz
  · obtain ⟨x, _, rfl⟩ := (mem_repl (defHx hC a)).mp h
    exact ord_Hx hC a x

theorem self_subset_clStep (C : V → V → Prop) (a z : V) : z ⊆ clStep C a z :=
  subset_un_of_mem (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl))))

theorem Hx_subset_clStep (hC : GoodClass C) (hx : x ∈ z) : Hx C a x ⊆ clStep C a z :=
  subset_un_of_mem (mem_bin.mpr (.inr ((mem_repl (defHx hC a)).mpr ⟨x, hx, rfl⟩)))

theorem ord_clSeq (hC : GoodClass C) {y₀ : V} (hy : Ord y₀) :
    ∀ n, n ∈ omega V → Ord (app (clSeq C a y₀) n) := by
  have dp : D₁ (fun n : V => Ord (app (clSeq C a y₀) n)) := by definable
  apply omega_induction (fun n : V => Ord (app (clSeq C a y₀) n)) dp
  · unfold clSeq
    rw [omegaRec_zero (defclStep hC a)]
    exact hy
  · intro n hn ih
    unfold clSeq at ih ⊢
    rw [omegaRec_succ (defclStep hC a) hn]
    exact ord_clStep hC ih

theorem mem_clo {y₀ : V} :
    z ∈ clo C a y₀ ↔ ∃ n, n ∈ omega V ∧ z ∈ app (clSeq C a y₀) n := by
  have df : T₁ (fun n : V => app (clSeq C a y₀) n) := by definable
  unfold clo
  rw [mem_un]
  constructor
  · rintro ⟨m, hm, hzm⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hm
    exact ⟨n, hn, hzm⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨_, (mem_repl df).mpr ⟨n, hn, rfl⟩, hz⟩

theorem ord_clo (hC : GoodClass C) {y₀ : V} (hy : Ord y₀) : Ord (clo C a y₀) := by
  have df : T₁ (fun n : V => app (clSeq C a y₀) n) := by definable
  apply ord_un_of_ord_members
  intro m hm
  obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hm
  exact ord_clSeq hC hy n hn

theorem subset_clo (hC : GoodClass C) (a y₀ : V) : y₀ ⊆ clo C a y₀ := by
  intro z hz
  refine mem_clo.mpr ⟨∅, empty_mem_omega, ?_⟩
  unfold clSeq
  rw [omegaRec_zero (defclStep hC a)]
  exact hz

theorem Hx_subset_clo (hC : GoodClass C) {y₀ : V} (hx : x ∈ clo C a y₀) :
    Hx C a x ⊆ clo C a y₀ := by
  obtain ⟨n, hn, hxn⟩ := mem_clo.mp hx
  intro z hz
  refine mem_clo.mpr ⟨succ n, succ_mem_omega hn, ?_⟩
  unfold clSeq at hxn ⊢
  rw [omegaRec_succ (defclStep hC a) hn]
  exact Hx_subset_clStep hC hxn z hz

/-- The closure property (Cl) of an ordinal `y`. -/
def Closed (C : V → V → Prop) (a y : V) : Prop :=
  ∀ x, x ∈ y → ∀ y'' t, x ∈ y'' → DCls C a y'' t →
    ∃ y', y' ∈ y ∧ ∃ t', x ∈ y' ∧ DCls C a y' t' ∧ app t' x = app t x

theorem exists_closure (hC : GoodClass C) (H : ∀ x : V, Ord x → BddIm C a x) (ha : Ord a)
    {θ : V} (hθ : Ord θ) : ∃ y : V, Ord y ∧ θ ⊆ y ∧ a ∈ y ∧ Closed C a y := by
  obtain ⟨y₀, hy₀, hθy, hay⟩ := exists_above hθ ha
  have oy := ord_clo (a := a) hC hy₀
  refine ⟨clo C a y₀, oy, ?_, subset_clo hC a y₀ a hay, ?_⟩
  · intro z hz
    exact subset_clo hC a y₀ z (hy₀.mem_trans hθy hz)
  · intro x hx y'' t hxy ht
    obtain ⟨y', hy', h⟩ := Hx_spec hC H (oy.mem hx) hxy ht
    exact ⟨y', Hx_subset_clo hC hx y' hy', h⟩

/-! ## Step 5: the local sequence -/

def sStep (C : V → V → Prop) (a y i g : V) : V :=
  sep y (fun u => ∃ k, k ∈ i ∧ ∃ y', y' ∈ y ∧ ∃ t, app g k ∈ y' ∧ DCls C a y' t ∧
    u ∈ succ (succ (app t (app g k))))

/-- The local sequence: `sq i` collects, inside `y`, the ordinals `≤ succ (app t (sq k))` for
`k ∈ i` and `t` a class map of height below `y`. -/
def sq (C : V → V → Prop) (a y i : V) : V := ordRec (sStep C a y) i

theorem defsStep (hC : GoodClass C) (a y : V) : T₂ (sStep C a y) := by
  have hdf : D₂ C := hC.df
  have d : T₂ (fun i g : V => sStep C a y i g) := by definable
  exact @d

theorem defsq (hC : GoodClass C) (a y : V) : T₁ (fun i : V => sq C a y i) :=
  defOrdRec (defsStep hC a y)

theorem mem_sStep (hC : GoodClass C) {g : V} :
    u ∈ sStep C a y i g ↔ u ∈ y ∧ ∃ k, k ∈ i ∧ ∃ y', y' ∈ y ∧ ∃ t, app g k ∈ y' ∧
      DCls C a y' t ∧ u ∈ succ (succ (app t (app g k))) := by
  have hdf : D₂ C := hC.df
  have dp : D₁ (fun u : V => ∃ k, k ∈ i ∧ ∃ y', y' ∈ y ∧ ∃ t, app g k ∈ y' ∧
      DCls C a y' t ∧ u ∈ succ (succ (app t (app g k)))) := by definable
  unfold sStep
  exact mem_sep dp

theorem mem_sq (hC : GoodClass C) (hi : Ord i) :
    u ∈ sq C a y i ↔ u ∈ y ∧ ∃ k, k ∈ i ∧ ∃ y', y' ∈ y ∧ ∃ t, sq C a y k ∈ y' ∧
      DCls C a y' t ∧ u ∈ succ (succ (app t (sq C a y k))) := by
  have hF : T₂ (sStep C a y) := defsStep hC a y
  have e : sq C a y i = sStep C a y i (graph i (ordRec (sStep C a y))) := ordRec_eq hF hi
  rw [e, mem_sStep hC]
  constructor
  · rintro ⟨hu, k, hk, y', hy', t, h1, h2, h3⟩
    rw [app_graph_ordRec hF hk] at h1 h3
    exact ⟨hu, k, hk, y', hy', t, h1, h2, h3⟩
  · rintro ⟨hu, k, hk, y', hy', t, h1, h2, h3⟩
    refine ⟨hu, k, hk, y', hy', t, ?_, h2, ?_⟩
    · rw [app_graph_ordRec hF hk]; exact h1
    · rw [app_graph_ordRec hF hk]; exact h3

/-- (a) -/
theorem sq_subset (hC : GoodClass C) (hi : Ord i) : sq C a y i ⊆ y :=
  fun _ hu => ((mem_sq hC hi).mp hu).1

theorem ord_sq (hC : GoodClass C) (hy : Ord y) (hi : Ord i) : Ord (sq C a y i) := by
  refine ⟨?_, fun m hm => (hy.mem (sq_subset hC hi m hm)).1⟩
  intro u hu v hv
  obtain ⟨huy, k, hk, y', hy', t, h1, h2, h3⟩ := (mem_sq hC hi).mp hu
  have o : Ord (app t (sq C a y k)) := h2.1.mem (h2.lt hC h1)
  exact (mem_sq hC hi).mpr ⟨hy.mem_trans huy hv, k, hk, y', hy', t, h1, h2,
    o.succ.succ.mem_trans h3 hv⟩

/-- (b) the local sequence is bounded by the global one. -/
theorem sq_subset_bq (hC : GoodClass C) (H : ∀ x : V, Ord x → BddIm C a x) (hy : Ord y) :
    ∀ i : V, Ord i → sq C a y i ⊆ bq C a i := by
  have hdf : D₂ C := hC.df
  have dp : D₁ (fun i : V => sq C a y i ⊆ bq C a i) := by definable
  apply ord_induction (fun i : V => sq C a y i ⊆ bq C a i) dp
  intro i hi ih u hu
  obtain ⟨_, k, hk, y', _, t, h1, h2, h3⟩ := (mem_sq hC hi).mp hu
  have ok : Ord k := hi.mem hk
  have h4 : succ (app t (sq C a y k)) ∈ Bs C a (bq C a k) :=
    Bs_spec hC H (ord_bq hC ok) (sq C a y k) (ord_sq hC hy ok) (ih k hk) y' t h1 h2
  have h5 : succ (app t (sq C a y k)) ∈ bq C a i := bq_spec hC hi hk _ h4
  have ob : Ord (bq C a i) := ord_bq hC hi
  exact ((ob.mem h5).succ_subset_iff ob).mpr h5 u h3

/-- (d) -/
theorem sq_mono (hC : GoodClass C) (hi : Ord i) (hk : Ord k) (hki : k ⊆ i) :
    sq C a y k ⊆ sq C a y i := by
  intro u hu
  obtain ⟨huy, m, hm, h⟩ := (mem_sq hC hk).mp hu
  exact (mem_sq hC hi).mpr ⟨huy, m, hki m hm, h⟩

/-- (e) -/
theorem sq_val (hC : GoodClass C) (hy : Ord y) (hi : Ord i) (hk : k ∈ i) {y' : V}
    (hy' : y' ∈ y) (h1 : sq C a y k ∈ y') (ht : DCls C a y' t) :
    app t (sq C a y k) ∈ sq C a y i :=
  (mem_sq hC hi).mpr ⟨hy.mem_trans hy' (ht.lt hC h1), k, hk, y', hy', t, h1, ht,
    mem_succ.mpr (.inl (self_mem_succ _))⟩

/-! ## Step 6: the graph of the local sequence is definable in `Vof (G y)` -/

/-- The defining clause of the graph of the local sequence, relativised to `Vof β`. -/
def Psi (C : V → V → Prop) (β g a y : V) : Prop :=
  IsFun g a y ∧ ∀ i, i ∈ a → ∀ u, u ∈ y → (u ∈ app g i ↔ ∃ k, k ∈ i ∧ ∃ y', y' ∈ y ∧
    ∃ t, t ∈ Vof β ∧ ∃ γ, γ ∈ Vof β ∧ IsG γ y' ∧ Ord y' ∧ a ∈ y' ∧ C γ t ∧ app t a = a ∧
      app t y' = y' ∧ (∃ c, c ∈ a ∧ CriticalAt t c) ∧ app g k ∈ y' ∧
      u ∈ succ (succ (app t (app g k))))

theorem Psi_rd (hC : GoodClass C) {β : V} (hβ : IsLimit β) :
    RD₃ (Vof β) (fun g a y : V => Psi C β g a y) := by
  have hl : RD₂ (Vof β) C := hC.loc β hβ
  unfold Psi
  vdef

theorem Psi_graph (hC : GoodClass C) (hy : Ord y) (hay : a ∈ y)
    (hS : ∀ i, i ∈ a → sq C a y i ∈ y) :
    Psi C (G y) (graph a (fun i : V => sq C a y i)) a y := by
  have dS : T₁ (fun i : V => sq C a y i) := defsq hC a y
  have oa : Ord a := hy.mem hay
  have hβ : IsLimit (G y) := G_isLimit hy
  refine ⟨isFun_graph dS hS, ?_⟩
  intro i hi u hu
  rw [app_graph dS hi, mem_sq hC (oa.mem hi)]
  constructor
  · rintro ⟨_, k, hk, y', hy', t, h1, h2, h3⟩
    have hka : k ∈ a := oa.mem_trans hi hk
    have hG : G y' ∈ G y := G_mem_G hy hy'
    refine ⟨k, hk, y', hy', t, h2.mem_Vof hC hβ hG, G y',
      (Vof_lim_ord hβ (G_ord h2.1)).mpr hG, ⟨h2.1, rfl⟩, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
      h2.2.2.2.2.1, h2.2.2.2.2.2, ?_, ?_⟩
    · rw [app_graph dS hka]; exact h1
    · rw [app_graph dS hka]; exact h3
  · rintro ⟨k, hk, y', hy', t, _, γ, _, ⟨oy', rfl⟩, _, hay', hCt, hta, hty, hc, h1, h3⟩
    have hka : k ∈ a := oa.mem_trans hi hk
    rw [app_graph dS hka] at h1 h3
    exact ⟨hu, k, hk, y', hy', t, h1, ⟨oy', hay', hCt, hta, hty, hc⟩, h3⟩

theorem Psi_unique (hy : Ord y) (ha : Ord a) {β g g' : V} (h : Psi C β g a y)
    (h' : Psi C β g' a y) : g = g' := by
  have dp : D₁ (fun i : V => app g i = app g' i) := by definable
  have key : ∀ i, i ∈ a → app g i = app g' i := by
    apply ha.induction (fun i : V => app g i = app g' i) dp
    intro i hi ih
    have hgi : app g i ∈ y := h.1.app hi
    have hgi' : app g' i ∈ y := h'.1.app hi
    apply ext
    intro u
    constructor
    · intro hu
      have huy : u ∈ y := hy.mem_trans hgi hu
      obtain ⟨k, hk, y', hy', t, ht, γ, hγ, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
        (h.2 i hi u huy).mp hu
      rw [ih k hk] at e8 e9
      exact (h'.2 i hi u huy).mpr ⟨k, hk, y', hy', t, ht, γ, hγ, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
    · intro hu
      have huy : u ∈ y := hy.mem_trans hgi' hu
      obtain ⟨k, hk, y', hy', t, ht, γ, hγ, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
        (h'.2 i hi u huy).mp hu
      rw [← ih k hk] at e8 e9
      exact (h.2 i hi u huy).mpr ⟨k, hk, y', hy', t, ht, γ, hγ, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  exact h.1.ext h'.1 key

end MBdd

/-! ## Steps 4 and 7: the contradiction -/

/-- The images of the ordinals under the class maps cannot all be bounded. -/
theorem not_all_bdd {C : V → V → Prop} {a : V} (hC : GoodClass C) (ha : Ord a) (hfp : FP2 C a) :
    ¬ ∀ x : V, Ord x → BddIm C a x := by
  intro H
  -- steps 2 and 3: the closure ordinal above `θ = bq a`
  obtain ⟨y, hy, hθy, hay, hcl⟩ :=
    MBdd.exists_closure hC H ha (MBdd.ord_bq (a := a) (i := a) hC ha)
  -- step 4: a class map fixing `a` and `y`
  obtain ⟨j, hj⟩ := hfp y hy hay
  have hβ : IsLimit (G y) := G_isLimit hy
  have e : Elementary (Vof (G y)) j := hj.elem hC
  obtain ⟨_, _, _, hja, hjy, c, hca, hcrit⟩ := id hj
  have hyβ : y ∈ G y := self_mem_G hy
  have haβ : a ∈ G y := hβ.1.mem_trans hyβ hay
  have hcβ : c ∈ G y := hβ.1.mem_trans haβ hca
  have haM : a ∈ Vof (G y) := (Vof_lim_ord hβ ha).mpr haβ
  have hyM : y ∈ Vof (G y) := (Vof_lim_ord hβ hy).mpr hyβ
  have oc : Ord c := ha.mem hca
  have hcM : c ∈ Vof (G y) := (Vof_lim_ord hβ oc).mpr hcβ
  -- step 5: the local sequence and its graph
  have hsy : ∀ i, i ∈ a → MBdd.sq C a y i ∈ y := fun i hi =>
    hy.subset_mem (MBdd.ord_sq hC hy (ha.mem hi))
      (hθy _ (MBdd.bq_mem hC ha hfp H ha hi)) (MBdd.sq_subset_bq hC H hy i (ha.mem hi))
  have dS : T₁ (fun i : V => MBdd.sq C a y i) := MBdd.defsq hC a y
  have hSfun : IsFun (graph a (fun i : V => MBdd.sq C a y i)) a y := isFun_graph dS hsy
  have hSM : graph a (fun i : V => MBdd.sq C a y i) ∈ Vof (G y) := Vof_lim_fun hβ hSfun haM hyM
  -- step 6: the graph is fixed by `j`
  have hΨ : MBdd.Psi C (G y) (graph a (fun i : V => MBdd.sq C a y i)) a y :=
    MBdd.Psi_graph hC hy hay hsy
  have hΨ' : MBdd.Psi C (G y) (app j (graph a (fun i : V => MBdd.sq C a y i))) (app j a)
      (app j y) :=
    (e.transfer₃ (p := fun g a' y' : V => MBdd.Psi C (G y) g a' y') (MBdd.Psi_rd hC hβ)
      hSM haM hyM).mp hΨ
  rw [hja, hjy] at hΨ'
  have hjS : app j (graph a (fun i : V => MBdd.sq C a y i)) =
      graph a (fun i : V => MBdd.sq C a y i) := MBdd.Psi_unique hy ha hΨ' hΨ
  -- step 7
  have hjc : app j c ∈ a := e.lt_of_fixed hβ haβ hja hca
  have hcj : c ∈ app j c := e.crit_lt hβ hcrit hcβ
  have ojc : Ord (app j c) := ha.mem hjc
  have h1 : app j (MBdd.sq C a y c) = MBdd.sq C a y (app j c) := by
    have h := e.map_app hβ hSM hcM
    rw [hjS, app_graph dS hca, app_graph dS hjc] at h
    exact h
  obtain ⟨y', hy', t', h2, h3, h4⟩ := hcl (MBdd.sq C a y c) (hsy c hca) y j (hsy c hca) hj
  have h5 : app t' (MBdd.sq C a y c) ∈ MBdd.sq C a y (succ c) :=
    MBdd.sq_val hC hy oc.succ (self_mem_succ c) hy' h2 h3
  have h6 : MBdd.sq C a y (succ c) ⊆ MBdd.sq C a y (app j c) :=
    MBdd.sq_mono hC ojc oc.succ ((oc.succ_subset_iff ojc).mpr hcj)
  have h7 := h6 _ h5
  rw [← h1, ← h4] at h7
  exact mem_not_self _ h7

end
end Bk
