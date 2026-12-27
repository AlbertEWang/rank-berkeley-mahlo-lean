import MSat
import MG
import MRel
import Conclusion

/-!
# Shared definitions for the weakly Mahlo theorem

Everything here is a definition (no proofs to fill in).  `a` is a fixed ordinal, `ν = nextLim a`.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-- A definable class of elementary self-maps of levels `Vof γ`, `γ` a limit ordinal.
`C γ t` is read "`t` is a good map of `Vof γ`".
* `df`  : the class is definable in the ambient model (so Separation/Replacement/least apply);
* `loc` : inside every limit level `Vof β` the class (restricted to `γ, t ∈ Vof β`) is definable
  without parameters, hence preserved by every elementary self-map of `Vof β`. -/
structure GoodClass (C : V → V → Prop) : Prop where
  lim : ∀ {γ t : V}, C γ t → IsLimit γ
  elem : ∀ {γ t : V}, C γ t → Elementary (Vof γ) t
  df : D₂ C
  loc : ∀ β : V, IsLimit β → RD₂ (Vof β) C

/-- The maps of height `G y` in the class which fix `a` and `y` and have critical point below `a`. -/
def DCls (C : V → V → Prop) (a y t : V) : Prop :=
  Ord y ∧ a ∈ y ∧ C (G y) t ∧ app t a = a ∧ app t y = y ∧ ∃ c : V, c ∈ a ∧ CriticalAt t c

/-- Two-parameter fixing property: above `a` every ordinal `y` is fixed by some class map of
height `G y` which also fixes `a` and has critical point below `a`. -/
def FP2 (C : V → V → Prop) (a : V) : Prop :=
  ∀ y : V, Ord y → a ∈ y → ∃ t : V, DCls C a y t

/-- The images of the ordinal `x` under the maps of `DCls` (of all heights above `x`) are bounded. -/
def BddIm (C : V → V → Prop) (a x : V) : Prop :=
  ∃ u : V, Ord u ∧ ∀ y t : V, x ∈ y → DCls C a y t → app t x ∈ u

/-- A candidate (fork): two class maps which fix `a`, have critical points below `a`, agree on
`Vof (nextLim a)`, and send some ordinal `x` above `nextLim a` to different places, with room. -/
def Cand (C : V → V → Prop) (a d σ e τ x : V) : Prop :=
  C σ d ∧ C τ e ∧ app d a = a ∧ app e a = a ∧
  (∃ c : V, c ∈ a ∧ CriticalAt d c) ∧ (∃ c : V, c ∈ a ∧ CriticalAt e c) ∧
  (∀ z : V, z ∈ Vof (nextLim a) → app d z = app e z) ∧
  Ord x ∧ nextLim a ∈ x ∧ x ∈ σ ∧ x ∈ τ ∧ app d x ∈ app e x ∧
  G (app d x) ⊆ σ ∧ G (app e x) ⊆ τ

/-- The situation reached from a minimal candidate: `d` fixes `κ`, `e` moves it to `L`, and the two
maps agree on the ordinals below `κ`. -/
structure Apex (a κ L d σ e τ : V) : Prop where
  orda : Ord a
  hσ : IsLimit σ
  hτ : IsLimit τ
  ed : Elementary (Vof σ) d
  ee : Elementary (Vof τ) e
  ordκ : Ord κ
  νκ : nextLim a ∈ κ
  κσ : κ ∈ σ
  κτ : κ ∈ τ
  dκ : app d κ = κ
  eκ : app e κ = L
  κL : κ ∈ L
  agree : ∀ i : V, i ∈ κ → app d i = app e i

/-- `κ` is regular uncountable and every club subset of `κ` contains a regular uncountable
cardinal (the regular cardinals below `κ` are stationary in `κ`). -/
def WeaklyMahlo (κ : V) : Prop :=
  RegularUncountable κ ∧ ∀ S : V, ClubAt κ S → ∃ ρ : V, ρ ∈ S ∧ RegularUncountable ρ

/-- Restriction of a map to a set. -/
def restr (j W : V) : V := graph W (app j)

theorem restr_df {Γ : Ctx V} {u v : Γ.I → V} (du : DT Γ u) (dv : DT Γ v) :
    DT Γ (fun i => restr (u i) (v i)) := by
  unfold restr
  definable

/-- The class is closed under restriction to fixed limit levels. -/
def RestrClosed (C : V → V → Prop) : Prop :=
  ∀ β j γ : V, C β j → IsLimit γ → γ ∈ β → app j γ = γ → C γ (restr j (Vof γ))

/-- Critical points of class maps of all limit heights above `lam` occur below `lam`. -/
def ProtoRank (C : V → V → Prop) (lam : V) : Prop :=
  Ord lam ∧ ∀ β : V, IsLimit β → lam ∈ β → ∃ j c : V, C β j ∧ CriticalAt j c ∧ c ∈ lam

/-- The internally elementary self-maps of limit levels (elementarity with respect to the
model's own satisfaction relation `Sat`, i.e. for all formula codes of the model). -/
def CInt (γ t : V) : Prop := IsLimit γ ∧ IElem (Vof γ) t

/-- `lam` is rank Berkeley: for all `α < lam ≤ β` there is an (internally) elementary
`j : V_β → V_β` with `α < crit j < lam`. -/
def RankBerkeley (lam : V) : Prop :=
  Ord lam ∧ lam ≠ ∅ ∧ ∀ α : V, α ∈ lam → ∀ β : V, Ord β → lam ⊆ β →
    ∃ j c : V, IElem (Vof β) j ∧ CriticalAt j c ∧ α ∈ c ∧ c ∈ lam

/-- `γ = G x` as a relation (used inside levels, where `G` is not a total operation). -/
def IsG (γ x : V) : Prop := Ord x ∧ γ = G x

end
end Bk
