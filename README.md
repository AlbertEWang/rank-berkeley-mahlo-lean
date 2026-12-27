# 秩伯克利基数 ⟹ 弱马洛基数：Lean 4 机器验证

**Rank Berkeley ⟹ weakly Mahlo cardinals, checked in Lean 4** · [English below](#english)

## 这是什么

[hzyhhzy/large-cardinal-research](https://github.com/hzyhhzy/large-cardinal-research) 的笔记
[Rank-Berkeley-Mahlo.md](https://github.com/hzyhhzy/large-cardinal-research/blob/dbd38d1d69f10c240b806e2f6db9d87e9e9def2d/research-notes/Rank-Berkeley-Mahlo.md)
给出了一个纸面证明：在 ZF 中，如果存在秩伯克利基数，就有任意高的弱马洛基数。
这回答了 Goldberg《Measurable cardinals and choiceless axioms》的问题 5.2。
那个仓库说明这些结果是纸面论证，欢迎独立复核。本仓库就是一次这样的复核：把定理写成 Lean 4 并通过内核检查。

- **定理和纸面证明属于 hzyhhzy。** 这里只做了机器验证。
- Lean 代码由 Claude（Anthropic 的 AI 模型）应本仓库主人的要求写成，日期 2026-12-27。
  它建在上游 `berkeley/lean` 的 ZF 框架之上（提交 `dbd38d1`）。上游文件不在本仓库里，编译时要自己取。
- **命题里的定义还没有人类集合论专家审过。** 请把它当成等待复核的材料，不要当成定论。

## 证了什么

`src/MMain.lean`：

```lean
theorem rankBerkeley_weaklyMahlo {lam : V} (h : RankBerkeley lam) :
    ∀ a : V, Ord a → ∃ κ : V, a ∈ κ ∧ WeaklyMahlo κ
```

`V` 是上游 `ZF` 类的任意模型：外延、空集、对集、并集、幂集、无穷、正则，以及对带参数一阶可定义谓词和函数的分离与替换。没有选择公理。

定义在 `src/MDefs.lean`：

```lean
def RankBerkeley (lam : V) : Prop :=
  Ord lam ∧ lam ≠ ∅ ∧ ∀ α : V, α ∈ lam → ∀ β : V, Ord β → lam ⊆ β →
    ∃ j c : V, IElem (Vof β) j ∧ CriticalAt j c ∧ α ∈ c ∧ c ∈ lam

def WeaklyMahlo (κ : V) : Prop :=
  RegularUncountable κ ∧ ∀ S : V, ClubAt κ S → ∃ ρ : V, ρ ∈ S ∧ RegularUncountable ρ
```

- `Vof β` 是累积层级 V_β（`src/MVof.lean`）。
- `IElem M j`（`src/MSat.lean`）：`j` 是 `M` 到 `M` 的映射，并且对模型**内部**的全部公式编码和内部满足关系 `Sat` 初等。
  公式编码、满足关系都在模型里用递归定义，Tarski 条款是证出来的定理。
- `CriticalAt`、`RegularUncountable`、`ClubAt`、`Cardinal` 直接用上游的定义（`Core.lean`、`Conclusion.lean`）。
- 这里 `lam` 只要求是非零序数，没有要求是基数，所以假设不比原定义强。

实际用到的假设更弱（`protoRank_weaklyMahlo`）：只要每个极限层 V_β（β > lam）上有一个内部初等的自嵌入，临界点小于 lam。

## 核对了什么

- 16 个新模块（约 5700 行）连同它们依赖的上游模块，从空目录编译通过。源码里没有 `sorry`、`axiom`、`native_decide`。
- `#print axioms Bk.rankBerkeley_weaklyMahlo` 只列出 Lean 的三条标准公理：`propext`、`Classical.choice`、`Quot.sound`。
- `leanchecker --fresh MMain` 通过，也就是内核把全部声明独立重放了一遍。
- `src/MSanity.lean` 有三条防止命题空洞成立的引理：
  `WeaklyMahlo κ` 推出 κ 是正则不可数基数的极限；
  `RankBerkeley` 推出上游所用的外部初等性（`Elementary`）版本；
  恒等映射是内部初等的。

## 没核对什么

- 定义是否忠实于文献里的概念，只有写代码的 AI 自己检查过。
- 这验证的是「定理成立」，不是原笔记的每一步。形式化的证明路线重新安排过，见下一节。
- 原笔记第 4 节（迭代的马洛性）没有形式化。
- 秩伯克利基数本身是否与 ZF 矛盾，这里没有任何结论。

## 和纸面证明的三处不同

1. **对一个抽象的可定义类做论证。** 上游的 `Elementary` 是对元层次的全部公式量化的，在模型里不可定义，没法对它取最小。
   所以核心定理是对满足 `GoodClass` 的抽象类证的，再用内部初等性 `IElem` 实例化（`MInternal.lean`）。
2. **固定两个序数的办法不同。** 原笔记用序数配对函数和 V_{b+1}。这里把一对序数 a < y 编码成 `b = add (Gam y) a`，
   取 V_{b+ω} 上的嵌入。它自动固定最大的序数 b，于是固定解码出来的 y 和 a，再限制到 V_{G(y)}（`MCoding.lean`）。
3. **「像不可能都有界」这一步不用反射原理。** 思路和原笔记相同，但全局序列换成了在 V_{G(y)} 内部定义的一条局部序列，
   由固定 y 的嵌入来保持（`MBdd.lean`）。

## 模块

| 模块 | 行数 | 内容 |
| --- | ---: | --- |
| `MOrd` | 400 | 序数：极限、最小元、上确界、`nextLim`、序数递归 |
| `MVof` | 291 | 累积层级 `Vof α` |
| `MG` | 195 | 留出空间的函数 `G` |
| `MRel` | 920 | 相对化的可定义性演算、沿初等映射的转移定理、策略 `rdefinable` |
| `MSat` | 978 | 内部公式、内部满足关系 `Sat`、内部初等性 `IElem` |
| `MDefs` | 101 | 主证明和命题用到的定义 |
| `MRelLib` | 412 | 集合论常用概念在极限层内的可定义性规则，宏 `vdef` |
| `MElem` | 243 | 极限层上初等自嵌入的基本事实 |
| `MBdd` | 495 | 像不可能都有界 |
| `MFork` | 110 | 从无界的像得到分叉（两个在 V_ν 上相同、在 x 处不同的嵌入） |
| `MApex` | 333 | 取上像最小的分叉，原笔记的断言 1 和断言 2 |
| `MMahlo` | 305 | κ 正则，κ 以下的正则基数是驻集 |
| `MInternal` | 296 | 内部初等映射构成 `GoodClass`，并对限制封闭 |
| `MCoding` | 524 | 把两个序数编码进高度 |
| `MMain` | 66 | 组装，主定理 |
| `MSanity` | 45 | 三条健全性引理 |

## 怎么编译

需要 Lean 4.33.1 和 Python 3。不需要 Mathlib，也不用 Lake。

```sh
git clone https://github.com/hzyhhzy/large-cardinal-research
git -C large-cardinal-research checkout dbd38d1d69f10c240b806e2f6db9d87e9e9def2d
python3 build.py large-cardinal-research/berkeley/lean --check
```

脚本把上游的 `.lean` 文件原样复制到 `_build/`，和 `src/` 放在一起，按依赖顺序编译，最后用 `leanchecker` 重放。
在 4 核机器上全程约两分钟。

## 使用

hzyhhzy 可以随意使用、修改这些文件，或者并入他自己的仓库，不需要另行询问。

---

<a name="english"></a>

# English

## What this is

The note
[Rank-Berkeley-Mahlo.md](https://github.com/hzyhhzy/large-cardinal-research/blob/dbd38d1d69f10c240b806e2f6db9d87e9e9def2d/research-notes/Rank-Berkeley-Mahlo.md)
in [hzyhhzy/large-cardinal-research](https://github.com/hzyhhzy/large-cardinal-research) gives a paper proof that, in ZF,
a rank Berkeley cardinal yields arbitrarily large weakly Mahlo cardinals (Question 5.2 of Goldberg,
*Measurable cardinals and choiceless axioms*). That repository presents the result as a paper argument open to
independent review. This repository is one such review: the theorem stated and proved in Lean 4.

- **The theorem and the paper proof are hzyhhzy's.** This is only a machine check.
- The Lean code was written by Claude (Anthropic's AI model) at the request of this repository's owner, on 2026-12-27.
  It builds on the ZF framework in upstream `berkeley/lean` at commit `dbd38d1`. No upstream file is included here.
- **No human set theorist has reviewed the definitions in the statement.** Treat this as material awaiting review.

## Statement

See the Lean code above (`src/MMain.lean`, `src/MDefs.lean`). `V` is any model of the upstream `ZF` class, without
choice. `IElem M j` says that `j : M → M` is elementary for all formula codes of the model with respect to the model's
own satisfaction relation `Sat`, both defined by recursion inside the model, with the Tarski clauses proved as theorems.
`CriticalAt`, `RegularUncountable`, `ClubAt` and `Cardinal` are the upstream definitions. `lam` is only required to be
a nonzero ordinal.

The proof uses less than the hypothesis (`protoRank_weaklyMahlo`): an internally elementary self-map with critical
point below `lam` on every limit level V_β with β > lam.

## What was checked

- The 16 new modules (about 5700 lines) compile from an empty directory together with the upstream modules they
  import. They contain no `sorry`, `axiom` or `native_decide`.
- `#print axioms Bk.rankBerkeley_weaklyMahlo` lists only `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker --fresh MMain` succeeds.
- `src/MSanity.lean` proves three sanity lemmas: a `WeaklyMahlo` cardinal is a limit of regular uncountable
  cardinals; `RankBerkeley` implies the version with the external `Elementary` used upstream; identity maps are
  internally elementary.

## What was not checked

- Whether the definitions match the notions in the literature was examined only by the AI that wrote the code.
- This checks that the theorem holds. It is not a step-by-step check of the note, because the route was rearranged.
- Section 4 of the note (iterated Mahloness) is not formalised.
- Nothing here bears on whether a rank Berkeley cardinal is consistent with ZF.

## Three differences from the paper proof

1. **An abstract definable class.** The upstream `Elementary` quantifies over all formulas of the metatheory, so it is
   not definable in the model and one cannot minimise over it. The core argument is proved for an abstract class
   satisfying `GoodClass` and then instantiated with internal elementarity (`MInternal.lean`).
2. **Fixing two ordinals.** The note uses an ordinal pairing function and V_{b+1}. Here a pair a < y is coded as
   `b = add (Gam y) a`, and one takes an embedding of V_{b+ω}. It fixes the top ordinal b, hence the decoded y and a,
   and is then restricted to V_{G(y)} (`MCoding.lean`).
3. **No reflection principle in the unbounded-images step.** The idea is the note's, but the global sequence is
   replaced by a local sequence defined inside V_{G(y)}, which an embedding fixing y preserves (`MBdd.lean`).

## Building

Lean 4.33.1 and Python 3; no Mathlib, no Lake.

```sh
git clone https://github.com/hzyhhzy/large-cardinal-research
git -C large-cardinal-research checkout dbd38d1d69f10c240b806e2f6db9d87e9e9def2d
python3 build.py large-cardinal-research/berkeley/lean --check
```

The script copies the upstream `.lean` files unchanged into `_build/` next to `src/`, compiles in dependency order and
replays the result with `leanchecker`. About two minutes on four cores.

## Use

hzyhhzy is free to use, modify or merge these files into his own repository without asking.
