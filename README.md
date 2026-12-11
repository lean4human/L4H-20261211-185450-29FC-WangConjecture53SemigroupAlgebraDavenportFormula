# Guoqing Wang’s conjecture on the algebraic Davenport constant of finite semigroups

## Original statement

Let $S$ be a finite commutative semigroup and $K$ a field. Suppose that $K$ is a splitting field of $S$, or that $\operatorname{char}K=p$ for some prime $p$ and $\exp(S)$ is a power of $p$. Does the following equality always hold?

$$
d(S,K)=\max_{a\in S}\left\{\varepsilon_a D_{\bar a}(S/\mathcal H)+d\bigl(\Gamma(H_a),K\bigr)\right\},
\qquad
\varepsilon_a=
\begin{cases}
0 & \text{if }\langle a\rangle\text{ is a group},\\
1 & \text{otherwise}.
\end{cases}
$$

## Source or original work

Guoqing Wang, Semigroup rings and algebraically independent sequences with respect to idempotents in commutative semigroups, preprint dated September 23, 2025, version one. Section Five, Conjecture Five dot Three, page twenty-seven.

## Definitions and assumptions

Write $S$ additively. The positive cyclic subsemigroup $\langle s\rangle=\{ms:m\ge1\}$ has a unique idempotent $e(s)$. Its period is the least positive integer $n$ such that $(m+n)s=ms$ for all sufficiently large $m$. The exponent $\exp(S)$ is the least common multiple of the periods. If $\exp(S)=n$, the splitting condition means that $z^n=1$ has exactly $n$ roots in $K$. The group condition on $\langle a\rangle$ uses an identity in $\langle a\rangle$ itself.

The ordinary semigroup algebra $K[X;S]$ consists of finitely supported linear combinations of the basis vectors $X^s$ with multiplication $X^sX^t=X^{s+t}$. The invariant $d(S,K)$ is the supremum of the lengths of finite sequences $s_1,\ldots,s_\ell$ for which

$$
\prod_{i=1}^{\ell}\left(X^{s_i}-c_i X^{e(s_i)}\right)\ne 0\qquad\text{in }K[X;S]
$$

for every independent choice of $c_1,\ldots,c_\ell\in K\setminus\{0\}$. An unbounded set of finite lengths has supremum $\infty$, and the supremum is zero when no positive length qualifies.

Green’s congruence $\mathcal H$ identifies elements whose principal ideals $(a)=\{a\}\cup\{a+c:c\in S\}$ are equal. Write $H_a$ for the class of $a$ and $\bar a$ for its image in $S/\mathcal H$. The relative Davenport constant $D_{\bar a}(S/\mathcal H)$ is the supremum of lengths of sequences with sum $\bar a$ in the quotient that have no proper subsequence with that sum. The empty subsequence has sum equal to the identity when the quotient has an identity.

The Schützenberger translations $\Gamma(H_a)$ are the maps $x\mapsto c+x$ from $H_a$ to itself induced by $c\in S$ with $c+H_a\subseteq H_a$. They are identified as functions and composed as the semigroup operation. Apply the same definition of $d$ to these translations, taking its value to be zero for an empty carrier.

## Source attribution

Authors: Guoqing Wang

Location: September 2025 preprint, version one. Section Five, Conjecture Five dot Three, page twenty-seven. The definitions are in Section Two, pages four through nine. The quotient-image notation is in Theorem Three dot One, page ten.

Guoqing Wang posed the conjecture in the 2025 preprint and proved the upper bound in Theorem Three dot Two. The cited TrureTuring Lean theorem refutes the equality with a six-element commutative semigroup over the rationals.

Previous manuscript commit: `04327a35e8e02b3331063ef6ce62b1354f14d2b1`

## 中文题面

设 $S$ 为有限交换半群，$K$ 为域。假定 $K$ 是 $S$ 的分裂域，或者存在素数 $p$ 使得 $\operatorname{char}K=p$ 且 $\exp(S)$ 是 $p$ 的幂。下式是否总成立？

$$
d(S,K)=\max_{a\in S}\left\{\varepsilon_a D_{\bar a}(S/\mathcal H)+d\bigl(\Gamma(H_a),K\bigr)\right\},
\qquad
\varepsilon_a=
\begin{cases}
0 & \text{若 }\langle a\rangle\text{ 是群},\\
1 & \text{在其余情形}.
\end{cases}
$$

## 中文假设

用加法记 $S$ 的运算。正循环子半群 $\langle s\rangle=\{ms:m\ge1\}$ 有唯一的幂等元 $e(s)$。其周期是使 $(m+n)s=ms$ 对所有充分大的 $m$ 成立的最小正整数 $n$。指数 $\exp(S)$ 是各周期的最小公倍数。若 $\exp(S)=n$，分裂条件意指方程 $z^n=1$ 在 $K$ 中恰有 $n$ 个根。判定 $\langle a\rangle$ 是否为群时，单位元必须属于 $\langle a\rangle$。

普通半群代数 $K[X;S]$ 由基向量 $X^s$ 的有限支撑线性组合构成，基向量乘法为 $X^sX^t=X^{s+t}$。常数 $d(S,K)$ 是满足下列条件的有限序列 $s_1,\ldots,s_\ell$ 的长度上确界。对每个位置独立任取非零系数 $c_1,\ldots,c_\ell\in K\setminus\{0\}$，都有

$$
\prod_{i=1}^{\ell}\left(X^{s_i}-c_i X^{e(s_i)}\right)\ne 0\qquad\text{于 }K[X;S].
$$

若这些有限长度无界，上确界为 $\infty$。若没有符合条件的正长度，上确界为零。

格林同余 $\mathcal H$ 将生成相同主理想 $(a)=\{a\}\cup\{a+c:c\in S\}$ 的元素等同。记 $H_a$ 为 $a$ 的同余类，$\bar a$ 为其在 $S/\mathcal H$ 中的像。相对达文波特常数 $D_{\bar a}(S/\mathcal H)$ 是商半群中总和为 $\bar a$ 且无真子序列具有同一总和的序列长度的上确界。若商半群有单位元，空子序列的和取该单位元。

舒岑贝格平移 $\Gamma(H_a)$ 由从 $H_a$ 到自身的映射 $x\mapsto c+x$ 组成，其中 $c\in S$ 满足 $c+H_a\subseteq H_a$。相同的函数视为同一元素，运算为映射复合。对这个平移半群应用同一个 $d$ 的定义，底集为空时取值为零。

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

# Lean4Human Proof Workspace

**English** · [简体中文](#简体中文)

Use this template to host one mathematical proposition `P`. The target registry starts empty. A maintainer registers the source, its exact location and the Lean statement. Contributors can then submit a proof of either `P` or `¬ P`. To see which versions of the Books template and the Mathesis layer are installed, run `./tbook template status` from the repository root.

Browse the Lean4Human problem catalog. [English catalog](https://lean4human.org/en/problems) · [简体中文题库](https://lean4human.org/zh/problems)

## Set up a workspace

The template already contains the proof workflows and pinned Lean environment. If you used **Use this template** to create a repository, bind the empty registry and both tool configuration files to its repository name before registering a target. Then check the installed layout from the repository root. [Instance setup](PROJECT.md#merge-rules-for-proof-prs) · [How to register a proposition](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

The layout check reads `lean/targets.json`. With an empty registry, it reports `workspace-installed` and `research_ready: false`. Proof submissions open once the maintainer registers the target and marks it ready. The proposition is undecided while there is no verified solution, including after a failed build. A verified proof of the proposition gives `proved`. A verified proof of its negation gives `disproved`.

A proof can opt into the official trureturing library. The proof workflow resolves the version requested in the solution. [Choose an upstream version](lean/PROOF_SUBMISSION.md#use-a-theorem-from-trureturing)

## Try the examples

- Copy the Mathesis LaTeX manuscript to your writing directory and supply your authors, statement and references. [Sample manuscript](docs/layer-mathesis/manuscript/note.tex)
- With Lean installed, run `lake exe cache get && lake build Solution` inside `lean/demo/` to compile a proof of the binomial square identity for all integers. The demo is a standalone practice exercise. [Demo statement](lean/demo/Target.lean) · [Worked proof](lean/demo/Solution.lean)

## Submit a proof

1. Find the ready target ID and source location in `lean/targets.json`. Read the exact proposition in `lean/targets/<id>/Target.lean`.
2. To prepare a local editor workspace, run `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` from the repository root, using the registered ID.
3. Import `Target` in `lean/proofs/<id>/Solution.lean`. To prove the proposition, declare `wishpool_solution : wishpool_target_prop`. To disprove it, declare `wishpool_disproof : ¬ wishpool_target_prop`. If you have a counterexample, use it to derive the negation in Lean. Place any helper modules under `lean/proofs/<id>/Modules/`.
4. Enable Actions in your fork and push the branch containing your solution and helpers. In your fork’s Actions tab, open the **Paper target contribution** run for the commit you pushed and check the **Fork proof precheck** job. Once it passes for your latest commit, open a pull request against `main`. If you opened one early, close it and open a new PR from the same branch. You can also reopen the original PR to keep its discussion. Read **Mathesis paper proof** on the current PR commit. Open the linked run to see the original proof receipt. In a Lean4Human topic, the portal records whether Lean verified the proposition or its negation.

For a worked submission and the repository's branch and PR conventions, see the [proof submission guide](lean/PROOF_SUBMISSION.md) and [contributing guide](PROJECT.md#contributing). Contributors confirm CC BY 4.0 for original proof contributions in the PR body. [Content contribution terms](PROJECT.md#content-contribution-terms)

In a Lean4Human topic repository, the first verified proof or disproof merged into protected `main` settles the proposition. Lean4Human permanently records the author's GitHub identity in its ledger using the account's immutable numeric ID, and the author becomes the topic maintainer. After that merge, only the first author or users with write, maintain, or admin access to the topic repository may submit CI-verified updates. Lean4Human automatically closes PRs targeting `main` from other authors. [Attribution and merge rules](https://github.com/the-omega-institute/lean4human/issues/133)

Learn how Lean4Human verifies and credits proofs, and see who contributed the first accepted solutions. [Lean4Human Story](https://lean4human.org/en/story) · [Community Honors Leaderboard](https://lean4human.org/en/leaderboard)

Link the GitHub account you use to submit proofs to see your first accepted solutions and later verified PRs under **My verified solutions**. [Account](https://lean4human.org/en/account)

To correct credit for a proof or disproof, select **Report an attribution error on GitHub (public)** on its problem page.

In the A008365 example, the maintainer registered Detlefs's conjecture and a contributor used 17 as a counterexample. The solution-only PR received a `disproved` receipt. GitHub blocked a separate PR that also changed the target. [Registered proposition](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [Verified disproof](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [Rejected target change](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)

## 简体中文

[English](#lean4human-proof-workspace) · **简体中文**

这个模板为每个下游项目接收一个命题 `P`。模板自带空的目标登记表。创建项目后，维护者提交命题原文、出处和 Lean 陈述，贡献者可以用 Lean 证明 `P` 或 `¬ P`。克隆后，在仓库根目录用 `./tbook template status` 查看书库和 Mathesis 两层的安装状态。

可在 Lean4Human 题库浏览命题。[简体中文题库](https://lean4human.org/zh/problems) · [English catalog](https://lean4human.org/en/problems)

### 初始化与本地检查

模板已包含证明工作流和固定版本的 Lean 环境。手动从模板建仓后，先将空的命题登记表和两份工具配置绑定到新仓，再从仓库根目录检查布局。[实例初始化](PROJECT.md#命题-pr-的合并规则) · [命题准备指南](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

布局检查读取 `lean/targets.json`。登记表为空时，安装报告为 `workspace-installed`、`research_ready: false`。维护者登记并开放唯一命题后才接受证明。登记后，解答可以暂空，结论为待定。Lean 验证原命题后记为成立（`proved`），验证同一命题的否定后记为不成立（`disproved`）。编译失败时仍为待定。

解答可以按需启用 trureturing 官方库。证明工作流在验证本次提交时解析解答指定的版本。[选择上游版本](lean/PROOF_SUBMISSION.md#使用-trureturing-定理)

### 本地样稿与 Lean demo

- `docs/layer-mathesis/manuscript/note.tex` 是 Mathesis 的 LaTeX 样稿。复制到自己的写作目录，填写实际作者、陈述和参考文献。
- `lean/demo/` 是初始化安装的独立 Lean 练习。已安装 Lean 的贡献者可以在该目录运行 `lake exe cache get && lake build Solution`，编译对任意整数成立的完全平方公式。这个练习的命题与解答只用于演示。[命题](lean/demo/Target.lean) · [解答](lean/demo/Solution.lean)

### 提交证明

1. 从 `lean/targets.json` 找到已开放的命题 ID 与原文定位，并阅读 `lean/targets/<id>/Target.lean`。
2. 可在仓库根目录运行 `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` 生成供编辑器使用的 Lake 工作区。将 `<id>` 换成登记表中的 ID。
3. 在 `lean/proofs/<id>/Solution.lean` 导入 `Target`，选择一个方向。证明原命题时声明 `wishpool_solution : wishpool_target_prop`，否证时声明 `wishpool_disproof : ¬ wishpool_target_prop`。给出反例时，用它推出原命题的否定。需要辅助模块时放在 `lean/proofs/<id>/Modules/`。
4. 在自己的 fork 启用 Actions，推送只包含解答及辅助模块的分支。在 fork 的 Actions 页面打开本次提交的 **Paper target contribution** 运行，确认最新提交的 **Fork proof precheck** 通过后，向题仓的 `main` 发起 PR。如果已经提前开了 PR，关闭后从同一分支新开一个即可。想保留讨论，也可以重新打开原 PR。查看当前提交的 **Mathesis paper proof** 检查结果。打开对应运行可查看原始回执。在 Lean4Human 题仓中，门户记录 Lean 验证的是原命题还是其否定。

具体示例见 [Mathesis 解答提交指南](lean/PROOF_SUBMISSION.md)。提交人在 PR 正文确认对原创证明贡献采用 CC BY 4.0。[内容共创协议](PROJECT.md#内容共创协议) · [贡献与协作规范](CONTRIBUTING.md)

在 Lean4Human 题仓中，首个通过验证并合入受保护 `main` 分支的证明或否证确定命题的结论。Lean4Human 用作者 GitHub 账号不可变的数字 ID 将其身份永久记入账本，作者成为题仓维护者。此后，只有首证作者或拥有该题仓 `write`、`maintain` 或 `admin` 权限的用户可以提交经 CI 验证的更新。Lean4Human 会自动关闭其他作者发往 `main` 的 PR。[署名与合并规则](https://github.com/the-omega-institute/lean4human/issues/133)

了解 Lean4Human 如何核验证明和记录署名，也可以查看首证贡献者。[Lean4Human 的故事](https://lean4human.org/zh/story) · [社区荣誉榜](https://lean4human.org/zh/leaderboard)

绑定提交证明时使用的 GitHub 账户，即可在「我的已验证解答」中查看获接纳的首解和后续通过验证的 PR。[用户中心](https://lean4human.org/zh/account)

如需更正证明或否证的署名，请在对应题页选择「向 GitHub 公开反馈署名错误」。

A008365 示例先固定 Detlefs 猜想，再用 17 构造反例。只提交解答的 PR 得到了 `disproved` 回执；另一条 PR 同时改动了目标文件，GitHub 阻止了合并。[登记命题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [提交否证](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [拒绝改题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)
