# The orthogonal minimum of ρ(|PQ||Qᵀ P⁻¹|) is attained and equals 1

## Original statement

Let $K\ge1$ and let $P\in GL_K(\mathbb R)$. Write $|A|$ for the entrywise absolute value, $\rho(A)$ for the maximum modulus of the complex eigenvalues of a real matrix $A$, and $M_P(Q)=|PQ|\,|Q^\top P^{-1}|$. Then $\rho(M_P(Q))\ge1$ for every $Q\in O(K)$. Moreover, if $q_1,\dots,q_K$ is the ordered Gram–Schmidt orthonormalization of the rows $p_1,\dots,p_K$ of $P$ (as vectors in $\mathbb R^K$) and $Q_*=[q_1\ \cdots\ q_K]$, then $Q_*\in O(K)$ and $\rho(M_P(Q_*))=1$. There is also some $Q\in SO(K)$ with $\rho(M_P(Q))=1$. Hence $\min_{Q\in O(K)}\rho(M_P(Q))=\inf_{Q\in O(K)}\rho(M_P(Q))=1$, and the minimum is also attained over $SO(K)$.

## Source or original work

Mathesis: user3-2026-orthogonal-absolute-product-minimum, version 2.
Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23885983-resolving-user3-s-orthogonal-absolute-product-question-minimum-and/blob/b038a3cac70c59be8a9f4584eadcb062788aab35/versions/v2/manuscript/note.tex
Statement location: quote_1: bytes 2719..3019 sha256 b30f54cc1067cf6f9aef1ef4ea4a7a3f3bfeb8a838235fabe4301025fa7a81d9; quote_2: bytes 1805..1851 sha256 c953d44fc699fc6448a1cb7fe485a5a8b2e553a5ca7a5b6c66dbd227ef747833
Mathesis target: mathesis-papers/10.5281-zenodo.23885983-resolving-user3-s-orthogonal-absolute-product-question-minimum-and/direct-dd77b75269562c9a045fea30
Source SHA-256: 0eb9cfe6c9bf7a99f5ad166f57c98dffe3105bf92479d2d23e4a501e3ff13904
Target SHA-256: a51d15c338f13bd562154ddc03bd1d28cd223b3caeb5de35ec1425e714619565
Public package SHA-256: 9877f74ac2f2db2b418a065ea5d607960c95cdaebded8e47acab87903dd8f119

## Definitions and assumptions

definitions: $O(K)=\{Q\in\mathbb R^{K\times K}:Q^\top Q=QQ^\top=I\}$, $SO(K)$ its determinant-one subgroup. $|A|$ is the entrywise absolute value. $\rho(A)$ is the maximum modulus of the complex eigenvalues of the real matrix $A$. For $P\in GL_K(\mathbb R)$, $M_P(Q)=|PQ|\,|Q^\top P^{-1}|$. The Gram-Schmidt matrix $Q_*=[q_1\ \cdots\ q_K]$, where $q_1,\dots,q_K$ is the ordered Gram-Schmidt orthonormalization of the rows $p_1,\dots,p_K$ of $P$ (as vectors of $\mathbb R^K$).

domains: $K\in\mathbb N$, $K\ge1$; $P$ a real $K\times K$ matrix; $Q$ ranges over $O(K)$ (resp. $SO(K)$).

quantifiers: For all $K\ge1$, for all invertible $P$: (i) for all $Q\in O(K)$, $\rho(M_P(Q))\ge1$; (ii) $Q_*\in O(K)$ and $\rho(M_P(Q_*))=1$; (iii) there exists $Q\in SO(K)$ with $\rho(M_P(Q))=1$. Together these give min = inf = 1 over $O(K)$ and attained minimum 1 over $SO(K)$.

assumptions: $K\ge1$ and $P$ nonsingular ($\det P\neq0$).

boundaries: $K=0$ is excluded by the source ($K\ge1$). $K=1$ is included (then $M_P(Q)=1$ for $Q=\pm1$; the SO(1) case uses $Q=1$). Equality $\rho=1$ is attained, not merely approached.

nonvacuity: Any invertible $P$, e.g. the source's rational example $P=\frac15\begin{pmatrix}3&4\\-1&7\end{pmatrix}$ with $Q_*=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}$, $M_P(Q_*)=\begin{pmatrix}1&0\\2&1\end{pmatrix}$ and $\rho(M_P(I))=1+4\sqrt{21}/25>1$.

prerequisites: Triangle inequality giving $M_P(Q)\ge I$ entrywise; trace bound $K\le\operatorname{tr}M\le K\rho(M)$; Gram-Schmidt / QR of $P^\top$; spectrum of triangular matrices; invariance under diagonal sign matrices for the SO(K) refinement.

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
