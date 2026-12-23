# CompatibleHamilton v2 与 main.tex 的命题核对

**结论**　两条阈值定理、着色反例、Dirac 推论、有限阶精确公式和文末已宣称的阈值结论均由所查 v2 代码推出。未发现额外的主定理假设或结论弱化。若要求每个辅助引理也按原有全部量词单独成立，v2 尚未达到这一要求。下文区分了原稿命题、Lean 实际陈述和证明路线。

核对对象为 [原稿副本](../source/main.tex) 与 CompatibleHamilton-Lean-4.32.0-v2.zip。桌面原稿与副本的 SHA-256 均为 `BE878D249B33CE2DA8D8FA87BC84B9AD2EF32770C695533B3FAF5296E90BF8B5`，压缩包为 `7BE2A7CCADBAAEF08437CD4EA2A9B96EC69FBFDCCEE46B564DAC24FFFE4C0D71`。已逐文件比对包内内容和本地文件。旧的 LongCycles 项目不在本次结论范围内。

## 1　把主要命题重新写成接近原文的表达

本次新增 [Review.lean](Review.lean)，导入原库。它未修改原证明，也没有声明公理。下表的定理名均在 `Review` 命名空间。自然语言与数学对象之间的对应由人工核读，两个 Lean 表达之间的推导由 Lean 检查。

| 原稿位置 | 核对方法及结果 |
|---|---|
| 183–194，不相容系统与局部上界 | 简单无向图中，顶点 $x$ 处的边与邻点一一对应。用 $P_x$ 记录邻点的无序对，仅对不同的真实邻点读值。`all_sys` 证明每个原库的系统均可这样表示。`wins_iff` 双向核对局部计数，每个 $x$ 和每条 $xu$ 单独计数，两个端点的限制独立。 |
| 194、225–227，Hamilton 圈与正常着色 | `cycle_iff` 双向证明存在相容的连通生成 2-正则子图与存在相容子图中的 Mathlib `Walk.IsHamiltonianCycle` 等价。正向用连通分量取圈，反向仅保留这条圈的边。孤点、空图和二点图不会被误判。 |
| 225–227，边颜色 | `PaperPC` 直接比较两条不同邻边的颜色。`pc_iff` 与原库的同色禁配定义双向等价。`extend_colors` 将只给实际边的着色扩展到无序点对，非边可用空值，所有计数都先筛选邻点。不同非相邻边可同色，没有彩虹圈要求、颜色数上界或预设调色板。 |
| 194、205–214、227–229，两个上确界 | `PaperWins` 和 `PaperPC` 都先给出 $N$，再对每个 $n$、每个恰有 $n$ 个点的有限类型、每个图和每个系统或着色全称量化。`paper_formula` 用这些表述同时推出两个上确界等式。 |
| 229–234，精确的反例要求 | `paper_obstruction` 对每个固定 $d$ 给出 $N$，对所有 $n\ge N$ 都有恰好 $n$ 个顶点的例子，最小度至少 $dn$，最大单色度至多 $f(d)n+24$，不存在任何正常着色的生成 2-正则子图。这里没有连通性要求。 |
| 909–923，有限阶结果 | `exact_iff` 用保证性质关于整数界的单调性证明“在 $b$ 成立而在 $b+1$ 失败”等价于最大值为 $b$。`paper_finite` 另证明 $r\ge2$，排除自然数截断减法的影响。 |

在 [Model.lean](../Sharp/Model.lean) 中，$N$ 可依赖 $d,\lambda$，不能依赖图、系统或着色。上确界取遍 $c\ge0$ 且对所有 $0\le\lambda<c$ 成功的 $c$。[Threshold.lean](../Sharp/Threshold.lean) 用 $0$ 作非空见证，用反例给出上界，避免实数上确界在空集或无上界集合上的默认值。最小度和局部上界均直接作实数比较，无额外整除要求。有限顶点类型包含每个阶数的标准标号图。

## 2　结论、端点和可能藏在中间定理中的前提

[Complete.lean 第 42 行](../Sharp/Complete.lean#L42) 的最终定理只有 $1/2\le d$ 和 $d<1$ 两个数学前提，同时给出 $\mu(d)=f(d)$、$\mu_{\rm pc}(d)=f(d)$ 与着色反例。两段为

$$
f(d)=\begin{cases}
d-1/3 & 1/2\le d\le5/9,\\
(d+\sqrt{2d-1})/4 & 5/9<d<1.
\end{cases}
$$

- [Opt.lean](../Sharp/Opt.lean) 给出 $f(1/2)=1/6$，两式在 $5/9$ 处同为 $2/9$。[Complete.lean](../Sharp/Complete.lean) 的 `wins` 对所有 $0\le\lambda<f(d)$ 有效。原文未声称每个 $d$ 在 $\lambda=f(d)$ 仍必有圈。
- [Interior.lean](../Sharp/Interior.lean) 中 `full_from_endpoint` 确实带有 `DiracAbsorption` 和 `Exceptional` 两个前提。[Usual.lean](../Sharp/Usual.lean) 与 [Complete.lean](../Sharp/Complete.lean) 分别给出其证明。`full` 将二者传入，未要求用户额外提供。大集合条件及其否定均有分支，最终没有遗留稠密割、独立数、近二部或划分假设。
- 217–219 行的 `cor:dirac` 对应 `Sharp.dirac`。正向范围为 $0<\varepsilon<1/6$，反例覆盖每个 $n=6m$、$m\ge1$，界为 $m=n/6$。未把反例限于奇数 $m$。
- 907–913 行对应 [Results.lean](../Sharp/Results.lean) 的 `relaxed`、`finite_window` 和 [StarBounds.lean](../Sharp/StarBounds.lean) 的 `weighted_all`。两种生成 2-因子阈值相同，构造甚至排除分数相容转移。对 $D=\lceil dn\rceil$，任给 $\varepsilon>0$，充分大时 $(f(d)-\varepsilon)n\le B\le B^*\le f(d)n+24$，另有 $B^*\ge\lfloor nf(D/n)\rfloor-1$。`mu_limit` 给出 216 行的左极限。
- 915–923 行对应 [Finite.lean](../Sharp/Finite.lean#L80)。在 $n\ge12$、$n\le2D$、$9D\le5n$、$n=3k+\ell$、$1\le\ell\le3$ 下，$r=D-k$，仅当 $\ell=1$ 且 $r$ 奇时 $B^*=r-1$，其余为 $r-2$。这里确定的是分数版 $B^*$。原稿第 959 行关于 $B^*-B$ 是否有界的问句未作为定理。

## 3　辅助结论逐项核对

| 原稿行号及标签 | 对应范围 |
|---|---|
| 264–280，lem:min、prop:construction | [Opt](../Sharp/Opt.lean) 的 minimum、opt_eq、opt_valid、continuous_f、f_bounds 与 [Rounding](../Sharp/Rounding.lean) 的 construction 覆盖所述参数。显式版本另列对 $n$ 的充分条件，固定 $d<1-t$ 后必然满足。 |
| 317–342，eq:trans、prop:dual | [Transitions](../Sharp/Transitions.lean) 在有序对上求和得 2。对称性和对角为零使每个无序对恰计两次。非邻点处补零，所以非边上的双向边际等式为 $0=0$。[Criterion](../Sharp/Criterion.lean) 的 criterion 为双向蕴含，最小度界是 $b+2$，标记数上界是 $b+1$。 |
| 379–387、464–466，lem:clone、cor:frac | [Clone](../Sharp/Clone.lean) 给出置换，配合 [Perfect](../Sharp/Perfect.lean) 的 toPerfect 得到分数完美匹配。取允许的最大标记界即可涵盖较小的 $\lambda$。稳健版可选 $\tau=\kappa\varepsilon/4$。clone_normal 和 clone_robust 明写 $n>0$，原句没有写这一项。若允许空图，空置换和空权函数直接成立，单独的这两个声明没有包含该平凡情形。[Fractional](../Sharp/Fractional.lean) 的充分大阶推论不受影响。 |
| 475–478，thm:nibble | 引用的外部定理，见下一节。 |
| 482–490、538–539，lem:walk、lem:sample | **未完整复现原陈述**。[Walk](../Sharp/Walk.lean) 有平稳性等式。[Sampling](../Sharp/Sampling.lean) 的若干命题是定义和带前提的归约。不能据此声称已分别证明原稿在一般 $K$ 下的定长路径几乎覆盖、或均匀随机样本的高概率独立数界。 |
| 549–556，prop:cover | [Packing](../Sharp/Packing.lean) 的 strict_covers、robust_covers 与 [Balanced](../Sharp/Balanced.lean) 的 balanced_covers 覆盖三个情形，采用另一条证明。稳健版先选 $\tau$ 后给定 $\beta$，有序内部边数等于两倍无序边数。Cover 把未列出的每个点按一个孤点分量计入，不会漏掉未覆盖的点。 |
| 605–607，lem:join | **参数特例**。[Join](../Sharp/Join.lean) 和 [Expansion](../Sharp/Expansion.lean) 固定 $\sigma=1/10$，割的小侧至少为 $N/1600$。原稿允许任意 $0<\sigma<1/2$。代码按新增点数控制长度，并将端点计入避让集合，调整常数即可处理固定四个端点。 |
| 648–662，lem:abs | **不同表述及适用范围**。[Absorb](../Sharp/Absorb.lean)、[Prescribe](../Sharp/Prescribe.lean) 组织指定端边、可插入路径及容量，配合后续闭合与二部图情形使用。未单列原文对任意 $\sigma$、子图、指定路径族和两种指定方式的统一定理。 |
| 763–765，prop:usual | [Interior](../Sharp/Interior.lean) 和端点分支处理低密度区域。高密度区域可直接用 BDGL。完整的 Sharp.wins 也蕴含此命题，因为其结论甚至不要求大集合条件。 |
| 802–808，lem:stability | [Dichotomy](../Sharp/Dichotomy.lean) 取 $\eta=\xi=\zeta^2/10000$。[Divide](../Sharp/Divide.lean) 的 Split 写两侧下界，借互补性由 Split.upper 及交换两侧得上界。Side 同时给出所有点和例外集外的度数要求。 |
| 865–867，lem:balance | [BalanceEdges](../Sharp/BalanceEdges.lean) 允许 $k\le n/1000$，涵盖原稿 $k\le2\zeta n$ 且 $\zeta<10^{-4}$。$k=0$ 可用空森林。 |

**固定参数为何不损失最终范围**　在 $1/2\le d\le5/9$ 且 $\lambda<d-1/3$ 时，$d-2\lambda>2/3-d\ge1/9>1/10$。在 $5/9<d<1$ 时，代码用 BDGL 的下界，不要求此统一余量。主定理并未增加 $d-2\lambda\ge1/10$ 这一限制。主结论的机器证明也不能替代对原稿每一段概率证明正确性的独立审稿。

## 4　哪些结果被直接信任

[定理与依赖输出](types.log) 同时检查声明类型和公理。除 Lean 通常使用的 propext、Classical.choice、Quot.sound 外，主定理有以下两项外部输入。

1. [BDGL，Theorem 1.6，PDF 第 3 页](https://arxiv.org/pdf/2603.21984#page=3) 对应 [External.lean](../Sharp/External.lean) 的 BDGL_1_6。原定理给出 $d>1/2$、$\rho>0$ 时系数 $(1-\rho)(d+\sqrt{2d-1})/4$。代码限制在本文所需的 $d<1$，未扩张到 $d=1/2$。在高密度段，对任意 $\lambda<f(d)$ 可令 $\rho=1-\lambda/f(d)>0$。
2. [Pikhurko–Sousa，Theorem 2.2，PDF 第 4 页](https://opikhurko.warwick.ac.uk/E/PikhurkoSousa07jctb.pdf#page=4) 对应 [Nibble.lean](../Sharp/Nibble.lean) 的 PSou_2_2。代码取整数 $D$ 和有限误差形式。取原文 $c_2=\min(\varepsilon,1/2)$，$D\ge\max(1,\lceil d_0\rceil)$。原文给出的 $c_3$ 必小于 1，否则大阶空超图可满足全部条件却没有正大小匹配。选 $0<\gamma<\min(c_3,1/c_3-1)$，则最大度 $(1+\gamma)D<D/c_3$，例外数至多 $\gamma n$，其余度数在原区间内，共度至多 $\gamma D<c_3D$。每条匹配边覆盖 $k$ 个点，故未覆盖数至多 $\varepsilon n$。这也解释了代码中的非严格共度上界。

完整公式依赖两项。单独对 $[1/2,5/9]$ 的 [lower_range 和 dirac_threshold](../Audit.lean) 只依赖第二项。直接从全区间公式特化的 Sharp.dirac_value 仍会显示两项。着色构造与有限阶精确公式均不依赖这两项。按给定信任范围核对外部定理的陈述和换算，未重证外部论文。

## 5　重现检查

在项目根目录、使用项目固定的 Lean 4.32.0 及 Mathlib 依赖运行

```powershell
lake build
lake env lean Audit.lean
lake env lean review/Review.lean
lake env leanchecker -v Sharp
python -X utf8 verify.py
```

本轮 [构建](build.log)、[原有 44 项依赖检查](types.log)、[新增核对](lean.log)、[89 个库模块重放](replay.log) 均成功。原审计输出与 v2 留档逐字节相同。新增文件以单独的 Lean 命令检查。没有新设公理或未完成证明。核对为本项目自查，未取得独立同行复核。
