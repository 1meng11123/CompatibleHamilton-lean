# CompatibleHamilton v3　五个辅助引理

本版对应 [main.tex](source/main.tex) 第 379–462、482–533、538–547、598–642、646–751 行。原稿 SHA-256 为 `BE878D249B33CE2DA8D8FA87BC84B9AD2EF32770C695533B3FAF5296E90BF8B5`。沿用 Lean 4.32.0 和 Mathlib v4.32.0。v2 工程、旧版 README 和对照报告原样保留，旧报告中有关五处未覆盖范围的说明仅描述 v2。v3 新增独立库 [Five](Five.lean)，不改变原有主定理的证明或公理依赖。

## 复现

在工程根目录执行以下命令。独立的 [Lake 配置](lakefile.five.toml) 同时构建 Sharp 与 Five。直接使用旧版默认配置只构建 Sharp。

```powershell
lake -f lakefile.five.toml build
lake -f lakefile.five.toml env lean FiveCheck.lean
lake -f lakefile.five.toml env leanchecker -v Five
python -X utf8 verify_five.py
```

首次从源码安装依赖及缓存的说明见 [README](README.md)。最后一条只检查文件和已有日志。前三条用于实际编译、查看六条定理类型和九条公理依赖、重放新增库。可分别查看[构建记录](work/five-build.log)、[定理及公理](work/five-types.log)、[重放记录](work/five-replay.log)。在其他 Lean 文件中可用 `import Five`，定理位于 `Sharp.Paper` 命名空间。

## 对照表

| 原稿 | 对应声明 | 主张及范围 |
|---|---|---|
| Lemma 3.2(i)(ii) | [clone_normal、clone_robust](Five/Clone.lean) | 任意邻点标记集及允许的 $\lambda$，得到 $J(G,M)$ 的分数完美匹配。包括 $n=0$。稳健分支先选 $\tau=\kappa\epsilon/4$，再量化阶数、图和标记。 |
| Lemma 4.2 | [walk](Five/Walk.lean) | 任意固定整数 $k\ge3$ 和 $K>0$，每条路径恰有 $k$ 个顶点，路径两两顶点不交，未覆盖点至多 $\varepsilon n$。 |
| Lemma 4.3 | [sample](Five/Sample.lean) | 对全部 $0<h<1$、$\nu,q>0$，均匀抽取 $\lceil(\log n)^2\rceil$ 个点。失败样本占比趋于零。 |
| Lemma 5.1 | [join](Five/Join.lean) | 任意 $0<\sigma<1/2$ 和 $\xi>0$，先选 $\omega,L,N_0$，再量化图、界、两条定向边和避让集。路径由 $uv$ 开始，沿 $yx$ 结束。 |
| Lemma 5.2 | [absorb](Five/Absorb.lean) | 全部指定参数、任意子图、两种图条件和两种指定方式。先选吸收结构，后量化待吸收森林。保留每条指定路径，替换后的点集精确等于原点集与森林点集的并。 |

## 量词与证明

**3.2**　正阶情形调用原库的匹配论证以及 [toPerfect](Sharp/Perfect.lean)，空图使用空置换。原文的 $M_v\subseteq N(v)$ 和 $\lambda\ge0$ 均列在声明中。证明不需要从空图推导任何正阶不等式。

**4.2**　[PartialQ](Sharp/Walk.lean) 对有序邻点对求和，局部上界 2 与原稿无序对的 1 等价。总质量 $Z$ 除以 2 后计量。对任意 $\varepsilon>0$ 先选 $\delta>0,N_0$，只要 $n\ge N_0$ 和 $Z\ge(1-\delta)n$ 即可得到误差 $\varepsilon n$。因此任何 $Z=(1-o(1))n$ 的序列都满足结论。权重上界为原文的 $K(\log n)^4/n^2$。无需每个顶点质量相同。

[Thin](Five/Thin.lean) 将旧的选路代价估计扩展到质量有缺损的情形。给定目标误差，先定超图度数尺度 $D$，再取 $\delta=1/(4(D+1))$。对平均代价 $0\le a\le D$ 有 $2Z(a+1)\ge(2a+3/2)n$。这使得在禁止重复点对时仍能选择足够低代价的相容路径。构造的超图每条边都有相应的 $k$ 点路径，共度至多 1。经方差估计与修剪后调用匹配定理。此处用确定性选择代替原文的随机稀疏化。

**4.3**　[Containers](Five/Containers.lean) 递归覆盖所有独立集。在当前点集内，度小于 $qn$ 的点组成的集合大小小于 $hn$，否则内部边数假设矛盾。若待覆盖独立集含一个高度点，则保留该点并删除它的所有邻点，至少删除 $qn$ 个点。固定整数 $r$ 使 $rq>1$，得到至多 $(n+1)^r$ 个小于 $hn$ 的集合，每个独立集落在某个集合内。用超几何尾界与并集界后，失败比例至多 $(n+1)^r\exp(-2m\nu^2)$。代码证明该上界最终小于等于任意给定正数。样本空间明确为全部 $m$ 元子集并证明其非空。$e(H[U])$ 表示为有序内部邻接计数除以 2。

**5.1**　保留了 $c_\sigma=\sigma^2/16$。可达弧增长中按 $\sigma$ 选参数，先推出中间集合 $W$ 满足 $\sigma|W|\le6t$，再使用原割条件。内部避让预算包括四个端点，最终将余量的一半用于给定的 $S$。输出 $T$ 与 $S$ 及四端点均不交，长度为 $|T|+3$。[simple_join](FiveCheck.lean) 进一步证明可以还原为无重复顶点的有序序列，完全避开 $S$，序列长度为 $|T|+4$ 个顶点。

**5.2**　[Segments](Five/Segments.lean) 和 [Forest](Five/Forest.lean) 给出下列编码。

- $H$ 在 $G$ 的顶点类型上表示，活跃点集为 $C=V(H)$，$N=|C|$。Host 表示 $H\subseteq G$ 且边端点在 $C$ 内。[host_of_subgraph](FiveCheck.lean) 从任意 Mathlib 子图得到此表示，允许非诱导子图和孤点。onGraph 逐边继承 $G$ 的禁配关系。
- Segment 记录起止边和**有序**内部点列表。内部非空对应阶数至少三。R.used.Nodup 同时表达单条路径简单和路径之间顶点不交。Prescription.empty 与 ring 是 (a)，包括空族。path 是 (b)，仅要求首路径末边、尾路径首边及中间路径两端边在 $H$ 内。中间路径的顺序和方向也可任意指定。
- Regime 的 none 表示 (i)。some s 表示 (ii)，用 $+1,-1$ 编码两侧。每边异侧，最小度至少 $12N/25$。对 $C$ 外的点，符号可以任意延拓。仅在 (ii) 要求待吸收点的符号和为零。二部图两侧上界 $0.52N$ 和 $b\le0.26N$ 都在内部推出，未要求 $b\le N/5$。
- [Core](Five/Core.lean) 在任意 $\sigma$ 下选择可替换的路径对。[Bipartite](Five/Bipartite.lean) 处理平衡森林。[Weave](Five/Weave.lean) 和 [Stitch](Five/Stitch.lean) 连接指定段。填充谓词 filled 同时给出 $G$ 中的遍历与分段证书。每个新连接都只走 $H$ 的边。[ordered_gaps](FiveCheck.lean) 验证间隙能还原为完整有序序列，逐段原样拼入指定的内部点列表。
- 输出 $S$ 为新增点，$P$ 的点为 R.used 加 $S$。对任意线性森林，X 是其点集，$k$ 是含孤点的分量数。替换后的遍历精确使用 R.used、$S$ 和 $X$，总多重集无重复。森林仅需提供相容路径分解，未要求其边在替换后继续存在。全局常数 $\chi,\beta$ 在图、指定族及森林之前选定。

## 信任范围与核验状态

五个引理本身均为 Lean 定理，没有作为公理或额外前提。构建通过，新增库 14 个模块已由 leanchecker 重放。除 Lean 标准的 propext、Classical.choice、Quot.sound 外，3.2 两分支、5.1、5.2 不依赖外部公理。

- 4.2 依赖原库已有的 [PSou_2_2](Sharp/Nibble.lean)，即原稿 475–478 行引用的 [Pikhurko–Sousa Theorem 2.2](https://opikhurko.warwick.ac.uk/E/PikhurkoSousa07jctb.pdf#page=4) 的特例。参数换算见 [v2 报告](review/Review.md)。
- 4.3 依赖新声明的 hypergeometric。原稿第 544 行按名称调用了超几何尾界，没有给出文献编号。取 [Bardenet–Maillard Proposition 1.2](https://arxiv.org/pdf/1309.4029#page=2) 中 Hoeffding 不放回抽样上尾界的 0–1 特例。总体均值为 $|T|/n$，常数总体时正偏差事件为空。该公理对单个固定集合给出尾界，不含图、独立集、集合族或渐近结论。

本版独立证明五个辅助结论。原有 Sharp.full 仍沿 v2 路线，未增加对抽样尾界的依赖。此记录为机器检查与作者侧自查，未作独立同行复核。
