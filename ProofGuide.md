# 路径覆盖、吸收与端点证明

本说明对应主推导中实际使用的代码。原稿通过随机诱导子图和平稳游走得到导出超图。这里保留相同的分数转移定义，以确定性迭代和代价估计获得匹配定理所需的超图。单独阅读原稿时应把两套论证区分开。

## 1. 先把转移权重分散

令 $S$ 为待覆盖顶点集，$n=|S|$。用 $b$ 表示禁配的绝对界。只要选定的 $\eta>0$ 满足以下稳定性质，就可进行迭代。令 $t=\eta n$，每个顶点损失至多 $t$ 条边，禁配界增加到 $b+t$ 后，仍可在 $S$ 上找到分数相容转移。Lean 中的命题是 [StableFractional](Sharp/Trim.lean)。

初始 $q=0$，每轮将一个新的完整解乘 $1/m$ 后累加，其中整数 $m>t^2$。每轮只为求新的解临时修改图和禁配系统。当前的边际权重 $x_{vu}=\sum_w q_v(u,w)$ 在一条边的两端相等，且 $\sum_u x_{vu}\le 2$。

* 删掉 $x_{vu}>2/t$ 的边。因为两端读到同一个数，在每个顶点至多删去 $t$ 条边。
* 剩余边 $vu$ 在 $v$ 端再禁止所有 $q_v(u,w)>2/t^2$ 的选择。它们的总权重至多 $2/t$，因此至多新增 $t$ 个禁配邻点。
* 新解的每一项至多为一。只有当前权重至多 $2/t^2$ 的项才能增加，且每次至多增加 $1/m$。故 $4/t^2$ 是归纳中可用的统一上界。

执行 $m$ 轮后，每个活动顶点的局部质量恰为一。对应代码为 [level_step 和 smooth](Sharp/Smooth.lean)。[Pool](Sharp/Pool.lean) 使用 $C=4/\eta^2$，上界写成 $C/n^2$。

普通情形用连续性选择留有余量的密度和禁配界。稳健情形用大集合的边数下界排除删边后的大独立集。两者见 [Stability](Sharp/Stability.lean)。

## 2. 给定顶点代价，选择一条便宜的路径

固定阶数 $k\ge2$。给顶点非负代价 $c(v)$，平均值为 $a$。对每个顶点 $v$，有一个至多含 $L$ 个点的集合 $R(v)$，且关系对称。要求路径上不同的任意两点不成这种关系。令 $B=k(a+1)$。当

$$
 n>k(L+1)CBk
$$

时，[Pool.cheap](Sharp/Cheap.lean) 给出一条代价严格小于 $B$ 的 $k$ 点相容路径。实际应用时 $a\le D$，$L,k,C,D$ 都在选择 $n$ 前固定。

令 $p=1/(kn)$，$L_0(u,v)=0$。代价估计递推为

$$
 L_{j+1}(u,v)=\frac{\sum_w q_v(u,w)\big(c(w)+L_j(v,w)\big)+p}{x_{uv}} .
$$

Lean 中实数除以零给出零，延伸只使用 $x_{uv}>0$ 的状态。对 $x_{uv}L_{j+1}(u,v)$ 求和，利用 $q_v$ 的对称性和边际一致性，得到

$$
 \sum_{u,v} x_{uv} L_j(u,v)
 \le j\left(2\sum_v c(v)+n^2p\right).
$$

由此存在 $x_{uv}>0$ 的起点满足 $c(v)+L_{k-1}(u,v)<B$。初始只把 $v$ 放入路径，$u$ 仅为第一次选取转移的参考点。见 [loss_total 和 start](Sharp/Pool.lean)。

设当前路径点集为 $T$。禁止集合 $A=T\cup\bigcup_{x\in T}R(x)$ 至多含 $k(L+1)$ 点。在剩余估计低于 $B$ 时，禁止集合造成的代价损失至多 $|A|CB/n^2<p$。因此至少有一个不在 $A$ 中、转移权重为正的 $w$ 满足 $c(w)+L_j(v,w)\le L_{j+1}(u,v)$。反复延伸即可，见 [choose_step](Sharp/Grow.lean) 和 [finish](Sharp/Cheap.lean)。

## 3. 控制超图共度和方差

将已选路径的顶点集作为超边。第 $j$ 步的代价取当前顶点度数，$R(v)$ 取经过 $v$ 的所有超边之并。新路径不会重复使用已有的顶点对，共度始终至多一。每步开始平均度为 $a=jk/n$，直到平均度达到预定值 $D$。新路径的总代价小于 $k(a+1)$，其上每个顶点原来度数为非负整数，加入路径后的度数至多 $k(D+1)$，因此可取 $L=k^2(D+1)$。

平方和每轮增加 $2\sum_{v\in T}c(v)+k$。[Hyper.step](Sharp/Hyper.lean) 以此保持

$$
 n\sum_v d_j(v)^2\le (jk)^2 + 3jkn .
$$

取 $D$ 为 $k$ 的倍数，加入 $nD/k$ 条路径，得到 $\sum_v(d(v)-D)^2\le 3Dn$。选择 $D$ 时只要求它足够大，不需要让它在 Lean 的有限量词表述中随 $n$ 改变。

对外部匹配定理给定的容差 $\gamma$，设 $X$ 为度数超过 $(1+\gamma)D$ 的点集。方差界给出 $|X|\gamma^2 D\le3n$。删除与 $X$ 相交的超边，设各点度数损失为 $l(v)$。则

$$
 \gamma^2\sum_v l(v)\le 6k^2n.
$$

若新度数小于 $(1-\gamma)D$，则 $(\gamma D)^2\le 2(d(v)-D)^2+2\gamma D l(v)$。当 $6\gamma+12k^2\le\gamma^4D$ 时，这些点至多有 $\gamma n$ 个。再取 $1\le\gamma D$ 并满足匹配定理所需的度数下限，就能调用该定理。见 [prune_bounds](Sharp/Prune.lean) 和 [pool_cover](Sharp/Packing.lean)。

## 4. 平衡二部情形

设两侧各有 $m$ 点。在迭代删边后，每个顶点在另一侧至多缺 $0.06m$ 个邻点。每个顶点允许的标记数至多 $0.41m$，包含匹配判据所需的额外一个标记。

考虑辅助图两侧之间没有边的两个副本集合。将左侧选中副本的原顶点集记为 $Y$，其中第零副本入选的点集记为 $X$。右侧相应集合记为 $Z,U$。相应大小为 $y,x,z,u$。入选副本总数至多 $x+y+u+z$。若它大于 $2m$，则 $y,z>0$。若 $x,u$ 均正，则 $X,U$ 之间无边，各至多 $0.06m$ 个点。若其中一个为空，另一个至多含 $0.47m$ 个点，因为一个入选的对侧副本只能通过缺边或标记排除第零副本。故 $x+u\le0.47m$，$y+z>1.53m$。

在 $Y,Z$ 之间，每条边必须在 $Y\setminus X$ 或 $Z\setminus U$ 一端被标记。于是

$$
 y(z-0.06m)\le 0.41m(y-x+z-u).
$$

由 $(m-y)(m-z)\ge0$，左端至少为 $m(y+z-m)-0.06m^2$，而右端小于 $0.82m(y+z-m)$，与 $y+z>1.53m$ 矛盾。两侧互换再计算一次便得到双覆盖的 Hall 条件。见 [Cross](Sharp/Cross.lean)、[Bipartite](Sharp/Bipartite.lean) 和 [Balanced](Sharp/Balanced.lean)。

## 5. 相容路径与连接

在 [Run](Sharp/Run.lean) 中，$Run(F,a,b,c,d,M)$ 表示从有向边 $ab$ 走到 $cd$。$M$ 是沿途所有转弯中心组成的多重集。首尾两条边各自只提供一个端点作为中心。空行程从一条边到自身，拼接时两个多重集相加。每次转弯都要验证两条实边、两端不同、没有禁配。这个表示允许先证明反转和拼接，再统一检查顶点重数。

闭合时要求 $M$ 恰为全体顶点各一次。[Run.close](Sharp/Run.lean) 从这个条件恢复前驱和后继，证明二者互逆且不同。每个顶点的两个邻点由此确定。顺着行程能到达所有顶点，故得到连通的相容 2-正则生成子图。

连接引理只需 $\sigma=1/10$，此时割条件针对两侧都至少有 $|C|/1600$ 个顶点的割。$C$ 为在环境图内可用于连接的核心。[Reach](Sharp/Reach.lean) 以对所有合格禁用集都能实现路径的性质定义可达弧，层数控制路径的长度和剩余的避让预算。[Expansion](Sharp/Expansion.lean) 找到两个入度集合同时增长缓慢的一层，通过正反向计数限制中间集合的大小。[Bridge](Sharp/Bridge.lean) 从两端各得到超过 $3|C|/4$ 个候选终点，先实现一条路径，再把其新增顶点加入禁用集，实现另一条路径。[Join](Sharp/Join.lean) 给出只依赖割参数的常数，长度上界计新增顶点。

## 6. 先准备可切换的路径，再分配记录

[Ticket](Sharp/Ticket.lean) 区分非平凡路径、单点和分属两侧的一对单点。八元组形成的两条短路径在 [Frame](Sharp/Frame.lean) 中给出两种行程。插入时反向使用中间连接，保持两端边不变。[Pick](Sharp/Pick.lean) 先逐个选 $a,c$，再联合选 $p,q$，然后选四个外邻点。每一步在尚可处理的记录中保留一定比例的总权重，并避开已经占用的顶点。

[Loads](Sharp/Loads.lean) 使用的权重为 $2^{-j}$，其中 $j$ 是该记录已获得的可用位置数。若一轮覆盖至少 $\delta$ 倍的总权重，总权重就缩至至多原来的 $1-\delta/2$。记录数至多为 $2|C|^4$。固定足够大的整数 $K$ 使 $(1-\delta/2)^K\le 1/4$。设 $m=\lceil\beta|C|\rceil$，在 $Km$ 轮之后，指数衰减压过四次多项式，因而每条记录都有至少 $m$ 个位置。$\beta$ 可以按顶点预算预先取得足够小。

分配时将记录从 0 开始编号。Fits 要求第 $i$ 条记录有至少 $i+1$ 个位置。撤去最后一个位置时，若有一条记录第一次不再满足要求，就把这条记录安排在撤下的位置上。之后的所有编号同时减一，抵消它们可能失去的那一个位置。这是 peel 引理。[ExtendChain](Sharp/ExtendChain.lean) 对迭代次数归纳，将权重、分配与顶点预算同时保持到末尾。[Absorb](Sharp/Absorb.lean) 将结果放在两条指定有向边之间。

[Lines](Sharp/Lines.lean) 将原有 Cover 的有限序列表示转成链，包括没有显式列出的孤点。[Rich](Sharp/Rich.lean) 处理邻域之间有许多边的情形。[LargeAbsorb](Sharp/LargeAbsorb.lean) 以同一条边的两个相反方向作为输入，使行程闭合。对 $1/2<d\le5/9$，若 $l<d-1/3$，则 $d-2l>2/3-d\ge1/9$，故统一取 $1/10$ 可行。对 $d=1/2$ 且 $l<1/6$，余量大于 $1/6$。此处也使用同一证明。

## 7. 端点的大集合条件及极端分区

[Usual](Sharp/Usual.lean) 证明 DiracAbsorption。大集合条件保证割条件和所需的邻域间边数。删去吸收结构后，原有稳健覆盖归约仍适用。

当大集合条件失效，[Witness](Sharp/Witness.lean) 由见证集合的交集大小分出稀疏割与近完全割。[Divide](Sharp/Divide.lean) 按目标准邻域中的度数标记少数异常顶点。普通顶点保持原位，异常顶点一次性分配，确保向目标旧侧至少有 $n/4$ 个邻点。扣去换侧损失后仍有 $n/5$。[Dichotomy](Sharp/Dichotomy.lean) 取 $\eta=\xi=\zeta^2/10000$。

* 稀疏割中，[Crossings](Sharp/Crossings.lean) 给出两条不交的跨割边。[SparseCut](Sharp/SparseCut.lean) 在每侧把两个指定端点接入普通核心，把其他异常点作为单点预设路径加入。用严格密度路径覆盖补齐余下顶点，最后拼接两侧。
* 近完全割中，设 $k=|A|-|B|\ge0$。[Augment](Sharp/Augment.lean) 用增广路给出匹配下界。[Pave](Sharp/Pave.lean) 在高度中心上贪心取一条或两条边。[BalanceEdges](Sharp/BalanceEdges.lean) 直接构造恰好 $k$ 条边，预设森林所用顶点至多 $2k$ 个。
* [Mask](Sharp/Mask.lean) 保留全部跨割边，并在预设顶点集内保留原有边。于是每条与普通核心相接的边都跨割。两侧符号分别为 $+1,-1$。从边 $uv$ 到边 $yx$ 的行程记分为 $2\sum_{z\in M}s(z)+s(x)-s(v)$。拼接时分数相加，转弯中心都在交替核心内的行程得零分。预设的 $k$ 条内部边贡献 $2k$。[Prescribe](Sharp/Prescribe.lean) 维护这一等式。
* [DenseCut](Sharp/DenseCut.lean) 由符号和证明余图两侧等大。[LiftCover](Sharp/LiftCover.lean) 在余图子类型上调用平衡二部覆盖。[SplitPaths](Sharp/SplitPaths.lean) 把奇数阶路径的一个端点留作单点。[PairUp](Sharp/PairUp.lean) 依据总符号和为零，把单点跨侧配对并装入吸收结构。

[Supply](Sharp/Supply.lean) 先确定连接和吸收常数，再选择 $\zeta$，最后确定阶数下限。整个过程不要求从给定图反向选择渐近参数。[Complete](Sharp/Complete.lean) 将两种极端情形合并为 exceptional，连同大集合分支封闭主定理。

## 8. 文末的整数界

[StrongBlock](Sharp/StrongBlock.lean) 将原染色构造的边分配写成有向费用，分配到本端的取 $1$，其余取 $-1$。每条边两端费用之和非负。三个顶点类的局部费用上界分别为 $-2,2,0$，第一类比第二类恰多一个顶点，总上界严格为负，与分数转移的全局费用不等式冲突。

[StarBounds](Sharp/StarBounds.lean) 分别处理取整后的最低度数和分数阈值。[Sandwich](Sharp/Sandwich.lean) 从实数斜率严格低于阈值的保证出发，在整数范围中证明两个最大值存在。[Results](Sharp/Results.lean) 总结渐近界和极限。