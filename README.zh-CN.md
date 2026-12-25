# 向下单调需求最小费用森林的验证材料

本仓库配套 Runtao Xie 的论文 *A Tight 4/3-Approximation for Minimum-Cost Forests with Downward-Monotone Demands*。

**这是部分形式化验证。** 对一般实例，Lean 已检查从逐树计数条件到 $4/3$ 界的推导。对八顶点紧例，Lean 直接使用具体边、割、费用和扫描规则，证明对每个整数 $L\ge40$ 的结论。一般图上从输入、匹配和打包算法一直到输出的完整证明仍有未形式化的环节。

## 已完成的证明

| 内容 | 入口 |
|---|---|
| 任意图上的割与分量等价、贪心补全可行性、标记合并和代表元存活区间 | [Components.lean](Forest/Components.lean) |
| 阈值层求和、树费用分解、匹配分支逐树界 | [Layers.lean](Forest/Layers.lean) 和 [Profiles.lean](Forest/Profiles.lean) |
| 引理 5.1 的双边、单边、空购买三种计数推导 | [Witness.lean](Forest/Witness.lean) |
| 不交候选的合并、两个分支的费用界和可计算下界 | [Comparison.lean](Forest/Comparison.lean) |
| 三顶点等权路径的完整比较证书，允许任意正整数边权 | [Example.lean](Forest/Example.lean) |
| 八顶点图的最优性、外路径边的排除、强制补全和紧性极限 | [Eight.lean](Forest/Eight.lean)、[Threshold.lean](Forest/Threshold.lean)、[Credits.lean](Forest/Credits.lean)、[Sharp.lean](Forest/Sharp.lean) |

一般上界定理 `Forest.four_thirds` 的前提包括逐层分量和代表元计数、匹配比较方案的可用性、候选收益的实现、打包算法的半收益保证及费用记账。Lean 从这些前提推出两条费用界，并消去第二大边权之和。仍需通过论文论证一般图算法都能提供这些前提。匹配辅助图归约、附录局部搜索的半收益定理以及位复杂度分析尚未完整形式化。[详细前提清单](SCOPE.md)列出了每一步对应的 Lean 类型。

对于八顶点族，证明覆盖满足必要购买条件的所有选择。Lean 直接证明最优费用为 $3L+39$，补全后两个分支的费用均为 $4L+12$。由此

$$
\frac{4L+12}{3L+39}=\frac43-\frac{40}{3L+39}.
$$

Lean 用整数交叉相乘证明上述比值最终超过任意小于 $4/3$ 的非负有理数。紧性针对论文中的算法，未给出对其他多项式算法的不可近似性证明。

## 如何复查

使用 Lean 4.19.0，在干净检出目录中运行以下命令。无需下载 mathlib。

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

[公理审计](verification/audit.txt)逐项检查项目定理的传递依赖。[内核重放](verification/replay.txt)在只导入标准库的独立环境中重检安全声明。计数包含编译器生成的辅助声明，不能用作论文定理数量。

[Python 验证目录](checks/)保留了求解器、五个脚本、运行日志和校验值。复现命令见[实验说明](checks/README.md)。这些是有限实例的计算检查，与 Lean 证明范围分开。

原始工作使用 ChatGPT（OpenAI）。Codex（OpenAI）协助复核、补做五顶点割检查及本次 Lean 形式化。
