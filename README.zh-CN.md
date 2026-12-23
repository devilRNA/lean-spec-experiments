# 用 Lean 和 AI 找出规格说明里的遗漏

[日本語](README.md) · [English](README.en.md) · **简体中文**　｜　[复现实验](#复现实验) · [WebSocket 运行指南](experiments/websocket/README.md) · [DNS 运行指南](experiments/dns-concurrency/README.md)

“连续自动重连不得超过 3 次。”我用 Lean 证明了客户端的重试计数器始终满足 `retryCount ≤ 3`。可在同一个实现里，客户端还是发出了**第 4 次自动重连指令**。

这个实验的灵感来自横本在 M3 技术博客上发表的[《プログラムを検証するLeanを検証したい》](https://www.m3tech.blog/entry/2026/12/21/230026)。他以 WebSocket 连接管理为例，先用 Lean 验证设计，再和 TypeScript 实现逐项比对，最后回放运行日志，检查真实环境是否符合模型的假设。

```mermaid
flowchart LR
    L["Lean proofs"] --> D["Lean vs. TypeScript"]
    D --> R["Replay runtime logs"]
```

我参考这个例子，重新实现了 WebSocket 连接管理逻辑，和 AI 智能体一起研究了三个问题。在第三个实验里，我们故意给实现引入缺陷，看看哪些错误能通过现有检查。开头的反例就来自这样一个有缺陷的实现，也叫“变异体”。

接着，我把同样的方法用在了 2025 年 10 月 Amazon DynamoDB 的 DNS 故障上。多个执行器同时更新记录时，怎样才能发现规格里遗漏的条件？

## 1. 能测遍所有状态转移吗？

原文的随机测试一次也没走到“达到上限，停止重连”这个分支。我从初始状态出发，用广度优先搜索（BFS）找出所有可达状态，再给每个状态分别输入 6 种事件。

**10 个可达状态 × 6 种事件，共 60 种组合。** 其中 48 种符合模型对运行环境的假设。其余 12 种用来做故障注入，比如让已经断开的客户端收到服务器的确认消息 `helloAck`。

| 手写 TypeScript 实现的测试输入 | 覆盖的分支 | 是否触发重连上限 |
|---|---:|---|
| 20 组随机序列，每组 10 步，随机种子为 1 | 21/22 | 否 |
| 符合环境假设的 48 种组合 | 21/22 | 是 |
| 包含故障注入的全部 60 种组合 | **22/22** | 是 |

原文用的是另一份实现，覆盖了 21 个分支中的 20 个。在我的实现中，[随机测试](experiments/websocket/results/a_baseline.json)和[符合环境假设的穷举测试](experiments/websocket/results/b_exhaustive.json)都覆盖了 22 个分支中的 21 个。两者漏掉的分支却不同。前者没触发重连上限，后者没走到“断开后忽略确认消息”这个分支。

只测单步转移，怎么知道连续执行很多步会怎样？关键在于，每走一步，下一状态仍在这 10 个可达状态之内。如果实现是确定性的纯函数，在这 60 种组合上都与模型产生相同的下一状态和操作序列，那么从初始状态出发，两者对任意有限事件序列的结果都会一致。我[用 Lean 证明了这一点](experiments/websocket/lean/WsCore/Explore.lean)。

## 2. 同一个模型也能生成实现吗？

每个测试的预期结果已经包含了下一状态和要执行的操作。我让 Lean 把它们导出成一张[状态转移表](experiments/websocket/ts/src/generated/wsTable.ts)，供 TypeScript 直接查表。模型用 3 个布尔值和一个取值为 0 到 3 的计数器表示状态。把不可达的状态也算上，共有 32 种状态，分别配上 6 种事件，表里就有了 192 行。

```mermaid
flowchart TD
    R["Lean reducer"] -->|BFS| S["10 reachable states"]
    S -->|6 events each| T["60 transition tests"]
    R -->|All 32 states| G["192 table rows"]
    G --> I["TypeScript lookup"]
    T --> C["Compare state and effects"]
    I --> C
```

把重连上限**从 3 次改为 5 次**后，表增至 288 行。我用全部 84 种可达的状态与事件组合做了比对，重新生成的实现与 Lean 的结果完全一致。手写版仍沿用 3 次的上限，因而有两处差异。计数器为 3 或 4 时，连接一旦断开，手写版就会停止重试，新规格允许继续。

模型生成的是负责计算下一状态和操作序列的纯函数（reducer）。实际打开套接字、启动和取消定时器的代码在外层。我用本地 WebSocket 服务器和运行日志测试了这部分代码。

## 3. 证明的性质符合用户的预期吗？

我在原有的 4 项检查上增加了 9 项，成功检出了事先准备的全部 10 个错误。随后，我请另一个 AI 智能体审查规格，没有向它展示新增的检查和错误样例。它构造了 13 个有缺陷的实现，**其中 3 个通过了我的全部检查**。

其中一个实现[一收到 `socketOpened` 就把计数器清零](experiments/websocket/lean/WsCore/BlindReview.lean#L334-L336)。此时客户端刚发出 `hello`，还在等服务器回复 `helloAck`。如果这时连接又断了，应用层握手一次也没成功，客户端却又有了 3 次重试机会。

| [反例中的关键步骤](experiments/websocket/results/retry-witness.txt) | `retryCount` | 累计自动重连次数 |
|---|---:|---:|
| 第 3 步，发起第 1 次重连 | 1 | 1 |
| 第 4 步，套接字已打开，尚未收到确认 | 0 | 1 |
| 第 8 步，发起第 3 次重连 | 2 | 3 |
| 第 10 步，发起第 4 次重连 | **3** | **4** |

怎样才算一轮连续重试结束？在这个实验里，收到 `helloAck`、用户主动断开或用户发起一次新连接，都意味着这一轮结束。审查时提出的新检查在每一轮里单独统计系统自动发出的 `openSocket` 指令。这样，即使实现提前把计数器清零，第 4 次重连也能被发现。

WebSocket 实验记录（[日文](docs/websocket-experiment.md) · [英文](docs/websocket-experiment.en.md)） · [审查中提出的性质和反例](experiments/websocket/lean/WsCore/BlindReview.lean)

## DNS 并发更新时，规格里又漏了什么？

如果只给出正常的更新流程，以及“用户随时查询都能解析到地址”这个要求，AI 会提出哪些检查？

```mermaid
flowchart TD
    P["DNS Planner"] --> V["Versioned plans"]
    V --> A["Enactor A"]
    V --> B["Enactor B"]
    A -->|Write| D["DNS endpoints"]
    B -->|Write| D
    A --> C["Cleanup after completion"]
    B --> C
    C -->|Delete old plans| V
    C -->|Remove matching records| D
```

规划器（Planner）生成带版本号的更新计划，多个执行器（Enactor）并行应用这些计划。每个执行器只在开始时检查一次计划是否过期，随后逐个更新端点。更新完成后，它会清理旧计划及其关联的 DNS 记录。

我在了解事故经过的情况下建立了 Lean 参考模型。另一个 AI 智能体拿到的是一道改写成“发布目录”的题目，据此建立了 Python 模型。我先保存两边的结果，再对照 [AWS 故障报告](https://aws.amazon.com/message/101925/)。题目保留了并发更新和清理旧记录的线索，智能体也可能认出了这起公开事故。

### 更新完成时，记录明明还在

Lean 参考模型只用 [10 步](experiments/dns-concurrency/results/traces.txt)就能让一个端点的记录变空。执行器 B 先写入新版 v4，迟到的 A 又用旧版 v2 覆盖了它。随后 B 清理旧计划 v2，连同端点正在使用的记录一起删掉了。

这个过程与 AWS 报告中的竞态一致。下图用模型中的版本号对比两种写法。上半部分直接覆盖记录，下半部分在同一事务里比较版本，只有新版本才能写入。

```mermaid
sequenceDiagram
    participant A as Slow A
    participant D as Endpoint
    participant B as Fast B
    Note over A: Picks v2
    Note over A,B: Planner produces v3 and v4
    Note over B: Picks v4
    B->>D: Write v4
    alt Unconditional write
        A->>D: Overwrite with v2
        B->>D: Finish v4, delete v1 then v2
        Note over D: Empty
    else Atomic version check
        A->>D: Try v2
        D-->>A: Skip, already at v4
        B->>D: Finish v4, delete v1 then v2
        Note over D: Still v4
    end
```

Python 模型找到了一条[通过全部 5 项初始检查的 13 步执行路径](experiments/dns-concurrency/results/directory-trace.txt)。第 12 步标记更新完成时，两条记录都在。第 13 步执行清理，两条记录一起消失。规格只要求在标记完成时检查记录是否为空，**用户却随时可能查询，包括清理刚结束的那一刻**。

| 修改方案 | Lean 参考模型中的结果 |
|---|---|
| 写入时重新读取已完成的版本号 | 完成标记更新得较晚，沿着同样的 10 步仍会删空记录 |
| 清理时跳过仍被引用的计划 | 记录得以保留，旧版本仍可能覆盖新版本 |
| 使用永不过期的全局锁 | 更新只能串行执行。持锁者一旦停住，其他执行器也无法继续 |
| 在同一事务里比较端点版本，只写入更新的版本 | 保留并发更新能力，端点版本不会回退 |

最后一种方案为什么有效？当执行器完成版本 *v* 的更新时，每个端点的版本都已经达到或超过 *v*。此后端点的版本只会保持不变或升高。因此，以本次完成的版本 *v* 为准，清理更早的计划就不会删掉正在使用的记录。[Lean 证明](experiments/dns-concurrency/lean/Dns/Proofs.lean)对任意规模的参考模型都成立。

### 两个模型都误判了系统的恢复能力

最让我意外的是，两个模型都能靠下一份计划把空记录重新填上。实际事故中，后续更新无法生效，最终需要人工介入才能恢复。

```mermaid
flowchart TD
    E["Empty endpoint"] --> M["Both initial models"]
    E --> A["AWS incident"]
    M -->|A new plan can write| R["Recovery possible"]
    A -->|Later updates blocked| H["Manual repair"]
```

我试着把“空记录也能直接写入”改成“替换记录前必须先找到当前有效的计划”。这样一来，[新计划也写不进去了](experiments/dns-concurrency/results/replay.txt)。这是对恢复受阻的一种可能解释。AWS 没有公开究竟是哪项内部条件阻止了后续更新。

DNS 实验记录（[日文](docs/dns-concurrency-experiment.md) · [英文](docs/dns-concurrency-experiment.en.md)） · [12 种设计的对比结果](experiments/dns-concurrency/results/summary.md)

## 复现实验

我在 macOS（arm64）上用 Lean 4.37.1 运行了两组实验。WebSocket 实验还用到了 Node.js 25.8.1 和 npm 11.11.0，DNS 实验用到了 Python 3.14.3。请分别从仓库根目录执行以下两组命令，无需 AWS 凭据或 AI 账号。

**WebSocket**　脚本会启动本地服务器。看到 `WebSocket checks passed.` 即表示检查通过。

```bash
cd experiments/websocket
npm ci --prefix ts --ignore-scripts --no-audit --no-fund
bash scripts/run_all.sh
```

**DNS**　两个脚本在本地模拟更新和清理，依次输出 `DNS reference checks passed.` 和 `Directory checks passed.`。

```bash
cd experiments/dns-concurrency
bash scripts/run_all.sh
bash blind/run.sh
```

## 下次写规格时，我会先问什么？

对于小型状态机，同一个模型就能生成测试和一部分实现。借助 AI，我可以很快地试出反例，也就有更多时间琢磨两个问题。套接字打开时，用户就算重连成功了吗？记录一旦被删空，实际系统还能写回去吗？

这两个问题都很容易在建模时被当成理所当然的前提。做完这两组实验，我才体会到横本为什么在完成证明之后，还要回头核对运行日志。

**AI 的使用**　我负责提出问题、设计实验，并主导对结果的解读。AI 智能体协助建模、编写代码和测试、完成证明、审查规格及整理文档。
