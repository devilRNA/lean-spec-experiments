# Lean と AI で仕様の抜けを探す

**日本語** · [English](README.en.md) · [简体中文](README.zh-CN.md)　｜　[WebSocket の実行手順](experiments/websocket/README.md) · [DNS の実行手順](experiments/dns-concurrency/README.md)

「自動再接続は連続 3 回まで」。ところが、Lean で `retryCount ≤ 3` の証明を通過した実装が、**4 回目の再接続**を指示した。

きっかけは、エムスリーテックブログに掲載された横本さんの[「プログラムを検証するLeanを検証したい」](https://www.m3tech.blog/entry/2026/12/21/230026)だった。記事では WebSocket の接続管理を例に、設計を Lean で証明し、TypeScript の実装と照合し、最後に実行ログで環境の前提を確かめている。

```mermaid
flowchart LR
    L["Lean proofs"] --> D["Lean vs. TypeScript"]
    D --> R["Replay runtime logs"]
```

私はこの例をもとに WebSocket の接続管理を組み直し、AI エージェントと三つの問いを検証した。冒頭の反例は、三つ目の実験で仕様の抜けを確かめるために作った誤った実装（変異体）で見つかった。

さらに同じ視点から、2025 年 10 月の Amazon DynamoDB の DNS 障害を題材に、並行更新で仕様の抜けをどこまで検出できるかも試した。

## 1. すべての遷移をテストできるか

記事のランダムテストでは、再接続を打ち切る分岐を一度も通らなかった。そこで、初期状態から幅優先探索（BFS）で到達できる状態を列挙し、それぞれに 6 種類のイベントを与えた。

**10 状態 × 6 イベントで 60 通り**。うち 48 通りは環境の前提を満たす。残る 12 通りは、切断中の `helloAck` などを意図的に与える故障注入だ。

| 手書きの TypeScript に与えた入力 | 通過した分岐 | 再接続の打ち切り |
|---|---:|---|
| ランダムな 10 ステップの系列を 20 本（シード 1） | 21/22 | 未到達 |
| 前提を満たす 48 通り | 21/22 | 到達 |
| 故障注入を含む 60 通り | **22/22** | 到達 |

記事の実装では 20/21 だった。今回の[ランダムテスト](experiments/websocket/results/a_baseline.json)と[前提を満たす全遷移のテスト](experiments/websocket/results/b_exhaustive.json)は、どちらも 21/22。後者が通らなかったのは、切断中の応答を無視する分岐だ。

同じ入力から必ず同じ結果を返す純粋な関数なら、60 通りで次の状態と操作列が一致すれば、任意の長さのイベント列でも一致する。[この性質を Lean で証明した](experiments/websocket/lean/WsCore/Explore.lean)。

## 2. 同じモデルから実装も作れるか

テストの期待値には、次の状態と実行すべき操作がそろっている。これを到達不能な組み合わせも含めて Lean から[遷移表](experiments/websocket/ts/src/generated/wsTable.ts)に出力し、TypeScript で参照した。

```mermaid
flowchart TD
    R["Lean reducer"] -->|BFS| S["10 reachable states"]
    S -->|6 events each| T["60 transition tests"]
    R -->|All 32 states| G["192 table rows"]
    G --> I["TypeScript lookup"]
    T --> C["Compare state and effects"]
    I --> C
```

再接続の上限を **3 回から 5 回**に変えると、表は 192 行から 288 行に増えた。新たに到達可能となる遷移を含む 84 通りで照合すると、再生成した表はすべて一致した。上限 3 のままの手書き版は、切断時に再試行するかどうかの判断が 2 通りで食い違った。

生成したのは状態と操作を返す純粋な関数（Reducer）の中核だ。ソケットやタイマーを動かすラッパーは、ローカルの WebSocket サーバーと実行ログで検証した。

## 3. 証明した性質は、利用者の期待を表しているか

元の 4 条件に 9 条件を加えると、用意した 10 件の不具合をすべて検出できた。そこで、追加した検査と不具合例を伏せて別の AI エージェントに仕様レビューを依頼した。そのエージェントが作った不具合を含む実装 13 件のうち、**3 件は私の検査をすり抜けた**。

その一つが、ソケットが開いた瞬間にカウンタをリセットする実装だ。アプリケーションの応答 `helloAck` を待つ間に切断されると、失敗が続いているのに、また 3 回試せる。

| [反例の抜粋](experiments/websocket/results/retry-witness.txt) | `retryCount` | 自動再接続の累計 |
|---|---:|---:|
| 3 手目　最初の再接続を開始 | 1 | 1 |
| 4 手目　ソケットが開く。応答はまだない | 0 | 1 |
| 8 手目　3 回目を開始 | 2 | 3 |
| 10 手目　4 回目を開始 | **3** | **4** |

この実験では、応答を受け取るか、利用者が切断または新規接続するまでを一続きとした。レビューで提案された検査は、実装のカウンタとは別に、自動で発行された `openSocket` を数える。

[WebSocket の検証記録](docs/websocket-experiment.md) · [レビューで得た性質と反例](experiments/websocket/lean/WsCore/BlindReview.lean)

## DNS の並行更新でも、仕様の抜けを見つけられるか

次は、通常の更新手順と「常に名前解決できること」という要件から、AI がどんな検査を提案できるかを調べた。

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

Planner が作った計画を複数の Enactor が並行して適用する。新旧の確認は開始時に 1 回。更新はエンドポイントごとに行い、完了後に古い計画と関連レコードを削除する。

事故を知った上で Lean の参照モデルを作り、別の AI には「ディレクトリの公開」と言い換えた課題から Python モデルを作ってもらった。両方の結果を保存してから [AWS の障害報告](https://aws.amazon.com/message/101925/)と照合した。課題には競合の手掛かりがあり、AI が事故を知っていた可能性もある。

### 更新完了時にはレコードがあった

参照モデルでは **10 手**でレコードが空になった。遅れた A が B の更新を上書きし、B が古い計画を削除すると、使用中のレコードも消える。AWS が報告した競合と同じ仕組みだ。図の版番号はモデル上の例で、下段に修正案を示した。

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

Python モデルでは、[初期仕様 5 項目をすべて満たす 13 手の実行](experiments/dns-concurrency/results/directory-trace.txt)が見つかった。12 手目の完了時には両方のレコードがある。13 手目の削除で両方とも消えた。**利用者は削除直後にも問い合わせる。** 完了時の確認だけでは足りなかった。

| 修正案 | 参照モデルで起きたこと |
|---|---|
| 書き込み時に完了済みの版を再確認 | 完了の記録が遅れるため、同じ 10 手で空になる |
| 参照中の計画を削除対象から外す | 空になるのは防げるが、古い版への上書きは残る |
| 期限のない全体ロック | 更新が直列化し、保持者が止まると他の実行者も進めない |
| エンドポイントごとに版を比較して条件付きで書く | 並行更新を保ち、古い版への上書きを防ぐ |

最後の案では、版 v の適用を終えると、全エンドポイントが v 以上になっている。その後も版は下がらないので、v より古い計画を削除してもレコードは残る。[Lean での証明](experiments/dns-concurrency/lean/Dns/Proofs.lean)は参照モデルの規模によらず成り立つ。

### 二つのモデルがそろって外した予測

最も意外だったのは、障害の後だ。両モデルでは、次の計画で空のレコードを書き直せた。実際には後続の更新が適用できず、復旧には人の介入が必要だった。

```mermaid
flowchart TD
    E["Empty endpoint"] --> M["Both initial models"]
    E --> A["AWS incident"]
    M -->|A new plan can write| R["Recovery possible"]
    A -->|Later updates blocked| H["Manual repair"]
```

両モデルとも「空でも書ける」と仮定していた。「置き換えるには現在の計画が必要」と仮定を変えると、[新しい計画でも書き込めなくなった](experiments/dns-concurrency/results/replay.txt)。これは一つの仮説だ。AWS は後続の更新を妨げた具体的な条件を公表していない。

[DNS の検証記録](docs/dns-concurrency-experiment.md) · [12 設計の比較](experiments/dns-concurrency/results/summary.md)

## 次に仕様を書くときに

小さな状態機械なら、モデルからテストも実装の一部も作れる。AI と短時間で反例を試せるようになって、私が時間をかけたい問いも変わった。何をもって再接続の成功とするのか。実際のシステムは空のレコードに書き込めるのか。

どちらも、モデルだけを見ていると見落としやすい。横本さんが証明の先で実行ログまで確かめていた理由を、二つの実験を通して実感した。

**AI の利用**　私は問いを立て、実験を企画し、結果の解釈を主導した。AI エージェントはモデリング、実装、テスト、証明、仕様レビュー、文書の整理を支援した。
