# WebSocket の再接続をどこまで検証できるか

[日本語の概要](../README.md) · [English](websocket-experiment.en.md) · [実行手順](../experiments/websocket/README.md)

## 接続の成功をどう定義するか

[横本さんの記事](https://www.m3tech.blog/entry/2026/12/21/230026)の例では、接続後に `hello` を送り、`helloAck` が届くと通信可能になる。予期せず切断された場合は 1 秒待って再接続する。連続 3 回で打ち切り、利用者の `disconnect` で停止する。

記事にある `disconnect` の規則を使い、残る五つは記事の命令型 TypeScript から再構成した。[Lean モデル](../experiments/websocket/lean/WsCore/Model.lean)では `connected` は現在のソケットが存在することを表す。応答を待つ間は `connected = true` でも `ready = false` だ。

| イベント | 基準モデルの動作 |
|---|---|
| `connect` | 既に接続中なら何もしない。それ以外は保留中のタイマーを解除し、カウンタを戻して接続する |
| `socketOpened` | 現在のソケットに `hello` を送る |
| `helloAck` | 接続中なら通信可能にし、カウンタを 0 に戻す |
| `socketClosed` | 接続中なら、上限に達した場合は停止する。それ以外はカウンタを 1 増やし、再接続を予約する |
| `retryTimerFired` | カウンタを保ったままソケットを開く。基準モデルはタイマーが有効だったと仮定する |
| `disconnect` | 接続と予約を解除し、四つの状態変数を初期化する |

## 60 通りで何が言えるか

三つの真偽値と 0〜3 のカウンタで、表現できる状態は 32 個。そのうち [`Inv`](../experiments/websocket/lean/WsCore/Spec.lean) を満たすのは 16 個、初期状態から到達できるのは 10 個だ。BFS は各状態までの最短経路を記録する。テストでは TypeScript でもその経路を再生し、同じ状態に着くことを確かめる。

[`reach_closed` と `edge_agreement_implies_trace_agreement`](../experiments/websocket/lean/WsCore/Explore.lean) がテストの根拠になる。どのイベントを受けても次の状態は 10 個の中にある。各遷移の次状態と操作列が一致するなら、帰納法で任意の有限イベント列について最終状態と操作列が一致する。前提は、実装が同じ入力に必ず同じ結果を返す純粋な関数であること。TypeScript については[差分テスト](../experiments/websocket/ts/test/b_exhaustive.ts)で照合した。

12 通りの故障注入は、未接続の 5 状態での `helloAck` と、タイマー待ちでない 7 状態での `retryTimerFired` だ。後者を無視する実装は基準モデルと 7 通りで異なる。すべて前提外の入力なので、この差は意図したものだ。

## 同じ入力で手書き版と生成版を測る

[分岐の測定](../experiments/websocket/ts/tools/branchcov.ts)では TypeScript の構文木から分岐を列挙し、V8 の実行回数を対応付けた。最短で打ち切りに達するのは次の 8 イベントだ。

```text
connect
socketClosed → retryTimerFired
socketClosed → retryTimerFired
socketClosed → retryTimerFired
socketClosed
```

6 イベントを毎回独立に等確率で選ぶと、長さ 10 の列を 20 本生成してこの分岐に 1 回以上入る確率は約 **0.038%**。各状態に残る未到達の確率を次の遷移へ配分して計算した。[シード 1〜1000 の測定](../experiments/websocket/results/b_exhaustive.json)では 0 件だった。

手書き版の構文木から 75 個の変異体を作った。型検査で 12 個が弾かれ、残る 63 個のうち基準モデルと違う出力を返した数を比較した。

| 入力 | [検出数](../experiments/websocket/results/c_mutation.json) |
|---|---:|
| ランダム 200 ステップ、シード 1 | 54/63 |
| 前提を満たす 48 通り | 58/63 |
| 到達可能な 60 通り | 60/63 |
| 到達不能な状態を含む 192 通り | 62/63 |

60 通りで差が出なかった三つのうち、二つは打ち切り時の `ready` や `retryWaiting` の初期化を省いたものだ。その分岐に着く時点で両方とも偽になっている。残り一つは `>=` を `===` に変えたもので、カウンタが上限を超えない範囲では結果が同じになる。

[生成版の実行部分](../experiments/websocket/ts/src/reducerGen.ts)は入力範囲を確認し、行を引いて結果を復元する。上限 3 では 192 通りすべてを Lean の直接計算と比較した。上限 5 では表の 288 行のうち到達可能な 84 通りを比較した。上限 3 のままの手書き版が異なったのは、カウンタが 3 または 4 のときの `socketClosed` だった。

## 検査をすり抜けた二つの実装

**カウンタを早く戻す。** [`bugResetOnOpen`](../experiments/websocket/lean/WsCore/BlindReview.lean) は、元の 4 条件を満たすことが Lean で証明できる。初回のテストはサーバーが毎回接続に失敗する場合を調べていた。この経路では `socketOpened` が一度も起きず、早すぎるリセットを見逃す。

独立レビューでは、ソケットの状態、タイマー、利用者による停止、実際に発行された再接続命令を追跡した。応答、明示的な切断、新たにソケットを開く利用者操作で連続失敗の区間を区切る。`cl_retry_bound` は、この区間内の自動接続を数える。[10 手の反例](../experiments/websocket/results/retry-witness.txt)では 4 手目だけでカウンタが早く戻る。

**キャンセル命令を省く。** [`reduceWsNoCancel`](../experiments/websocket/lean/WsCore/SpecExt.lean) は、切断時に状態を初期化しても `cancelRetry` を発行しない。`noSpuriousTimer` を仮定すると、予約なしの状態でタイマーが発火する経路は調べる前に除外される。そこで、状態とは別にタイマーの個数を追跡した。

| [ログと資源の観測](../experiments/websocket/results/d_real_network.json) | 切断直後のタイマー | 遅れて発火 | 再接続 |
|---|---:|---|---:|
| 正常な処理 | 0 | なし | 0 |
| ラッパーがタイマーのハンドルを紛失 | 1 | あり | 1 |
| 同じ紛失に対し、Reducer が無効な発火を無視 | 1 | あり | 0 |

イベントログで違反が分かるのはインデックス 5（先頭は 0）のタイマー発火時だ。資源の不一致は一つ前の `disconnect` で分かる。原因を区別するには、そのとき `cancelRetry` が出たかも記録する。実機テストはローカルの WebSocket と 100 ms のタイマーを使った。1 秒という時間精度や、ブラウザのコールバック順序は証明の範囲外だ。

## レビューの条件

レビュー用の AI には三つの要求、モデル、元の性質、有限集合の補助関数を渡した。追加の性質と変異体は伏せた。[相互評価](../experiments/websocket/results/blind_review_eval.txt)ではレビュー側の 9 条件が 10 件中 9 件を検出した。残る 1 件は元の条件で見つかった。逆方向で見逃したのは、応答前に通信可能になる実装、`hello` を送らない実装、カウンタを早く戻す実装だ。

最初の切断後の探索は深さ 6、レビュー側の閉ループ探索は最大 14 イベント。レビュー側の有限チェックの一部は `native_decide` を使い、Lean コンパイラに依存する。[定理ごとの依存関係](../experiments/websocket/results/axioms.txt)も確認できる。
