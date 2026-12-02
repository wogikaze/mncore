# simulator/core（`mncore-sim`）

MN-Core 2 の VSM を実行する Rust のシミュレータです。
公式エミュレータ（judge v20240826 の `gpfn3_package_main`）とビット単位で一致させることを目標にし、ずれは記録した公式出力との照合テストで固定しています。

- `src/`：パーサ（`vsm.rs`）、発行条件の検査（`issue.rs`）、ハザード解析（`hazard.rs`）、マシン本体（`machine.rs`、`blocks.rs`、`mv.rs`）、浮動小数点（`float.rs`、`rrn.rs`）、縮小トポロジ（`topology.rs`）、実行の入口（`run.rs` の `Sim`）。
- `src/gpu.rs`、`src/gpu/`、`gpu/*.cu`：CUDA の GPU 版。命令列ごとのカーネル、プログラム全体のインタプリタ、JIT の 3 つの実行方式がある。
- `tests/`：公式出力を記録した `*_reference.tsv` を、エミュレータなしで再生するテスト（`tests/common/mod.rs`。`MNCORE_RECORD=1` で記録し直す）と、全問題の解答を公式エミュレータと照合する `problem_conformance.rs`。
- `docs/`：シミュレータの資料。
- `experiments/`：浮動小数点の振る舞いを公式ツールで調べた実験（`float.rs` などが参照する）。

## コマンド

公式ツールを使うものは、リポジトリ直下の `judge/`（`setup_judge.sh` で取得）か、環境変数 `MNCORE_EMU_DIR` を使います。

```sh
cargo test --release
./scripts/check-conformance.sh          # CPU 版と公式エミュレータの照合、cargo test、縮小トポロジ
./scripts/check-conformance.sh --gpu    # GPU 版の照合も加える
```

| バイナリ | 用途 |
|---|---|
| `sim_run` | VSM を実行して `d get` の値を表示する（`--topology` で縮小トポロジ） |
| `difftest_prog` / `difftest_file` / `difftest_fuzz` / `difftest_mau` | 問題の解答、1 ファイル、ランダムな命令列、MAU 命令を公式エミュレータと比べる |
| `vsm_diff_state` | 2 つの VSM を同じランダムな初期状態から実行し、最後の状態の差を出す |
| `hazard_check` | ハザード解析を公式アセンブラの判定と照合する |
| `bench_sim` | スループットを測る（`--official` で公式エミュレータも） |
| `viz_trace` | 可視化サイト用の記録を JSON で書く |
| `gpu_run_program` | プログラム全体を GPU で実行し、CPU 版と最後の状態を比べる（`--engine program\|jit`） |
| `gpu_*_conformance` | GPU 版の ALU、L1BM、MAU、メモリの経路を CPU 版と照合する |
| `gpu_train` | 教材の MNIST 学習ステップを GPU で繰り返し実行する |

## 資料

- [docs/numerics.md](docs/numerics.md)：SDM に書かれていない、公式エミュレータで実測した数値の振る舞い
- [docs/topology.md](docs/topology.md)：L2B・L1B・MAB の数とメモリ容量を減らした構成（縮小トポロジ）
- [docs/throughput.md](docs/throughput.md)：シミュレータと公式エミュレータの実行速度
- [docs/gpu-backend.md](docs/gpu-backend.md)、[docs/gpu-instruction-coverage.md](docs/gpu-instruction-coverage.md)：GPU 版の設計と対応範囲

## ハザード解析

`hazard.rs` は SDM 3.6.3 のデータ競合とポート衝突を、アセンブラと同じ「命令が発行サイクルで全領域にアクセスする」扱いで検査します。

judge v20240826 のアセンブラは、プログラムのそれより前に nop が 1 つでもあると、3.6.3.1（L1BM→L2BM 転送の直後に、重なる L2BM を読む MV）のデータ競合を見逃します。
MN-Core SDK 0.9 のアセンブラと `hazard.rs` は、SDM どおりにこれをエラーにします。
judge で通っても、この並びは実機では競合になりえます。
