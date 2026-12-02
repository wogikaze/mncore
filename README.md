# MN-Core 2 toolchain

MN-Core 2 向けのコンパイラ、シミュレータ、問題集、意味論の形式化を集めたリポジトリです。

出発点は PFN の教材『MN-Coreグラフコンパイラを自作して MNIST を学習させよう！』のグラフコンパイラです（[ブログ](https://tech.preferred.jp/ja/blog/mn-core2_graphcompiler_scratch/)、[スライド](https://speakerdeck.com/pfn/202512_mncore-graph-compiler-mnist)、[MN-Core Challenge の特設問題セット](https://mncore-challenge.preferred.jp/mnist/)）。

## 構成

| ディレクトリ | 内容 |
|---|---|
| [simulator/](simulator/README.md) | MN-Core 2 のシミュレータ（Rust、CPU と GPU）。公式エミュレータとビット単位で一致するように作り、照合テストを持つ。ブラウザで動くデータ移動の可視化サイトもここにある |
| [mncompile/](mncompile/README.md) | Python で書いたカーネルと入出力の契約から VSM を生成する汎用コンパイラ |
| [graph_compiler/](graph_compiler/README.md) | 教材のグラフコンパイラ（PyTorch の MLP → ONNX → VSM）。`haribote_graph_compiler.py` と `Makefile` が入口 |
| [problems/](problems/README.md) | MN-Core Challenge の問題（MNIST 特設 48 問と元の 25 問）。問題文、公式テストケース、最短の Accepted 解 |
| [proofs_lean/](proofs_lean/README.md) | VSM の意味論の Lean 4 による形式化と、公式ツールとの照合記録 |
| [docs/](docs/README.md) | MN-Core 2 ソフトウェア開発マニュアル（SDM）の整理版と、問題を解くためのメモ |
| [tools/](tools/README.md) | VSM の整形ツールと VS Code 拡張 |

## セットアップ

Ubuntu 22.04（WSL 可）で使っています。mac では Docker が必要です。

```bash
pip install -r requirements.txt   # Python 3.10 以上
bash setup_judge.sh               # 公式のアセンブラ・エミュレータ・judge を judge/ に置く（git 管理外）
```

シミュレータには Rust（stable）、`proofs_lean/` には `proofs_lean/lean-toolchain` の Lean 4（elan）、可視化サイトには Node.js を使います。

## よく使うコマンド

```bash
# 問題の解答を公式 judge で確かめる
python3 problems/run_problem.py 1.a-b --solution problems/1.a-b/answer.vsm -v

# シミュレータのテストと、公式エミュレータとの照合（GPU があれば --gpu も）
cd simulator/core && cargo test --release && ./scripts/check-conformance.sh

# 汎用コンパイラでカーネルをコンパイルする
python3 -m mncompile mncompile/examples/sigmoid_like.py --contract mncompile/examples/sigmoid_like.json --output /tmp/out

# 教材コンパイラ：MNIST の学習ステップを export・compile・検証する
./haribote_graph_compiler.py et

# Lean の形式化をビルドして検査する
cd proofs_lean && lake build && python3 scripts/check.py
```

## CI

| ワークフロー | いつ | 内容 |
|---|---|---|
| `proofs-lean.yml` | `proofs_lean/`、`simulator/core/` の変更 | Lean のビルドと検査（記録した公式ツールの出力をプローブで再現する）、照合記録を読むシミュレータのテスト |
| `unit_test.yml` | `graph_compiler/` まわりの PR | 教材コンパイラの単体テスト。master より PASS が減るか FAIL が増えると失敗 |
| `master_baseline.yml` | `graph_compiler/` まわりの master への push | 上の比較に使う master の結果を記録する |
