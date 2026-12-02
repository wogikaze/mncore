# fx_export（教材のグラフコンパイラ）

PFN の教材『MN-Coreグラフコンパイラを自作して MNIST を学習させよう！』のグラフコンパイラです。
PyTorch で書いた MLP の推論・学習ステップを ONNX に export し、MN-Core 2 の VSM（と検証用の Python / C++）に compile します。
入口はリポジトリ直下の `haribote_graph_compiler.py` と `Makefile` です。

| パス | 内容 |
|---|---|
| `export.py`、`mncore_transform.py` | PyTorch → ONNX と、MN-Core 向けのグラフ変換（DL/UL の挿入、`SGDUpdate`・`LossGrad`・`ReluGrad`・`MaxSub` への融合） |
| `compile.py`、`operators/` | ONNX のノードごとに VSM・Python・C++ を生成する |
| `build_unit_tests.py`、`test.py` | グラフを演算ごとの単体テストに分解して、公式 judge で確かめる |
| `testcases/` | 単体テストが演算に対応づける MN-Core Challenge のテストケース |
| `tools/assembler`、`tools/emulator` | 公式アセンブラとエミュレータを docker で単体実行するラッパー |

```bash
./haribote_graph_compiler.py et                       # 学習ステップを export・compile・検証する
./haribote_graph_compiler.py et --mncpp --ignore=loss # C++ の経路も通す
make quick                                            # 主な検証をまとめて実行する（make help で一覧）

# 単体テスト（CI の unit_test.yml と同じ手順）
./haribote_graph_compiler.py e --ignore=loss
./haribote_graph_compiler.py build_unit_tests /tmp/train_step --mntest
./haribote_graph_compiler.py test -f unit_tests/train_step/*
```

シミュレータのベンチマークに使う `simulator/core/benchmarks/mnist_train_step.vsm` は、このコンパイラの出力です。
作り直す手順は [simulator/core/docs/throughput.md](../simulator/core/docs/throughput.md) にあります。
