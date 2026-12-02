# simulator

MN-Core 2 のシミュレータと、それを使ったデータ移動の可視化サイトです。

| ディレクトリ | 内容 |
|---|---|
| [core/](core/README.md) | Rust のシミュレータ（crate `mncore-sim`）。CPU 版と CUDA の GPU 版があり、公式エミュレータとビット単位で一致するように作っている。ハザード解析と、可視化用の記録も行う |
| [wasm/](wasm/README.md) | `core` をブラウザから呼ぶための WebAssembly ラッパー |
| [web/](web/README.md) | 可視化サイト（Vite + Svelte 5 + GSAP） |

公式のアセンブラとエミュレータ（リポジトリ直下の `judge/`、`setup_judge.sh` で取得）を照合に使います。

```sh
cd simulator/core
cargo test --release              # 記録済みの公式出力との照合を含む
./scripts/check-conformance.sh    # 全問題を公式エミュレータと照合する（--gpu で GPU 版も）
```

サイトの動かし方は [web/README.md](web/README.md) にあります。
