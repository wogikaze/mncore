# simulator/wasm

シミュレータ（`../core`、crate `mncore-sim`）を WebAssembly にして、可視化サイト（`../web`）から呼べるようにするラッパーです。
`../web/src/lib/sim.worker.ts` が `pkg/` を読み込みます。

```sh
wasm-pack build --release --target web   # pkg/ を作る（git 管理外）
```
