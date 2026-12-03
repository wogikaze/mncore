# SDM 全節監査の再現 VSM（2026-12-03）

SDM（MN-Core 2 ソフトウェア開発者マニュアル）の1〜4章と、Cosense の非 SDM ページの全節を、
シミュレータ（`simulator/core`）と公式エミュレータ（チャレンジ版 `gpfn3_package_main`）で照合した。
結果は `simulator/core/docs/numerics.md` にまとめている。

`repro/` には、監査の時点でシミュレータがエミュレータと一致しなかった挙動の最小の VSM を置いた。
監査は `viz/` 時代の古いツリーに対して行い、多くは上流の修正（PR #2）で、残りはこのディレクトリと一緒に入った修正で直った。
現在 `run.sh` で不一致が出るのは、チャレンジ版と SDK 0.9 で挙動が分かれ、シミュレータが SDK 0.9 側に合っている
`l1-address-past-end` と `dbg-dset-no-n-drops-cb` だけである（numerics.md の「SDK 0.9 との差」）。
エミュレータがエラーにするもの（`dbg-dset-out-of-range`、`dbg-dset-short-payload`、`mau-gm-input-e-error`、
`pe-wait-double-done`）は dump がなく `difftest_file` も止まるが、シミュレータが同じく止まることを `sdm_audit.rs` で確かめている。
`l2-dars-consecutive-nop` だけは一致する対照で、`l2-dars-consecutive` との差が nop 1つであることを示す。

```sh
(cd simulator/core && cargo build --release --bin difftest_file)
simulator/core/experiments/sdm-audit/run.sh
```

`record.sh` はエミュレータの dump を `repro/<name>.dmp` に保存する。
シミュレータを直した再現 VSM は `simulator/core/tests/sdm_audit.rs` の `FIXED` に加え、この dump と比べる回帰テストにする。
`FIXED` のうち MAU と ALU の再現 VSM は、`simulator/core/scripts/gpu-sdm-audit.sh` が GPU バックエンドの3つの実行方式でも CPU と比べる。

監査時点（古いツリー）の出力（不一致数、または `difftest_file` が止まった理由）:

| ファイル | 結果 | 内容 |
|---|---|---|
| `alu-input-r-no-normalize` | 1 / 2 | ALU 入力の単精度→半精度 `r` が正規化しない |
| `alu-msl-fixed-operand` | 4 / 4 | 精度指定のない `msl` に固定値 |
| `dbg-dset-lsh-payload` | シミュレータの解析エラー | `d set` の l / s / h 記法 |
| `dbg-dset-no-n-drops-cb` | 1 / 2 | `n` なしの `c` / `b` をアセンブラが捨てる |
| `dbg-dset-odd-long-address` | 5 / 6 | 長語アクセスの奇数アドレスを偶数に切り下げる |
| `dbg-dset-out-of-range` | エミュレータが異常終了 | 範囲外アドレスへの `d set` |
| `dbg-dset-short-payload` | アセンブラがエラー | ペイロードの長語数が足りない（シミュレータはパニック） |
| `dbg-imm-float-clamp` | 6 / 34 | 単精度の即値 |
| `dbg-imm-half-clamp` | 12 / 25 | 半精度の即値の指数欄を止める |
| `dbg-quit` | シミュレータの解析エラー | `quit` 文 |
| `l1-address-past-end` | 1 / 8 | L1BM の末尾を越えても折り返さない |
| `l1-lbi-kept` | シミュレータがエラー | 折り返しレジスタが値を保持する |
| `l1-reduce-e-to-lb` | 2 / 16 | `e` の縮約を `$lb` に書く配置 |
| `l1-reduce-max-e` | 1 / 8 | RRN max の `e` が正規化しない |
| `l1-reduce-max-r` | 1 / 1 | RRN max の `r` |
| `l1-reduce-r-to-llb` | 2 / 16 | `r` の縮約を `$llb` に書く配置 |
| `l2-dars-consecutive` | 256 / 256 | 連続する `l2bmdars` |
| `l2-dars-consecutive-nop` | 0 / 256 | 上の対照 |
| `l2-darw-dars-same-step` | 2 / 2 | 同じステップの `l2bmdarw; l2bmdars` |
| `l2-lbi-operand` | 2 / 2 | `$lbi` を L2BM 命令のオペランドに |
| `mau-dv-drop-small-product` | 1 / 1 | c よりずっと小さい積を捨てる（倍精度） |
| `mau-fm-output-r` | 6 / 8 | `fmmulr` |
| `mau-fv-drop-single-output` | 1 / 4（修正時に追加） | 同上、単精度出力。比べるのは積の名目指数 |
| `mau-fv-drop-small-product` | 1 / 1 | c よりずっと小さい積を捨てる（単精度） |
| `mau-fv-output-r-flags` | 4 / 5 | 半精度2つを出すときのマスクフラグ |
| `mau-gm-input-e-error` | エミュレータがエラー | `gmmul` の入力に `e` |
| `mau-hm-ext-low-common` | 499 / 512 | 共通指数 1〜5 の拡張表現 |
| `mau-hmfmar-drop-product` | 57 / 256 | `hmfmar` で積を捨てる |
| `mau-hmmul-x-r-no-normalize` | 48 / 64 | `hmmul` の x ポートの `r` |
| `mau-hmwrite-llr` | 4 / 8 | `hmwrite $llm…vr $llx` |
| `mau-hmwrite-odd-row` | 4 / 8 | `hmwrite` の奇数行 |
| `mau-hmwrite-row-9` | シミュレータがパニック | 同上（行 9） |
| `mau-hv-adder-grid` | 1 / 1 | `hvfmar` の加算器の格子 |
| `mau-input-e-product` | 2 / 2 | 乗算ポートの `e` |
| `mau-matrix-drop-product` | 2 / 64（修正時に追加） | `dmfma` / `fmfma` / `gmfma` / `hmfma` で y よりずっと小さい内積を捨てる |
| `mau-mwrite-e-signed-zero` | 1 / 2 | 行列レジスタ書き込みの `e` で符号つきゼロ |
| `mau-mwrite-r-no-normalize` | 1 / 8 | `hmwrite` の `r` が正規化しない |
| `mv-indirect-nd0` | 64 / 64 | `nd0` |
| `mv-indirect-no-nd` | 48 / 64 | `nd` なしの DRAM 間接参照 |
| `pe-lbf-default` | 4 / 4 | L1BM→PE 転送のないステップの後の `$lbf` |
| `pe-mask-bar` | 1 / 1 | BAR 書き込みへのマスク |
| `pe-mask-t-lower-long` | 2 / 8 | T レジスタの下位側の長語へのマスク |
| `pe-mreadf-default` | 1 / 8 | 行列読み出しのないステップの後の `$mreadf` |
| `pe-mreadf-default-y` | 4 / 8 | 同上（`$y` の列 0） |
| `pe-wait-double-done` | エミュレータが異常終了 | 完了済みの MV が2本ある `wait` |
| `pe-wait-no-mv` | 1 / 1 | 完了済みの MV がない `wait` |

`gpu_l1l2.vsm`（`gpu_l1l2.py` で生成）は、直した L1BM/L2BM の挙動をまとめた GPU バックエンドの
回帰用プログラムで、`gpu_run_program` に渡す（`simulator/core/docs/gpu-backend.md`）。

監査の後、上の再現 VSM の規則を詰めるために足したもの（どれも dump を記録している）:

| ファイル | 内容 |
|---|---|
| `alu-msr-fixed-operand` | `msl`/`msr` に `$msb1`・`$subpeid`・`$l1bid`（どれも1つの 64 bit 値） |
| `pe-wait-tags` | `wait` がタグごとに数えること、止まった後もデバッグ文は動くこと |
| `pe-wait-after-halt` | 止まった後の `wait` は、完了済みの MV が2本あっても再開もエラーもしない |
