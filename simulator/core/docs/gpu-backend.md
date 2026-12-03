# GPU バックエンド

## 実行環境

ホストは WSL2 で、GPU は `/dev/dxg` 経由で見える。
`/dev/nvidia*` は存在しないが、`/usr/lib/wsl/lib/libcuda.so.1` があるので CUDA Driver API は使える。
Linux 用の CUDA ツールキットは入っていない。
NVRTC は PyTorch の CUDA wheel に同梱されている `nvidia/cuda_nvrtc/lib/libnvrtc.so.12` を使う。
`nvcc` は不要。

NVRTC は `--device-int128` を付けるとデバイスコードで `unsigned __int128` を扱える。
これで [float.rs](../src/float.rs) の 128 bit の仮数演算をほぼそのまま移植できる。

## f32 vfma のプロトタイプ

- [vfma_kernel.cu](../gpu/vfma_kernel.cu) は `Fmt`、`Val`、`decode`、`round_pack`、`mul_exact`、`add_exact`、`align_c`、`vfma` を CUDA に移したもの。
- [vfma_vectors.rs](../src/bin/vfma_vectors.rs) はランダムな 100 万組の (a, b, c) と、CPU の `float::vfma` の結果を出力する。
- [check_vfma.py](../gpu/check_vfma.py) は NVRTC でコンパイルし、Driver API で実行して全ビットを比較する。

```sh
cd simulator/core
cargo run --release --bin vfma_vectors -- 1000000 target/vfma_vectors.bin
python3 gpu/check_vfma.py target/vfma_vectors.bin
```

結果:

- 100 万組で mismatch 0。
- バッチ実行は約 4.6 Gvfma/s。
- 1 行分（4,096 PE × 4 サイクル × 2 レーン = 32,768 vfma）の起動は 7.8〜8.2 µs。
- 3,558 行を同一ストリームに積んで 28 ms。

CPU の `fvfma` は 1 行あたり約 3.8 ms（500 行のマイクロベンチ）なので、GPU の方が 2 桁以上速い。

## まだ必要なもの

- LM/GRF の状態を VRAM に置いたままにする。144 MB。
- ALU、MAU（half/double を含む）、マスク、forwarding、msl/msr、block-float、L1BM/L2BM、行列のカーネル。
- 行間の依存は同一ストリームの順序で保証する。1 行 1 カーネルで足りる見込み。
- mncore-sim への組み込みと、`difftest_prog` 相当のビット一致確認。

## 制約

- 起動オーバーヘッドは 1 行 5〜10 µs。3,558 行で 28〜36 ms なので、全体では支配的にならない。
- f32 の vfma は確認済みだが、half と double、block-float はまだ移植していない。
- GPU の状態を毎行ホストに戻すと PCIe 転送が支配的になる。状態は VRAM に置いたままにする。

## Rust ラッパー

[simulator/core/src/gpu.rs](../src/gpu.rs) は `libloading` で `libcuda.so.1` と NVRTC を実行時に読み、カーネルのコンパイル、コンテキスト、バッファ、起動を Rust から扱う。
[simulator/core/src/bin/gpu_vfma.rs](../src/bin/gpu_vfma.rs) は CPU の `float::vfma` と全ビットを比較する。

```sh
cd simulator/core
cargo run --release --bin gpu_vfma -- 1000000
```

結果:

- 100 万組で mismatch 0。
- CPU は約 15 Mvfma/s。
- GPU は入出力の 12 MB 転送を含めて約 89 Mvfma/s。

この計測は毎回 4 本のバッファを確保し、入力と出力を PCIe で往復させる。
実際のバックエンドでは状態を VRAM に置いたままにするので、この転送は毎行には入らない。
転送を含めた数値は、状態を毎回ホストと往復させてはいけないことの確認でもある。

## MAU 行の実行

`GpuState` は LM0/LM1/GRF0/GRF1 の 144 MB を VRAM に確保し、初期状態だけ転送する。
`mau_line` カーネルは 1 スレッド 1 PE で、4 サイクル分をすべて読んでから書く。
1 サイクルずつ読み書きすると、同じ行の別サイクルが書いた領域を別サイクルが読む場合に CPU と順序が変わるため。

対応している範囲:

- f32 の FMA、MUL、ADD、PASSA。
- `wl = 2`（2 レーン）。
- LM0/LM1/GRF0/GRF1 の直接アドレス。
- マスク、forwarding、T 間接、base レジスタ、neg/ext/rnd はまだ未対応。

[simulator/core/src/bin/gpu_mau.rs](../src/bin/gpu_mau.rs) は同じランダム行を CPU と GPU で実行し、4 本のメモリ全体を比較する。

```sh
cd simulator/core
cargo run --release --bin gpu_mau -- 3558
```

結果:

- 3,558 行で mismatch 0。
- CPU 5.58 秒、GPU 111 ms（行あたり約 31 µs）。
- 状態の転送は最初の 1 回だけで、行ごとの転送はない。

## VSM の MAU 行

[simulator/core/src/bin/gpu_vsm_mau.rs](../src/bin/gpu_vsm_mau.rs) は VSM をパースし、f32 MAU 行のオペランドから `MauLine` を組み立てる。
CPU 側は `Sim` で同じプログラムを実行し、4 本のメモリを比較する。

対応しているオペランド:

- `$m`/`$n`/`$r`/`$s` の直接メモリ参照。
- `wl = 1`（`$m0v` など）と `wl = 2`（`$lm0v` など）。
- FMA、MUL、ADD、PASSA。
- T 間接、base レジスタ、`j`、`neg`/`ext`/`rnd`、マスク、forwarding はまだ不可。

```sh
cd simulator/core
cargo run --release --bin gpu_vsm_mau -- 1000
```

結果:

- 1,000 行で mismatch 0。
- CPU 2.79 秒、GPU 17.4 ms。

### mauf forwarding

MAU 行の後で各 PE の `mauf` を更新し、`$mauf` をソースに取れるようにした。
`gpu_vsm_mau` の生成プログラムには `fvadd $rNv $mauf $nNv` も含まれる。

- 1,000 行（forward を含む）で mismatch 0。
- CPU 1.28 秒、GPU 26.6 ms。

`aluf`、`lbf`、`mreadf` はまだ未対応。

### アクセス長と neg

オペランドごとに `wl = 1/2/4` を持てるようにした。
同じ行でも `$llm0v`（4 ワード）と `$lr0v`（2 ワード）を混在できる。
f32 のレーンは 2 本で、ソースの `wl` が 1 なら 2 本目は 0 として読む。
`wl = 4` のデスティネーションは 3、4 ワード目に 0 を書く。
`-$r0v` のような neg も、f32 の符号ビット反転として扱う。

`gpu_coverage` で実プログラムの MAU 行のうち何割を今のカーネルが扱えるか数えられる。

```sh
cd simulator/core
cargo run --release --bin gpu_coverage -- benchmarks/mnist_train_step.vsm
```

現状:

- MAU 式 724 個のうち 292 個が対応。
- PE 行 2,635 のうち、対応 MAU だけで構成される行は 292。
- 残りは `aluf`/`lbf`/`mreadf` の forward が 255、wl=4 が 203、neg が 160（重複あり）。

## ALU Passa と aluf

`fpassa` を ALU カーネルで実行し、`aluf` を VRAM に保持する。
MAU 行は `$aluf` をソースに取れる。

`gpu_vsm_alu` は `fpassa` と `$aluf` を使う MAU 行を交互に並べて比較する。

```sh
cd simulator/core
cargo run --release --bin gpu_vsm_alu -- 1000
```

- 1,000 行で mismatch 0。
- CPU 0.60 秒、GPU 15.5 ms。

`gpu_coverage` の現状:

- MAU 式 724 個のうち 435 個が対応（`aluf` の分が増えた）。
- ALU 式 924 個のうち `fpassa` の 256 個が対応。
- すべての式が対応する行は 256。

次は `ixor` と OMR（マスクレジスタ）への書き込み、およびマスク付き MAU 書き込み。

## ALU Xor と OMR

`ixor` を ALU カーネルに追加し、デスティネーションとして OMR（マスクレジスタ）を扱えるようにした。
OMR は PE ごとに 16 エントリを VRAM に持ち、`ixor` のフラグ nibble をサイクルごとに書く。

`gpu_vsm_alu` は `fpassa`、`ixor ... $omr1`、`$aluf` を使う MAU 行を混ぜて実行し、4 本のメモリと OMR を比較する。

- 1,000 行で mismatch 0。
- CPU 0.64 秒、GPU 21.4 ms。
- ALU 式 924 個のうち 512 個（`fpassa` と `ixor`）が対応。
- すべての式が対応する行は 512。

次は OMR を使ったマスク付きの MAU 書き込み。

## マスク付き MAU

`mask` ディレクティブとオペランドマスクを解決し、MAU の書き込みに適用する。
マスクの種類は「なし」「OMR エントリ」「固定パターン」で、`ll` のときは 1 ワード 1 ビット、
そうでないときは下位 16 bit 単位でマージする。

`gpu_vsm_mask` は `ixor $omr1`、`maskn 1`、マスク付き `fvadd`、`mask 0` を並べて実行し、
4 本のメモリと OMR を比較する。

```sh
cd simulator/core
cargo run --release --bin gpu_vsm_mask -- 500
```

- 500 ラウンド（2,500 行）で mismatch 0。
- CPU 2.04 秒、GPU 38 ms。

## ALU Max と Rsqrt

`fmax` と `frsqrt` を ALU カーネルに追加した。
`fmax` は f32 の符号付き絶対値キーで比較し、`frsqrt` は CPU と同じ `MANT5` テーブルを使う。
どちらもデスティネーションなし（`$nowrite`）を受け付け、`aluf` を更新する。

`gpu_vsm_alu` に両方を混ぜて 2,000 行を実行し、mismatch 0。
CPU 1.35 秒、GPU 41 ms。

ALU 式 924 個のうち 672 個（`fpassa`、`ixor`、`fmax`、`frsqrt`）が対応。
すべての式が対応する行は 657。

## gbfn と block-float

`gbfn` は MAB 内の 4 PE × 2 レーンの 8 値を 1 ブロックとして block-float に変換し、`aluf` を更新する。
カーネルは 1 スレッドで 1 MAB・1 サイクルを担当し、CPU と同じ `block_float` の丸めを使う。

`gpu_vsm_alu` に `gbfn $lmNv $nowrite` を混ぜて 3,000 行を実行し、mismatch 0。
CPU 3.04 秒、GPU 56.5 ms。

ALU 式 924 個のうち 752 個（`fpassa`、`ixor`、`fmax`、`frsqrt`、`gbfn`）が対応。
すべての式が対応する行は 729。

## msr、zero、imm

- `msr` は MAB 内の次の PE のバスを読み、`[v0, v1, 0, 0]` を出力して `aluf` を更新する。
- `zero` は全ワード 0 のバスを作る。
- `imm` は即値バスを作る。`u` のときは `[v, 0, v, 0]`、そうでなければ 4 ワードすべて `v`。
- デスティネーションはメモリまたは `$nowrite`。T レジスタへの書き込みはまだ未対応。

`gpu_vsm_alu` に 3 つを混ぜて 3,000 行を実行し、mismatch 0。
CPU 5.30 秒、GPU 59.2 ms。

ALU 式 985 個（zero/imm を含む）のうち 892 個が対応。
すべての式が対応する行は 868。

## T レジスタ

PE ごとに T の 16 ワードを VRAM に持つ。
ALU は T をソースとして読め、`imm`/`zero`/`fpassa` などは T に書ける。
`gpu_vsm_alu` は `imm ... $t`、`fpassa $t $rNv`、`zero $t` を混ぜ、
T の全ワードも比較する。

3,000 行で mismatch 0。CPU 6.07 秒、GPU 104 ms。

ALU 式 985 個のうち 909 個、MAU 式 724 個のうち 478 個が対応。
すべての式が対応する行は 885。

## L1BM の読み出し

L1BM を 64 L1B × 8,192 ロングワード（4 MB）で VRAM に持つ。
`l1bmd` の Distrib と `l1bmm` の Mbcast をカーネル化し、PE のメモリへ書く。

`gpu_vsm_l1` はランダムな L1BM をアップロードし、`l1bmd` と `l1bmm` を交互に実行して
PE メモリを比較する。

- 500 行で mismatch 0。
- CPU 1.41 秒、GPU 7.9 ms。

L1 式 292 個のうち 148 個（読み出しのみ）が対応。
すべての式が対応する行は 1,033。

L1BM への書き込み（`l1bmm@`）、L2BM、行列、MV はまだ未対応。

## L1BM への書き込み

`l1bmm@mab` の Mwrite をカーネル化し、指定 MAB の 4 PE がサイクルごとに 2 ロングワードを
L1BM へ書く。`l1bmp` の Pbcast 読み出しも追加した。

`gpu_vsm_l1` は書き込みと読み出しを混ぜ、L1BM と PE メモリの両方を比較する。

- 500 行で mismatch 0。
- CPU 1.06 秒、GPU 5.5 ms。
- L1 式 292 個のうち 264 個が対応。
- すべての式が対応する行は 1,149。

L2BM、行列、MV、および L1BM の turnaround レジスタはまだ未対応。

## L2BM の転送

L2BM を 8 L2B × 32,768 ロングワード（8 MB）で VRAM に持つ。
次の 3 種類をカーネル化した。

- `l2bmd` の Distrib（L2BM → L1BM）
- `l2bmb` の Bcast（L2BM → L1BM）
- `l2bm@l1b` の FromL1b（L1BM → L2BM）

`gpu_vsm_l2` は 3 種類を混ぜ、L1BM と L2BM の両方を比較する。

- 500 行で mismatch 0。
- CPU 11.7 ms、GPU 3.0 ms（データ移動が中心なので差は小さい）。
- L2 式 493 個のうち 377 個が対応。
- すべての式が対応する行は 1,526（PE 行 2,635 中、約 58%）。

L2BM の reduction、内部マルチキャスト、行列はまだ未対応。

## L2BM の縮約と内部マルチキャスト

RRN の縮約をカーネル化し、`l2bmr<rrn>`（Reduce）、`l2bmr2<rrn>`（Reduce2）、
`l2bmi@<l1bset>`（Imcast）を実行できるようにした。

- `l2bmr` は L1B 集合で選んだ 8 L1B（集合の外は単位元）の 16 長語をサイクルごとに縮約し、L2BM へ書く。
- `l2bmr2` は隣り合う 2 L1B を 1 組として 4 組を縮約する。
- `l2bmi` は `immode` が同じ L1B グループ内で、集合に含まれる L1B から 16 長語をコピーする
  （自分自身へのコピーは CPU と同じく書かない）。

対応する RRN は 24 種類すべて:
`dfadd`/`ffadd`/`hfadd`、`dmax`/`fmax`/`hmax`、`dmin`/`fmin`/`hmin`、
`liadd`/`iiadd`/`siadd`、`lband`/`iband`/`sband`、`land`/`iand`/`sand`、
`lbor`/`ibor`/`sbor`、`lor`/`ior`/`sor`。

浮動小数点加算は CPU の `rrn::fadd` と同じく、最大指数に仮数を RNE で丸めながら桁合わせし、
符号付きで厳密に加算してから一度だけ丸める。
`gpu_vsm_l2red` は `mnist_train_step.vsm` に出てくる `l2bmrffadd` と同じ形の行に、
L1B 部分集合、`l2bmr2`、`l2bmi`、全 RRN を混ぜて実行し、L1BM と L2BM の全ワードを比較する。

```sh
cd simulator/core
cargo run --release --bin gpu_vsm_l2red -- 512
```

結果:

- 512 行（l2bmr 258、l2bmr2 76、l2bmi 178）で mismatch 0。
  l2bmr と l2bmr2 はそれぞれ 24/24 の RRN を実行し、l2bmr は全 RRN を全 L1B 集合と部分集合の両方で実行。
- CPU 70 ms、GPU 4.7 ms。
- 4,096 行でも mismatch 0（CPU 512 ms、GPU 36 ms）。
- 指数を狭い範囲にそろえた half/single/double の追加ストレス（各 2,048 行）でも mismatch 0。

`gpu_coverage` の現状:

- L2 式 493 個のうち 387 個が対応（`mnist_train_step.vsm` の L2 縮約 10 個を含む）。
- すべての式が対応する行は 1,536（PE 行 2,635 中、約 58%）。

`l2bmb2`（Bcast2）と、L1B 集合を指定した `l2bmd` の Distrib はまだ未対応。

## MV（PDM/DRAM）

PDM と DRAM をデバイスに置き、MV を 1 文 1 カーネル（`mv_line`）で実行する。

- PDM は 4 グループ × 524,288 ロングワード（16 MB）をそのまま持つ。
- DRAM の CPU 側の全容量は 4 × 512 Mi ロングワード = 128 GiB なので、デバイスには
  グループあたり `dram_longs` ロングワードだけを持つ。`allocate_state_with_mv` で確保し、
  範囲外を触る文は `run_mv_line` が拒否する。必要な容量は `MvLine::dram_longs_needed`
  で見積もれる（実際のアクセスは `addr + size` 未満に収まる）。
- L2BM は既存の 8 × 32,768 ロングワードのバッファをそのまま使う。

対応しているデータフロー:

- `mvp`: 単一グループ間、およびグループを省略した 4 グループ並列。
- `mvb`: PDM → 全 L2BM、DRAM → 全 L2BM。
- `mvb2`: DRAM → 各グループの両 L2BM。
- `mvb4`: DRAM → 全 L2BM（グループ分配）。
- `mvd`: PDM ↔ L2BM、PDM ↔ DRAM。
- `mvr<op>`、`mvr2<op>`、`mvr4<op>`: 8/2/4 値の reduction。
  RRN は fadd（half/single/double）と iadd、band、and、bor、or、max、min。
  fadd は CPU と同じ 2 段階の丸めを行う。
- `mvnop`。
- 間接 DRAM アクセス（`$di...`、`nd`、送受信両方の間接）と DAR 連携。
  DAR の実装は後述する。

`mvp` のコピー元とコピー先が同じメモリレベル・同じグループにある場合、CPU は
全読み出しの後に全書き込みを行う。GPU ではソースをスクラッチに落としてから書く
2 パス実行にし、重なった範囲でもコピーとして一致させる。スクラッチの大きさは
`allocate_state_with_mv` の第 2 引数で指定する。

`gpu_vsm_mv` は PDM/DRAM/L1BM/L2BM をランダム値で埋め、CPU の `Sim` と GPU で
同じ MV 文を実行して 4 つのメモリを比較する。合成文（`--seed` で再現可能）と、
実プログラムから MV 文だけを抽出するモードがある。

```sh
cd simulator/core
cargo run --release --bin gpu_vsm_mv -- 400
cargo run --release --bin gpu_vsm_mv -- --program benchmarks/mnist_train_step.vsm
```

`mnist_train_step.vsm` の MV 168 文をすべて実行した結果:

- 168 文すべて対応、mismatch 0（PDM/DRAM/L1BM/L2BM）。
- CPU 約 19 ms、GPU 1〜2 ms（ランダム初期状態の転送は含まない）。
- 合成 400 文も複数の seed で mismatch 0。`mvp` の重なり、PDM/L2BM の
  アドレス折り返し、half/double の fadd、整数 RRN を含む。

## 行列レジスタ（gmwrite / gmread / gmmul）

行列レジスタを 1,024 MAB × 2 面（x/y）× 16 物理行 × 8 ワードの u32（1 MiB）で VRAM に保持する。
`GpuState` はこのバッファと、行列読み出しの forwarding である `mreadf` も持つ。

追加したカーネル:

- `mat_write_line`: `fmwrite`/`gmwrite`。1 スレッドが 1 MAB・1 サイクルを担当し、4 PE の 2 語ずつから物理行 8 語を作る。F/G は同じ配置で、論理行 i は物理行 2i に対応する。
- `mat_read_line`: `fmread`/`gmread`。1 スレッド 1 PE。論理行 2p と 2p+1 の要素を 2 レーンとして PE メモリへ書き、`mreadf` も更新する。`$nowrite` は `mreadf` だけを更新する。
- `mat_mau_line`: `fmfma`/`fmmul`/`fmadd`/`fmpassa` と G 版（`gmfma`、`gmmul` など）。1 スレッド 1 MAB が 4 サイクル分の x/y を先に読み、8 行の block-float 内積 + y を 1 回だけ丸める。CPU の `float::bf_dot` と `float::mat_fma` を CUDA に移植した。`mauf` も更新する。

対応範囲:

- F/G は 32 bit 要素なので同じ物理行レイアウトを使う。F は列 0,2,4,6 の 4 項、G は 8 項（pseudo-single、下位 5 bit を捨てる）の内積になる。
- ソースは LM0/LM1/GRF0/GRF1、`$aluf`/`$mauf`、neg、`wl = 1/2/4`。デスティネーションは PE メモリと `$nowrite`。
- D/H 精度、マスク付きの行列読み出し・MAU 書き込み、`ext`/`rnd`、T をソースにする行列演算はまだ未対応。
- CPU は不正な block-float 入力を書き込み時にエラーにするが、GPU 側はエラーにせずビットを書く。テストは正しい block-float 入力だけを使う。

`gpu_vsm_matrix` は gmwrite/gmread/gmmul と f32 版、`fpassa` による `aluf` 生成、`$nowrite` 読み出しを混ぜ、
行列レジスタと 4 本の PE メモリを比較する。

```sh
cd simulator/core
cargo run --release --bin gpu_vsm_matrix -- 100
```

結果:

- 1,300 行で mismatch 0。
- CPU 約 5 秒、GPU 約 55〜75 ms。
- 6,500 行でも mismatch 0（CPU 約 30 秒、GPU 約 290 ms）。
- `gpu_coverage` の matrix 式は 216 個のうち 184 個が対応（書き込み 96/112、読み出し 40/56、MAU 48/48）。
  残り 32 個は double 精度の `dmwrite`/`dmread`。

## 現状（GPU 全体実行）

`gpu_run_program` が `benchmarks/mnist_train_step.vsm` を GPU だけで実行する。

```sh
cd simulator/core
cargo run --release --bin gpu_run_program -- benchmarks/mnist_train_step.vsm
```

結果:

- 2,635 PE 行、168 MV 文を実行し、mismatch 0。
- CPU 1.74 秒、GPU 36 ms。
- 比較対象は LM0/LM1/GRF0/GRF1、行列レジスタ、OMR、L1BM、L2BM、PDM、DRAM。

対応済み:

- ALU/MAU、マスク、`mauf`/`aluf`/`mreadf`、T。
- L1BM の読み書き・Gather・reduction。
- L2BM の全転送・reduction・内部マルチキャスト。
- 行列の F/G/D（write/read/matrix MAU）。
- MV の全 168 文。

制約:

- デバイスの DRAM はプログラムが必要とする 264,064 ロングワード/グループだけを持つ。
  CPU の全 128 GiB は載せない。範囲外は拒否する。
- マスク付きの行列読み出し・MAU 書き込み、不正 block-float 入力のエラー検出は未対応。
- forwarding 無効時のエラー（`IALU is disabled` など）は再現しない。
- カーネルは NVRTC + CUDA Driver API で実行時にコンパイルする。

## 全命令への拡張

SDM 3.6 の全 PE 命令式への拡張を開始した。現状と不足は
[gpu-instruction-coverage.md](gpu-instruction-coverage.md) にまとめている。
直近では ALU の Min、Sub、Inc、Dec、Not、Lnot、And、Or を追加した。

## ALU 全命令と block float

ALU カーネル `alu_line` と block-float カーネル `bfn_line` は、Rust 側で組み立てた
`AluDesc`（全フィールド `u32`、`repr(C)`）を値渡しで受け取る。
1 スレッドが 1 MAB（4 PE）の 4 サイクルを担当し、全入力を読んでから全出力を書くので、
`msl`/`msr` の隣接 PE 読み出しや、ソースとデスティネーションが同じメモリを指す場合も
CPU の「読んでから書く」順序と一致する。

対応範囲:

- ALU 全 opcode: `msl`/`msr`、`passa`、`inc`/`dec`、`not`/`lnot`、`rsqrt`、`floor`、
  `ftoi`、`max`/`min`、`packbit`、`and`/`or`/`xor`、`add`/`sub`、`lsl`/`lsr`/`bsl`/`bsr`、
  `relu`/`relu0..3`、`lrelud`/`lreluo`/`ilrelud`、`zero`、`imm`/`immu`。
- 精度 `d/f/h/l/i/s`（`g` は `bfn` のみ）。16/32/64 bit のレーン幅で同じカーネルを使う。
- 符号なしオプション（`inc/dec/add/sub/lsr/ftoi/max/min`）と、そのマスクフラグ。
- ALU 入力の `r`（単精度→半精度丸め）と `e`（CPU と同じく no-op）。
- zero-flush マスク（固定パターン・OMR エントリ・`ll`）、単一行書き込みマスク、
  `mask` ディレクティブ。
- 1 命令式あたり最大 8 個の出力（PE メモリ、T、OMR、`$nowrite`）。
- `bfn`/`bfe` は `d/f/g/h` と `hbfn/<n>`/`hbfe/<n>`（n=6..9）。
  拡張表現を含む `float::block_float` を CUDA に移植した。

検証は `gpu_alu_conformance` が行う。ALU の全 opcode・精度・unsigned・`r`/`e`・
zero-flush・複数出力について 142 config / 524 PE 行を生成し、CPU の `Sim` と比較する。
各行の `aluf`・OMR・T を比較し、最後に LM0/LM1/GRF0/GRF1 の全ワードを比較する。

```sh
cd simulator/core
cargo run --release --bin gpu_alu_conformance
```

出力例:

```
142 configs, 34 opcodes, 524 PE lines, ...
PASS: aluf, OMR, T and all four memories match
```


## BAR、T 間接、`j`、DAR、noforward/wait

オペランドアドレスは SDM 3.6.1.6 の

```
BAR + (T[C] if t-indirect else 0) + ADDR + ADRI*C + (WL if j and PE <= madpe else 0)
```

を CPU と同じく各サイクルで計算し、アクセス語長にアラインする。GPU は BAR
（`$mb`/`$nb`、PE ごとに 32 bit）と T をデバイスに持ち、ALU・MAU・L1BM・行列の
全カーネルが同じ `pe_word_addr` ヘルパを使う。BAR への書き込みは ALU のほか、
MAU・L1BM→PE 転送・行列読み出しの出力先としても受け付ける（`$mb`/`$nb`、下位 12 bit）。
`noforward` のステップでは `aluf`、`mauf`、`mreadf`、`$lbi` の更新を各カーネルの
フラグで抑止する。行列読み出しのないステップも MAUC 欄が表す読み出し（列 0、面と精度は
語の命令から決まる。`machine::implied_mread_source`）で `mreadf` を書くので、GPU は
その読み出しを `mat_read_line`（出力先 `$nowrite`）として発行する。

`wait` は SDM 3.6.13 のとおりタグと同時発行を検証する。MV はこのバックエンドでも
発行時に完了する（CPU `Sim` と公式エミュレータと同じ）ので、`wait` の結果は
プログラムの文面だけで決まり、`lower_program` が `run::DtDone` で解く。`wait` は
そのタグの完了済みで未消費の MV を1本消費する。1本もなければプログラムはそこで止まり、
その語と以降の PE 命令・MV 命令は発行しない（以降の `wait` も見ない）。2本以上あれば
エミュレータと同じくエラー（`PE waits for double asserted DT done flag`）にする。

DAR はグループごとに 1,024 エントリ、DARBUF は 512 アドレス語。`l2bmdars` は
L2BM の 64 長語/サイクルを 128 アドレス語（MSB が偶数番地）に分けて DARBUF へ書き、
DAR 書き込み開始アドレスを設定して DARBUF 読み出しアドレスを 0 にする。
`l2bmdarw` は 4 サイクルで 4 エントリを DARBUF から DAR へ移す。
MV の `$di` は 16 長語ごとに DAR を引き、`nd` で同じエントリを連続使用する。
間接アドレスがデバイス DRAM の範囲外になった場合はカーネルが `mv_errors` を
インクリメントし、ドライバが 0 でない場合に実行を失敗させる。

## メモリパスの適合テスト（gpu_mem_conformance）

`gpu_mem_conformance` は次の section を生成し、同じ初期状態から CPU `Sim` と GPU で
実行して全メモリを比較する。1 つでも不一致があれば終了コード 1。

- L2BM transfers: `l2bmb`/`l2bmb2`/`l2bmd`/`l2bm@`/`l2bmd` (gather) を全 L1B 集合で。
- L2BM reductions: 全 24 RRN の `l2bmr`/`l2bmr2`、全 L1B 集合、`l2bmi` の immode 0..6。
- L2BM DAR: `l2bmdars` の l2b 0/1・境界アドレス・DAR 開始位置、`l2bmdarw` の連続実行。
- MV basic modes: SDM 3.5.8.1–3.5.8.25 の全モード、並列形、重なり `mvp`、タグ・優先度。
- MV reductions: 全 24 RRN の `mvr`/`mvr2`/`mvr4`。
- MV DRAM indirect: 送信・受信・両方の `$di`、`nd` の有無、mvb/mvb2/mvb4/mvd/mvr 系。
- operand addressing: BAR/T 間接/`j` を ALU・MAU・L1BM・行列で、固定値 6 種、
  BAR 出力、T、OMR マスク。
- noforward and wait: `aluf`/`mauf`/`mreadf`/`$lbi` の更新抑止、複数命令式、wait（MV の
  消費と、完了済みの MV がない `wait` での停止）。

比較対象は LM0/LM1/GRF0/GRF1、T、OMR、`aluf`/`mauf`/`mreadf`、行列、L1BM、L2BM、
`$lbi`、BAR、PDM、DRAM、DAR、DARBUF、DAR アドレス。

```sh
cd simulator/core
cargo run --release --bin gpu_mem_conformance
```

出力例（697 case）:

```
GPU memory conformance: 8 sections, DRAM 262144 long words/group

PASS L2BM transfers                       90 cases
PASS L2BM reductions                     182 cases
PASS L2BM DAR (l2bmdars/l2bmdarw)        163 cases
PASS MV basic modes                       25 cases
PASS MV reductions                       122 cases
PASS MV DRAM indirect (DAR)               45 cases
PASS operand addressing                   54 cases
PASS noforward and wait                   16 cases

697 cases, 0 mismatching values
PASS: every memory, BAR, DAR, mask and forwarding register matches
```

`gpu_run_program` も最終状態として BAR、`$lbi`、DAR、DARBUF、`aluf`/`mauf`/`mreadf`
まで比較する。`mnist_train_step` は 2,635 PE 行・168 MV 文で 0 mismatch。

## CUDA Graph による一括起動

`gpu_run_program` に `--replay N` を追加した。プログラム全体を CUDA Graph として
キャプチャし、1 回の `cuGraphLaunch` で全命令を再実行する。

- `mnist_train_step` 1 回: 通常 約 0.30 秒、Graph リプレイ 約 0.09〜0.10 秒。
- 234 回（MNIST 1 epoch 相当）: 21.5 秒（1 回 91.8 ms）。
- CPU は 1 step 約 2.2 秒なので、1 epoch 約 8.6 分。

内訳はカーネル本体の実行が支配的で、Graph でホスト側の起動オーバーヘッドを
ほぼ除去しても 1 割程度の短縮にとどまる。さらなる高速化には、複数命令を
1 カーネルに融合するか、デバイス側で命令列を解釈する常駐カーネルが必要。

## 検証の一本化（2026-10-20）

計測中に、conformance の失敗の大半が**カーネルの論理ではなくドライバ層**だったことが分かった。
WSL2 の `/dev/dxg` では `cuStreamSynchronize` が成功を返しても、そのストリームに積んだ
カーネルがまだデバイスに届いていないことがある。アップロード直後の最初のカーネルが
そのまま失われ、状態がシードのまま残っていた。

対策として `Gpu::sync` は `cuCtxSynchronize` を呼び、**各 step の起動後**に同期する
（元の Python 試作 `check_vfma.py` と同じ）。1 step あたり約 72 µs。
コピー直前だけの同期では L1 の 3 ケースが再現したため、step ごとの同期が必須。

同期を入れた後、次の 3 件は**CPU 側のセマンティクス**の誤りだったと判明した。
いずれも公式エミュレータを基準に修正し、カーネルも同じ規則に揃えた。

- `hvadd`/`hvfma` は加数 `c` を積の格子に合わせない。half は部分積を全精度で保持する
  （SDM 4.3）。single/double だけが `mul_full_bits` を持つ。（後に、half にも部分積の格子より
  細かい加算器の格子 K = 28 があると分かった。下の「公式エミュレータとの差異修正（2026-12-01）」。）
- `lrelud`/`lreluo`/`ilrelud` は x が条件、y が値。x が非負なら y をそのまま通す
  （SDM 3.6.12.18）。
- L1BM の turnaround レジスタ `$lbi` は 1 サイクルあたり **2 本の 64 長語プレーン**
  （MSB 0..63、LSB 64..127）。1 長語転送は MSB プレーンだけを書き、2 長語転送と
  T へ書く読み出しは両方を使う（SDM 3.6.8.2）。
- BAR への書き込み（`$mb`/`$nb`）は、1 語アクセスなら `bus[0]`、長語アクセスなら
  `bus[1]` の下位 12 bit を取る。

### 回帰ガード

同じ種類のずれを二度見逃さないため、公式エミュレータとの比較をテストにした。

```sh
cd simulator/core
./scripts/check-conformance.sh          # CPU と公式の全問題比較 + cargo test
./scripts/check-conformance.sh --gpu    # 上の 4 ハーネスと gpu_run_program も
```

- `tests/problem_conformance.rs` は全問題と全 challenge 解を `difftest_prog` で回し、
  1 つでも食い違えば失敗する。代表 6 問は通常の `cargo test` で走り、
  全体は `--ignored` で明示的に回す（1 ケースごとにエミュレータを起動するため）。
- `scripts/check-conformance.sh` はビルド、`cargo test`、全問題比較、`--gpu` で
  4 ハーネスと `gpu_run_program` をまとめて実行する。worktree に `judge/` が無い場合は
  共有のエミュレータを `MNCORE_EMU_DIR` で指し、黙ってスキップしない。

現状（2026-10-20）:

| 項目 | 結果 |
| --- | --- |
| `gpu_alu_conformance` | 142 設定 / 524 行 0 mismatch |
| `gpu_l1_conformance` | 1,329 ケース × 3 seed 0 mismatch |
| `gpu_mau_conformance` | 133 設定 / 7,640 行 0 mismatch |
| `gpu_mem_conformance` | 697 ケース 0 mismatch |
| `gpu_run_program mnist_train_step` | 1,572 PE 行 0 mismatch |
| `problem_conformance`（全 73 問題・全解） | 0 mismatch |
| `cargo test --release` | 28 件通過 |

`gpu_run_program` の GPU 時間は per-step 同期の分だけ増える（1,572 行で約 0.3 秒、
同期なしは約 0.08 秒）。正しさを優先して同期を残している。

## 1 起動での全体実行（インタプリタと JIT、2026-11-25）

1 行 1 カーネルの実行は、WSL 上でカーネル 1 ノードあたり約 7 µs の起動コストが
2,000 ノードぶん積み上がっていた。全体実行を 1 回の協調起動にまとめた。

- `gpu::lower_program` が VSM を `GpuOp` 列に下ろす（`gpu_run_program`/`gpu_train` の
  ステップ順序・フォワーディング規則をライブラリへ移した）。
- 1 ブロック = 1 L1B（64 PE）。PE・L1B ローカルな命令は所有ブロックだけが実行するので
  命令間は `__syncthreads` で足りる。L2BM・PDM・DRAM・DAR と他 L1B の L1BM について
  ブロックごとの読み書きを追跡し、ブロックをまたぐ依存がある命令の前だけ grid barrier を
  入れる（`program.rs` の `Hazards`）。
- `--engine program`: 命令列を解釈する常駐カーネル `run_program`。
- `--engine jit`（既定にしていない）: 命令列を CUDA に生成して NVRTC でコンパイルする。
  アドレス・即値以外が同じ命令（形）は 1 関数を共有し、アドレスは実行時に渡すので、
  ディスクリプタのフィールドは定数として畳み込まれ、レジスタに載る。CUBIN は
  `target/gpu-jit-cache` にキャッシュする（初回コンパイルは数分）。
- PE メモリと 16 語の PE レジスタは `[word][pe]` レイアウトでデバイスに置く
  （warp の 32 PE が連続アクセスになる）。転置はアップロード・ダウンロード時に GPU で行う。
- ALU/MAU は (PE, サイクル) ごとに 1 スレッド。サイクル間で読み書きが重ならないと
  ホストが示せる命令はステージングなしで各スレッドが直接書く。
- 単精度 MAU は「下位部分積を落とした積 + 格子に揃えた c」の正確な和を double の
  TwoSum で作り、タイだけ誤差の符号で丸める高速経路を持つ（非正規化・inf は 128 bit 経路）。
  `gpu_vfma` がタイの起きやすい入力を含めて CPU と全ビット比較する。
- 行列読み出しのないステップの `mreadf` の読み出しは、次に `$mreadf` を読むステップの直前か、
  プログラムの最後にだけ発行する（それ以外では観測されない）。

`mnist_train_step.vsm`（1,395 words）の 1 run（`--replay 1000`、RTX 3060）:

| 方式 | ms/run | M words/s |
| --- | ---: | ---: |
| 1 行 1 カーネル + CUDA Graph（従来） | 28.8 | 0.048 |
| インタプリタ | 約 9 | 0.15 |
| JIT | 2.9 | 0.48 |

`GPU_PROFILE=1` で命令種別ごとのブロック中央値サイクルを出す。残りは、作業集合が
L2（3 MB）を超えることによる DRAM 往復が命令ごとに入ること、224 回の grid barrier での
待ち、bfn・l1 系・MAU の依存したメモリアクセスの連鎖。

JIT は定数畳み込みで C++ の未定義動作（例: `1u << 32`）が実行時と違う値になる。
`mat_pack_row` のマスクがこれで壊れていたので修正した。

## 実行タイムラインの可視化

JIT 実行を 1 ブロック分、命令ごとに記録してガントチャートにする。

```sh
cd simulator/core
GPU_TIMELINE=/tmp/timeline.json ./target/release/gpu_run_program \
    benchmarks/mnist_train_step.vsm --engine jit
python3 scripts/gpu_timeline_chart.py /tmp/timeline.json docs/gpu-timeline.html
```

300 回の空回しでクロックを上げてから 8 回記録し、全ブロックのうち所要時間が中央値の
ブロックを、その時間が最短だった回で採る。各命令の開始、grid barrier 通過、次の命令の
開始を SM クロックで記録し、`%globaltimer` で測ったクロックで µs に換算する。
[gpu-timeline.html](gpu-timeline.html) は `mnist_train_step` の結果（1 回 2,156 µs）。
grid barrier 待ち 21%、PE→L1BM 19%、MAU 15%、行列 MAU 13% が大きい。

## SDK 0.9 との差異修正の反映（2026-11-25）

CPU シミュレータ側の 2 つの修正を GPU カーネルにも入れた。

- 半精度の行列積（`bf_dot_dev`）: 拡張表現の因子を含む積を、測定した丸め表
  （`float::HMUL_EXT_ROUND`、デバイス変数 `hm_ext_round` にモジュール読み込み時に転送）で
  加算前に丸め、y は拡張表現でない積の格子より 10 ビット細かい格子に揃える。
- 同じステップでマスクレジスタを書く命令があるとき、L1BM→PE 転送を先に実行し、ステップ前の
  マスクで書く（`order_step`）。

`gpu_run_program` は VSM 中の DRAM レコード（`r <group> <addr> ...`）を初期値として読む。
MLSDK 0.9 の 5 ワークロード（`simulator/core/experiments/mlsdk-diff`、ランダムな DRAM 入力）を
`lines`/`program`/`jit` の 3 方式で実行し、CPU シミュレータと全状態が一致した。

## 公式エミュレータとの差異修正（2026-12-01）

mncore-fpga の docs/divergences.md の項目 3〜7、14、15 を CPU シミュレータで直し、カーネルも同じ規則にした。

- ALU の `r`（`round_bus_dev`）: 欄ごとの丸め `round_single_to_half_dev`（`float::round_single_to_half`）。
  `r` を半語以外の精度で使う行は、lowering が CPU と同じ実行時エラーで拒否する。
- MAU のベクトル積和（`mau_adder_align`）: 積を捨てる規則（c の最上位が積の指数 + T 以上）と、half の
  加算器の格子（K = 28）。単精度の高速路は、積を捨てる場合を厳密な経路に回す。拡張（`e`）した入力は演算の
  形式に直してから掛ける。`fv*r` のフラグは半精度 1 個に 1 ビット。
- L1BM の縮約: 拡張（`extend_half_long`）は欄を移すだけで仮数を残す。`fmaxr` / `fminr` は選んだ単精度を
  `r` の規則で丸める。

`gpu_alu_conformance` は `r` を `s` / `h` の命令にだけ付けるようにした（ほかの精度では公式エミュレータが止まる）。

`gpu_run_program` は `d set` の行を初期状態として読む（CPU モデルで適用した PE メモリと L1BM を GPU に
転送する）。`tests/float_reference` の 12 本は `program` エンジンで CPU シミュレータと全状態が一致した。

## mncore-fpga で見つかった差異の反映（2026-12-01）

CPU シミュレータの PE メモリと行列の修正（`tests/pemem_reference.rs`、
`tests/matrix_reference.rs`）を GPU にも入れた。

- 長語マスクで全フラグ 0 のサイクルの T への書き込みは何も書かない。`$mb`/`$lmb` へのマスク付き
  書き込みは 12 ビットを含む半語のフラグだけで決まる（`alu_write_dst`、`write_pe_bus`）。
- ステップ内で書いたマスクレジスタは次のステップから使う。式の中では `$omr` の出力先を最後に
  書き、ステップの中ではマスクレジスタを使う式を、マスクレジスタを書く式より先に実行する
  （`omr_destinations_last`、`order_step`）。
- 行列読み出しのないステップの `mreadf`（上記。`noforward` のステップの後も forwarding
  レジスタを読める）、行列積の積を捨てる規則（h 30、d 57。`bf_dot_dev`）、f / g の行列積の
  `r`（半精度に丸める）、`?mwrite` の `e` でのゼロの符号、h の 2 行書き込みの行の偶数化。
  `gpu_mem_conformance` と `gpu_train` も行列読み出しのないステップで同じ読み出しを行う。

1 語の中の L1BM の読み書きは、公式エミュレータと CPU シミュレータでは次のとおりになる
（`tests/l1bm_write_order_reference.rs`）。

- 語のどの部分も、L1BM を語の前の状態で読む。
- PE → L1BM と L2BM → L1BM（Bcast / Bcast2 / Distrib / Imcast）が両方 L1BM に書くときは、サイクルごとに
  PE 側、L2BM 側の順に書く。

GPU は 1 語の式を 1 つずつ順に実行し、1 つの操作は 4 サイクルをまとめて実行する。そこで `order_step` は
L1BM を読む式（L1BM → PE、FromL1b、Gather、Reduce、Reduce2）を、L1BM に書く式より先に置く。両方が L1BM に
書く語では、`interleave_l1bm_writes` が 2 つの操作を、1 サイクルだけを実行する操作（`L1WriteLine` /
`L2Line` / `L2RedLine` の `cycles`）8 個に置き換える。順序は書き込みの規則と、Imcast が読む範囲を PE 側が
先に書かないことから決める（範囲は lowering で決まる。満たせない語は拒否する）。lowering を使わずに式を
1 つずつ実行する `gpu_mem_conformance` と `gpu_train` も、`order_word` と `interleave_l1bm_writes` で
同じ順にする。

`gpu_run_program` は `d set` で与えた T と L2BM も初期状態として GPU に転送する。

L1BM から PE への転送がない PE 語も `$lbf` を更新する（mncore-fpga の差異一覧のエントリ 18、
`tests/lbf_reference.rs`）。PE から L1BM への転送がある語では 0、それ以外の語では `l1bmp $lb0` と同じ値を
語の前の L1BM から読む。nop、MV、noforward の語では変わらない。lowering は前者には `ClearLbf`
（インタプリタと JIT の kind 12）を、後者には `l1bmp $lb0 $nowrite` の `L1Read` を作る。ただしすぐには
置かず、後の語が `$lbf` を読むとき、または noforward の語が L1BM / L2BM の操作を持つとき、その語の先頭
（またはプログラムの最後）に置く。noforward でない PE 語はどれも全 PE の `$lbf` を置き換えるので、その前に
そうした語が来たら捨てる。それまでに L1BM に書く操作はないので、読み出しは語の時点と同じ値になる。
語自身が L1BM に書くとき（L2BM から L1BM への転送か折り返し）だけは、PE の操作、読み出し、L2BM の操作の
順に並べ替えてすぐに置く。この語には L1BM の転送がないので、2 つの部分は別の状態にしか触れない。
毎語に足すと `mnist_train_step` の op が 1,247 から 1,927 に増え、インタプリタが 9.6 ms から 11.7 ms に
遅くなった。遅らせると op は 1,513、インタプリタは 10.4 ms になる。こうした語の後には `$lbf` を読めるので、lowering の
「有効でない転送レジスタ」の検査にも通る。

## SDM 監査の L1BM/L2BM 修正の反映（2026-12-03）

`experiments/sdm-audit/repro/` の `l1-reduce-e-to-lb`、`l1-reduce-r-to-llb`、`l2-darw-dars-same-step`、
`l2-lbi-operand` を CPU シミュレータで直し（`tests/sdm_audit.rs` の `FIXED`）、GPU にも同じ規則を入れた。

- L1BM 縮約の `e`/`r` の配置は L1BM オペランドの語長で決まる（`l1_write_line_body`、
  `l1_write_cycle_range`）。`$lb` は PE ごとに 1 長語（`e` では上位側だけ、折り返しレジスタは両プレーン）、
  `$llb` は 2 長語（`r` では下位側が 0、折り返しレジスタは MSB プレーンだけ）。
- 同じステップの `l2bmdars` は書いた順によらず `l2bmdarw` より先に実行する（`order_step`）。
- `$lbi` を L2BM 命令のオペランドにすると L1BM アドレス 0（`l2_line_from_expr`、`l2_reduce_line_from_expr`）。

検証:

- `gpu_l1_conformance` に section `reduce e/r`（fadd/max/min × 16x1/4x4 × e/r × 語長、`$lbi`/`$llbi`）を足した。
- `gpu_mem_conformance` の L2BM reductions に `$lbi` オペランド、DAR section に同じステップの
  `l2bmdarw; l2bmdars`（単独、連続、nop の後）を足した。
- `experiments/sdm-audit/gpu_l1l2.vsm`（`gpu_l1l2.py` で生成）は同じ挙動をまとめたプログラムで、
  `gpu_run_program --engine lines|program|jit` の 3 方式とも CPU シミュレータと全状態が一致する。
