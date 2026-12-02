# MN-Core VSM 意味論の Lean 形式化

MN-Core 2 の VSM プログラムを実行する機械を Lean 4 で定義し、その性質を証明する。
目的は、コンパイラが行う書き換えの前後で VSM プログラムが同じ入力に対して
同じ出力（許容誤差内）を返すこと、すなわち2つの VSM プログラムの意味的同値性を証明できるようにすること。
同値性そのものはまだ定式化していない。このディレクトリはその土台になる。

以前は各問題の最小行数（最適性・下限）を証明しようとしていたが、その材料は削除した。
削除前の状態は git 履歴（コミット `0ce8e04` 以前）に残っている。

依存は Lean のコアと `Std` だけで、Mathlib は使わない。
証明の中で使っていた Mathlib の補題・集合 API は `ProofsLean/MathlibFragment.lean` に同じ定義で書き直した。
`sorry`、`admit`、独自の `axiom`、`native_decide` は使わない。

## モデル化しているもの

- **値と演算器**: 整数 ALU（16/32/64 ビット、符号、レーン、フラグ、LSB 素通り）、型なし ALU（即値、`msl`/`msr`）、
  単精度 FMA と加減乗、ReLU、ブロック浮動小数点の行列内積（RRN）、バイトスワップ。
- **メモリ・マスク・フォワーディング**: LM0/LM1/GRF0/GRF1/T の容量とアドレス計算（BAR、T 間接、MADPE、折り返し）、
  マスクフラグとマスクレジスタ、フォワーディングスロットの保持・無効化・毒値、L1BM 符号化語での LBF 更新。
- **構文と発行**: Rust シミュレータと同じ構造の PE 式・オペランド・MV 転送、発行グループ規則の検査器、
  ゼロコスト制御文（マスク指示など）の正規化、PE/ブロックのハザード追跡。
- **実行器**: 正規化済み命令行 `InstructionLine` を全機械状態 `State` 上で実行する
  `executeNormalizedLine`（4096 PE の巡回、整数4サイクル、浮動小数点 MAU、行列、L1/L2/DAR、MV、フォワーディング更新、マスク付きコミット）。
  未対応の命令は `.unknown`、発行規則違反や未完了の wait は `.failure` を返し、両者を区別する。
- **足跡と非干渉**: 1行が読む語・書く語（フットプリント）、触らない状態の保存（フレーム）、
  読む語と非バンクのチャネルが等しい2状態から同じ書き込みが生じること（非干渉）。

モデルは Rust シミュレータ（`simulator/core`）と公式ツール（`assemble3`、`gpfn3`）に対して、
下記の有限の証拠で照合している。全入力・全命令についての対応証明ではない。

## モジュール構成

`ProofsLean.lean` がすべてのモジュールを import する。主な依存は上から下の順。

| 分類 | モジュール |
| --- | --- |
| 抽象的な機械 | `Semantics`（`Machine`、`execute`、`score`、`Problem`、`Correct`）、`PartialSemantics`（`.unknown` と `.failure` を区別する `PartialMachine`）、`MathlibFragment` |
| 値・演算器 | `IntegerALU`、`UntypedALU`、`OperatorAbstraction`、`SingleFMA`、`FloatAdd`、`FloatSubtract`、`FloatMultiply`、`FloatRelu`、`RRN`、`ByteSwap`、`ByteSwapKernel` |
| メモリ・マスク・フォワーディング | `PEMemory`、`AddressProperties`、`BusLayout`、`MaskedPEMemory`、`Masks`、`Forwarding`、`EncodedForwarding`、`FloatPEMemory` |
| 構文・発行・ハザード | `Issue`、`PEParser`、`ParsedOpAbstraction`、`ControlNormalization`、`HazardTrace`、`ProgramLegality`（`InstructionLine.toParsed`、`partialMachine`） |
| 実行器と状態 | `ParsedIntegerStep`、`L1Transfer`、`MVSemantics`、`MachineState`（`State`）、`PEMachine`、`WholeMachineStep`（`executeNormalizedLine`）、`WholeMachineMachine`（`wholeMachine`） |
| 足跡・フレーム | `Footprint`、`FrameStep`、`FootprintReconciled`、`ExecutorFrames`（`valueMachine`、各ステージのフレームとコミット） |
| 行実行の代数 | `StageCommit`（7ステージそれぞれのコミット）、`StageCommitSpecific`、`StageCommitWalk`、`LineExec` |
| 非干渉 | `InputDependence`、`WriteDetermination`、`InputDependenceChannels`、`ChannelResiduals`、`FootprintCoverage`、`ALUReadSetBound`、`PlainALUDestination`、`ALURequestProvenance` |
| 全入力の正しさの例 | `ConvertEndian`、`CendAnswerCorrect`、`CendAnswerExec`、`CendLine1Walk`、`CendTail`、`CendTailExec`、`CendFinal`、`CendTailWalk`、`CendTailAssembly` |

`12.convert-endian` の3行解が全入力で仕様を満たすこと（`cendAnswerCorrect`）は、
具体的な VSM プログラムを全機械の値モデル上で記号実行して証明した唯一の例で、手法の参考として残している。

ルートの `*Probe.lean` は、モデルの関数を有限個の入力で評価して期待値を出力する実行ファイル。
`Check.lean` は主要な定理のカーネル依存を表示し、全宣言の公理依存を検査する。

## ビルドと検査

```sh
cd proofs_lean && lake build            # ライブラリと全実行ファイル（lakefile.toml）
python3 proofs_lean/scripts/check.py    # 下記の検査をすべて実行
python3 -m unittest discover -s proofs_lean/tests -v
cargo test --release --manifest-path simulator/core/Cargo.toml \
  --test mask_reference --test forwarding_reference --test lbf_encoded_reference
```

`check.py` は次を検査する。

- Rust の VSM/発行の列挙型と `Issue.lean` の構成子の対応（`check_issue_mirror.py`）。
- `coverage.json` が `scripts/catalog.py` の出力と一致し、証拠の記録が内部で整合していること。
- ソースに `sorry`・`admit`・`axiom`・`unsafe`・`native_decide`・`decide +native` などの抜け道がなく、
  import が Lean コア・`Std`・このプロジェクトに限られ、全モジュールが `ProofsLean.lean` から到達できること。
- 全ターゲットのビルド。
- 各 probe を再実行し、出力が `evidence/*/vectors.tsv` と一致すること（モデルを変えたら証拠を取り直す）。
- `Check.lean` の公理依存が `propext`、`Quot.sound`、`Classical.choice` と `bv_decide` の LRAT 証明書公理に限られること。

証拠の記録には、記録時の Lean ソース・スクリプト・Rust ソース・マニュアル章のハッシュも残っているが、
これらは正当に変わるので来歴として扱い、検査しない。
検査するのは証拠のデータ自身（ベクトル、命令列、凍結したスナップショット）と、
手元にある場合の公式バイナリ（`assemble3`、`gpfn3_package_main`）のハッシュである。
モデルの変化は上記の probe 再実行で検出する。
`coverage.json` を更新するには `python3 proofs_lean/scripts/catalog.py` を実行する。

## 証拠

`evidence/` には、モデルと公式ツール・Rust シミュレータを有限の入力で照合した記録を置く。
再取得には `judge/judge-py/mncore2_emuenv` の公式ツールが必要で、CI では保存済みの記録だけを検査する。

| ディレクトリ | 照合先 | 内容 |
| --- | --- | --- |
| `integer-alu` | 公式アセンブラ・エミュレータ | `ALUProbe` の整数 ALU、2881 観測が一致 |
| `untyped-alu` | 同上 | `UntypedProbe` の即値と `msl`/`msr`、384 観測。循環転送の LSB はマニュアルとの差が未解決（`initial-manual-assumption/`） |
| `pe-memory`、`dynamic-address` | 同上 | `MemoryProbe`、`DynamicAddressProbe` のアドレス計算（BAR、T 間接、MADPE を含む 1920 観測） |
| `masks` | 同上と Rust テスト | `MaskProbe` の長語・2長語マスク 768 観測。旧 Rust 実装の誤りの記録（`initial-simulator-assumption/`） |
| `forwarding` | 同上と Rust テスト | `ForwardingProbe` の 42 ケース。37 一致、L1BM の 5 ケースは未解決。誤った旧仮説を2つ凍結 |
| `lbf-encoded` | 同上と Rust テスト | 426 ビット命令語を直接つないだ L1BM フォワーディング 11 ケース |
| `matrix-bf` | Rust シミュレータ | `MatrixBFProbe` のブロック浮動小数点内積 584 ケース（`check_matrix_bf_reference.py`） |
| `isa-bounds`、`opcode-arity`、`output-roles`、`raw-candidate-assembler` | 公式アセンブラ | オペランド範囲・出力数・出力役割・Raw オペランドの受理と拒否 |
| `parser-gap-audit` | Rust パーサ | 公開解とコンパイラの綴り候補を Rust パーサで読んだ結果（`check_parser_gap_reference.py` で再生成） |
| `single-fma-domain.md` | マニュアル | 単精度の値域（非正規化数・NaN がない）の根拠 |

`simulator/core/tests` の Rust テストが `masks/vectors.tsv`、`forwarding/`、`lbf-encoded/` を読み、
CI で同じ観測を Rust シミュレータで再生する。
各 probe の再取得手順は `scripts/check_*_reference.py` の docstring を参照。

## 次: VSM 同値性

同値性の証明は、2つのプログラムを `ProofsLean.execute valueMachine` で同じ初期状態から実行し、
観測する語が許容誤差内で一致することを示す形になる。起点にする定義と定理は次のとおり。

- **実行と状態**: `valueMachine`（`ExecutorFrames`）、`executeNormalizedLine`（`WholeMachineStep`）、
  `State`（`MachineState`）、`InstructionLine.toNormalizedLine`。
- **1行の計算**: `executeIntegerProducerLineAtPECore_peRegisters_eq`、`executeNormalizedLine_pe_registers`、
  `executeNormalizedLine_pe_forwardingSlots`（`LineExec`）で、1行が PE 0 にコミットする書き込み列と次のフォワーディングスロットが求まる。
  `finRange4096_split_firstPE` と `executeIntegerProducerLineAtPEs_peRegisters_of_not_mem` で 4096 PE の巡回を分解する。
  `StageCommit` は MSL/MSR・float ReLU・ブロック浮動小数点・L1-to-PE・整数/float-MAU の各ステージが
  PE 0 の書き込み列のコミットであることを示す（`firstPEMslMsrStageCommit` など。行列 MAU は `FirstPEMatrixMAUStageCommit` として未証明）。
- **フレーム**: `executeNormalizedLine_nop_peRegisters`、`executeNormalizedLine_mv_peRegisters`、
  `executeIntegerProducerInstructionLine_pe_peRegisters_of_inert`、`executeParsedSharedBlockProducerList_peRegisters`（`ExecutorFrames`）、
  `FrameStep`・`FootprintReconciled` の行ごとのフレーム定理。並べ替えで動かす行が触らない状態を示すのに使う。
- **非干渉**: `readDirectAccess_congr`、`prepareParsedMaskedWriteWithForwarding_congr_of_agree`、
  `commitParsedMaskedWrites_congr_on`、`execute_agreeOutside_of_determined`（`InputDependence`）。
  バンクの語だけでは書き込みが決まらないこと（`preparedWrites_not_determined_by_bank_words`、`WriteDetermination`）を踏まえ、
  チャネル込みの契約 `LineDeterminedAtChan` とプログラム全体への持ち上げ `execute_agreeOutside_of_determined_chan`
  （`InputDependenceChannels`）を使う。`nop`・`mv`・`.alu` 行だけからなる行は
  `lineDeterminedAtChan_of_aluRows`（`ALUReadSetBound`）で契約を満たす。
- **書き込み先の不変性**: `prepareParsedIntegerALUExprCycle_destination_state_general`（`PlainALUDestination`）、
  `prepareParsedIntegerALUExprCycles_destination_map`（`ALURequestProvenance`）。
- **手法の例**: `cendAnswerCorrect`（`CendTailAssembly`）までの `Cend*` モジュール。

まだないもの: 2つのプログラムの同値性の定義（観測する語、許容誤差、初期状態の範囲）、
浮動小数点の誤差の扱い、ソース VSM と `InstructionLine` の対応の証明、`.zero`/`.immediate` 行や浮動小数点・行列行の非干渉。

## 信頼境界

正しさの基準は公式アセンブラとエミュレータである。Lean で証明した性質は Lean のモデルについての主張で、
モデルと公式ツールの対応は上記の有限の照合だけに支えられる。
不一致が見つかったら、モデルまたは Rust シミュレータの誤りとして扱い、証拠を残して修正する。
発行規則の監査は `ISSUE_AUDIT.md`、命令一覧は `ISA_INVENTORY.md` にある。

基準資料は PFN の [MN-Core 2 ソフトウェア開発者マニュアル](https://projects.preferred.jp/mn-core/assets/mncore2_dev_manual_ja.pdf)
2026-06-02版（SHA-256 `2b213bddd0455eb1d1d813c10f6e5827a7d5651eb3e3452f2a08f3900e79a5a6`）。
