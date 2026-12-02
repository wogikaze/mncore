# simulator/web

VSM プログラムが MN-Core 2 のメモリ階層の中でデータをどう動かすかを、SVG アニメーションで見るサイトです（Vite + Svelte 5 + GSAP）。
シミュレータ（`../core`）を WebAssembly（`../wasm`）にしてブラウザで実行します。
要件は [docs/requirements.md](docs/requirements.md) にあります。

```sh
cd simulator/wasm && wasm-pack build --release --target web   # WebAssembly を作る
cd ../web
npm install
npm run sync-problems   # ../../problems をサイトにコピーする（git 管理外）
npm run dev             # http://localhost:5173

npm run check   # svelte-check + tsc
npm test        # 来歴ウォークの回帰テスト
npm run build   # 静的サイトのビルド
```

## 画面

- 上部の **Now バー**：現在の行・命令・step・cycle・score と、選択中の Group / L1B / MAB / PE を常時表示する。
- 左の **VSM ソース**：現在行を強調し、NOP には「必要（理由）」か「削れる候補」を付ける。行をクリックすると全体がその行に追従する。
- 中央上の **チップ概要**：公式と同じ Group → 2 L2B → 8 L1B → 16 MAB → 4 PE のツリー。Group / L1B をクリックすると詳細を切り替える。「全体表示」でマップを拡大できる。
- 中央の **データフロー**：スコープ（全体 / Group / L1B / MAB / PE）を選び、読み出し元 → 演算器 → 書き込み先を大きく表示する。値は before / after、行の変更は下部の差分に出す。PE 表示では 4 サイクルと値の表示形式を切り替えられる。
- 「現在位置に追従」は既定で ON。命令が変わると、その命令が動かすスコープへ自動で切り替える。ユーザーがスコープやユニットを選ぶと OFF になり、選択は勝手に変わらない。
- 右の **詳細**：「値・競合」「メモリ」「占有」を切り替える。値をクリックすると来歴を表示し、入力クリックで根まで辿れる。
- 下部の **トランスポート**：再生、行/サイクル移動、速度、シーク、カテゴリ別の転送量。
- 左右・下・概要のペインはドラッグでリサイズでき、上部の「ソース / 概要 / 詳細 / 時間」で折りたたみできる。テーマはダークを既定にし、右上のアイコンでライトに切り替えられる。
- Story：スクロールに合わせて、ReLU、DRAM からの分配、行列積を順に解説する。
