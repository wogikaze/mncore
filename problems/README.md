# problems

MN-Core Challenge の問題集です。
直下の `<番号>.<名前>/` が [MNIST 特設問題セット](https://mncore-challenge.preferred.jp/mnist/) の 48 問、[challenge/](challenge/README.md) が元の 25 問です。

各問題のディレクトリには次のファイルがあります。

| ファイル | 内容 |
|---|---|
| `problem.md` | 問題文 |
| `testcase*.vsm` | 公式テストケース |
| `answer.vsm` | 順位表から取得した最短の Accepted 提出（または自作の短縮解） |
| `answer.md` / `answer.json` | その出典（提出 URL、作者、行数） |
| `main.vsm` | 手元で編集する解答。初めは `answer.vsm` と同じ |
| `official.vsm` | 公式のチュートリアル解（ある問題だけ） |

`main.vsm` と `answer.vsm` はシミュレータの照合テスト（`simulator/core/tests/problem_conformance.rs`）と可視化サイトが読みます。

## スクリプト

```bash
# 解答を公式 judge で確かめる（judge/ は setup_judge.sh で用意する）
python3 problems/run_problem.py 1.a-b --solution problems/1.a-b/answer.vsm -v
python3 problems/run_problem.py challenge/12.convert-endian --solution problems/challenge/12.convert-endian/answer.vsm

# 問題文とテストケースをサイトから取得する（既存のファイルは上書きしない）
python3 problems/sync_mnist_problems.py
uv run --with beautifulsoup4 python problems/sync_challenge_problems.py

# 順位表の最短 Accepted 提出を answer.vsm に取り込む
uv run --with beautifulsoup4 python problems/sync_mnist_answers.py
```

`run_problem.py` のオプション（`--keep-going`、`--raw-judge-output`、`--judge` など）は [AGENTS.md](AGENTS.md) にあります。
`--solution` を省くと `<問題>/solution.vsm` を使います（git 管理外の作業用ファイル）。
