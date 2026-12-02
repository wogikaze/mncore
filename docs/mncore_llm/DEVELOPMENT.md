# DEVELOPMENT

## Regenerate

```bash
python docs/scripts/organize_mncore_docs.py <cosense-export.json>
```

## Input/Output

- Input: the Cosense JSON export of https://scrapbox.io/mncore (first argument; only chapter and numbered section pages are kept)
- Output root: `docs/mncore_llm`

## Output Details

- `chapters/chXX/`: chapter title page + numbered section pages
- `indexes/chapter_index.md`: chapter tree
- `indexes/title_to_path.json`: title -> [path]
- `indexes/id_to_path.json`: page id -> path
- `indexes/link_graph.json`: title -> referenced [[titles]]

## Notes

- File names include `__<id8>` to avoid collisions.
- Section file names use `section-<number>` for stable numeric retrieval.
