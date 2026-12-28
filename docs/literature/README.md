# Literature

Searches of the research literature behind the project: what was asked, what came back, and notes on individual papers. [Related work](../related-work.md) covers the research the design builds on; a paper that belongs there also needs an entry in [`references.bib`](../references.bib).

| Path | Contents |
| --- | --- |
| [`prompts/ai-search.md`](prompts/ai-search.md) | Prompts P1 to P8 for AI search tools such as Elicit, Undermind or Consensus |
| [`prompts/scopus.md`](prompts/scopus.md) | Search strings S1 to S3 for Scopus |
| [`reports/`](reports/) | One file per search run, from the [report template](reports/_template.md) |
| [`papers/`](papers/) | One file per paper, from the [paper template](papers/_template.md) |

## Recording a search

1. Run a prompt or search string. Start with P1 and P3, which cover the gap the project is aiming at: formally verified agent sandboxes.
2. Copy `reports/_template.md` to `reports/YYYY-MM-DD-<id>-<tool>.md`, for example `reports/2027-01-15-p1-elicit.md`. Paste in the query exactly as run, since the prompts change over time.
3. For each paper worth keeping, copy `papers/_template.md` to `papers/<author><year>-<keyword>.md`, for example `papers/klein2009-sel4.md`. If the paper already has a file, add to it.
4. Link the report to its paper files.
5. If the results show that a prompt needs changing, edit it in `prompts/`, keeping its ID.

## Conventions

* Tool output is a lead, not evidence. Check a claim against the paper before relying on it in `docs/spec/` or a publication; each paper file records how far it has been read.
* Keep PDFs and copied abstracts out of the repository, for copyright reasons. Link to the DOI or preprint instead.
