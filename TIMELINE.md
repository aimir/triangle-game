# When the proofs in this repository were finished

Two people proved the same theorem, q*(n) = (√2 + o(1))·√n, independently and at the same time, both with the help of AI and both with a proof checked
in Lean:

- **Peter Graham**, *Breaker wins the Chvátal–Erdős triangle game once the bias passes about √2·√n*, published on 29 December 2026:
  [doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000).
- **Amir Sarid**, in this repository.

Graham's proof was public first. This repository was still private then, so this page says what was in it at which time, and how you can check
that yourself.

| Time (UTC) | What happened | Recorded by |
|---|---|---|
| 28 Dec 2026, 18:20:35 | The first complete written proof is pushed here: `paper/sqrt2.pdf` in commit `05a72b6` | GitHub |
| 29 Dec 2026, 00:33:10 | The finished Lean proof is pushed here: `formal/` in commit `3157c96` | GitHub |
| 29 Dec 2026, 01:20:38 | Graham's paper and Lean proof are published | Zenodo |

So both of our proofs were in this repository before Graham's record was public.

## How to check the times

The date inside a git commit proves nothing, because the author can set it to anything. But GitHub also keeps its own log of when it
received each push, and the owner of a repository cannot write to it. You can read this log with the GitHub API:

    curl -s 'https://api.github.com/repos/aimir/triangle-game/activity?per_page=100&direction=asc' \
      | jq -r '.[] | [.timestamp, .ref, .after] | @tsv' \
      | grep -E '05a72b61|3157c96f'

The answer should be these two lines:

    2026-12-28T18:20:35Z  refs/heads/main                 05a72b61ed793f35d2ef6252892cfe0b73be0d40
    2026-12-29T00:33:10Z  refs/heads/formal-verification  3157c96f136e780e69b4e8af4936af0124718dbb

The same log is on the website under "Activity" on the page of the repository. The time of Graham's record is in the field `created` of

    curl -s 'https://zenodo.org/api/records/25735000' | jq -r .created

## How to check what was in the commits

The long number is a hash of all files in the commit and of all commits before it. If anybody changed a file later, the number would be
different. So the files that you get under this number are the ones that GitHub received at that time:

    git clone https://github.com/aimir/triangle-game && cd triangle-game
    git show 05a72b61ed793f35d2ef6252892cfe0b73be0d40:paper/sqrt2.pdf > written-proof.pdf
    git checkout 3157c96f136e780e69b4e8af4936af0124718dbb
    cd formal && lake exe cache get && lake build
    scripts/verify-comparator.sh comparator-game.json

The last command lets three independent programs check the Lean proof. `formal/README.md` says what it needs.

## What this does not show

- It does not show who found a proof first. We do not know when Graham's was finished. The PDF on Zenodo gives 29 December, 00:03:50 UTC, as the
  time when it was made, and it already says that Lean checks the theorem. That is before our Lean proof was finished.
- The written proof of 28 December is longer than the present one. It was refereed by AI agents only, and Lean has not checked all of it. The Lean proof
  follows a simpler version, which was written later in the same night (`simplify/v2/sqrt2.tex` with `formal/part2/finite.pdf`).
