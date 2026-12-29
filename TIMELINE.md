# When the proofs were pushed to GitHub

Two people proved the same theorem, q*(n) = (√2 + o(1))·√n, independently and at the same time, both with the help of AI and both with a proof checked
in Lean:

- **Amir Sarid**, in this repository. The written proof was pushed on 28 December 2026, the Lean proof in the night after.
- **Peter Graham**: *Breaker wins the Chvátal–Erdős triangle game once the bias passes about √2·√n*, 29 December 2026,
  [doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000).

**Sarid pushed both proofs to GitHub before Graham's proof first appeared in its public repository, on 29 December 2026 at 01:17:34 UTC:** the
written proof about 7 hours before, the Lean proof 44 minutes before. Sarid's repository was private at that time, so this page says what was in it
when, and how you can check that yourself.

| Time (UTC) | What happened | Recorded by |
|---|---|---|
| **28 Dec 2026, 18:20:35** | **Sarid pushes the first complete written proof:** `paper/sqrt2.pdf` in commit `05a72b6` | GitHub's push log |
| **29 Dec 2026, 00:33:10** | **Sarid pushes the finished Lean proof:** `formal/` in commit `3157c96` | GitHub's push log |
| 29 Dec 2026, 01:17:34 | Graham's proof is pushed to its public repository, [6/clank-lab](https://github.com/6/clank-lab/tree/triangle-game-v1/results/triangle-game) | GitHub's push log |
| 29 Dec 2026, 01:20:38 | Zenodo creates the record of Graham's paper and Lean proof | Zenodo |

## How to check the times

**Sarid's pushes.** The date inside a git commit proves little, because the author can set it to anything. But GitHub also keeps its own log of when it
received each push, and the owner of a repository cannot write to it. You can read this log with the GitHub API:

    curl -s 'https://api.github.com/repos/aimir/triangle-game/activity?per_page=100&direction=asc' \
      | jq -r '.[] | [.timestamp, .ref, .after] | @tsv' \
      | grep -E '05a72b61|3157c96f'

The answer should be these two lines:

    2026-12-28T18:20:35Z  refs/heads/main                 05a72b61ed793f35d2ef6252892cfe0b73be0d40
    2026-12-29T00:33:10Z  refs/heads/formal-verification  3157c96f136e780e69b4e8af4936af0124718dbb

The same log is on the website under "Activity" on the page of the repository.

**Graham's proof.** Graham's results are pushed to the public repository as numbered releases, each on a branch of its own. The triangle game is
release 320. GitHub's log of that repository has its push:

    curl -s 'https://api.github.com/repos/6/clank-lab/activity?ref=refs/heads/release-320-push-public' \
      | jq -r '.[] | [.timestamp, .activity_type, .ref] | @tsv'

The line to look for is this one:

    2026-12-29T01:17:34Z  branch_creation  refs/heads/release-320-push-public

The log does not name the results. That release 320 is the triangle game follows from two other times. The first command lists the commits that
changed the folder of Graham's proof, with their dates. The second one gives the time of the Zenodo record, 01:20:38 UTC; the push that belongs to it,
`release-320-push-public-doi`, came 25 seconds later:

    curl -s 'https://api.github.com/repos/6/clank-lab/commits?path=results/triangle-game&sha=triangle-game-v1&per_page=100' \
      | jq -r '.[] | [.commit.committer.date, .sha] | @tsv'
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

- It does not show who finished first. A proof can be finished, or pushed to a private repository, before it appears in a public one, and we do not know
  when Graham's was. The PDF on Zenodo gives
  29 December, 00:03:50 UTC, as the time when it was made, and it already says that Lean checks the theorem.
- The written proof of 28 December is longer than the present one. It was refereed by AI agents only, and Lean has not checked all of it. The Lean proof
  follows a simpler version, which was written later in the same night (`simplify/v2/sqrt2.tex` with `formal/part2/finite.pdf`).
