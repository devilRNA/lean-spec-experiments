| Design | pickNewer | deleteStale | latestAlive | resolvable | noDangling | monotone | heal | healStall | emptyHeal | emptyHealNew | markerMono | Parallel |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| base | ✔ | ✔ | ✔ | ✘ 10 | ✘ 10 | ✘ 6 | ✘ 8 | ✘ 6 | ✘ 11 | ✔ | ✘ 8 | yes |
| baseMax | ✔ | ✔ | ✔ | ✘ 10 | ✘ 10 | ✘ 6 | ✘ 7 | ✘ 6 | ✘ 10 | ✔ | ✔ | yes |
| recheck | ✔ | ✔ | ✔ | ✘ 10 | ✘ 15 | ✘ 6 | ✘ 8 | ✘ 6 | ✘ 11 | ✔ | ✘ 8 | yes |
| refcheck | ✔ | ✔ | ✔ | ✔ | ✘ 10 | ✘ 6 | ✘ 8 | ✘ 6 | ✔ | ✔ | ✘ 8 | yes |
| cas | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✘ 8 | yes |
| casRef | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✘ 8 | yes |
| lease | ✔ | ✔ | ✔ | ✘ 11 | ✘ 11 | ✘ 7 | ✘ 9 | ✘ 7 | ✘ 12 | ✔ | ✘ 9 | yes |
| leaseFenced | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | no |
| lockNoExpiry | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✘ 2 | ✔ | ✔ | ✔ | no |
| baseReplace | ✔ | ✔ | ✔ | ✘ 10 | ✘ 10 | ✘ 6 | ✘ 8 | ✘ 6 | ✘ 10 | ✘ 10 | ✘ 8 | yes |
| baseActive | ✔ | ✔ | ✔ | ✘ 10 | ✘ 10 | ✘ 6 | ✘ 8 | ✘ 6 | ✘ 10 | ✘ 10 | ✘ 8 | yes |
| casReplace | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✔ | ✘ 8 | yes |
