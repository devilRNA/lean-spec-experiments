#!/usr/bin/env python3
"""对 results/results.json 做回归断言：关键结论一旦变化就报错退出（非 0）。"""
import json
import os
import sys

R = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results', 'results.json')))
fails = []


def holds(cfg, prop):
    return R[cfg]['props'][prop]['holds']


def length(cfg, prop):
    return R[cfg]['props'][prop]['steps']


def expect(cond, msg):
    print(('PASS  ' if cond else 'FAIL  ') + msg)
    if not cond:
        fails.append(msg)


B1, B2, B3, B5, B6 = ('B1_每个入口始终可查到后端', 'B2_入口不回退到更旧方案', 'B3_已应用标记如实_目录不落后于标记',
                      'B5_最新方案最终在所有入口生效', 'B6_入口变空后仍可能恢复')
I = ['I1_已应用标记单调不减', 'I2_清理不删最新方案与已应用方案', 'I3_写事务原子且写入完整非空方案', 'I5_已应用标记最终能到最新版本']

b = 'base_E2_X2_N3'
expect(all(holds('base_E2_X1_N5', p) for p in [B1, B2, B3, B5, B6]), '主读法单执行器（X=1, N=5）意图性质全部成立')
expect(not holds(b, B1) and length(b, B1) == 10, '基线 B1 被违反，最短反例 10 步')
expect(not holds('base_E1_X2_N3', B1) and length('base_E1_X2_N3', B1) == 9, '单入口基线 B1 最短反例 9 步')
expect(all(holds(b, p) for p in I), '基线满足组件契约 I1/I2/I3/I5')
expect(not holds(b, B2) and length(b, B2) == 6, '基线 B2（回退）6 步即可违反')
expect(not holds(b, B5) and not holds(b, B6), '基线 B5/B6（收敛/恢复）被违反')
expect('spec_gap_gap_all_empty' in R, '找到每步都满足 I1–I5、终点全部入口为空的完整执行')
a = R['_ambiguity_summary']
expect(a['b1_violated'] == a['readings'] == 48, '48 种读法下 B1 全部被违反')
for f in ['fix_F1', 'fix_F2', 'fix_F5b', 'fix_F7', 'fix_F11', 'fix_F3']:
    expect(not holds(f, B1), f'{f}（看似修好）B1 仍被违反')
for f in ['fix_F4', 'fix_F4+F5', 'fix_F9', 'fix3_F4', 'fixcrash_F4']:
    expect(all(holds(f, p) for p in [B1, B2, B3, B5, B6]), f'{f} 在主读法下 B1–B6 全部成立')
expect(holds('fix_F5', B1) and not holds('fix_F5', B2) and not holds('fix_F5', B5), 'F5 只保可用，不防回退/不保收敛')
expect(holds('fix_F6', B1) and not R['fix_F6']['parallel_write_witness'], 'F6 互斥锁安全但没有并行写')
expect(not holds('fixcrash_F6', B5), 'F6 互斥锁在持锁者崩溃后无法收敛')
rs = R['_robust_summary']
expect(rs['F4+F5']['B1'] == 0 and rs['F4+F5']['B2'] == 0 and rs['F4+F5']['B5'] == 0, 'F4+F5 在 48 种读法下 B1/B2/B5 全部成立')
expect(rs['F4']['B1'] == 24, 'F4 单独使用时，24 种「清理阈值按最新版本」读法下 B1 被违反')
print()
if fails:
    print(f'{len(fails)} expectation(s) FAILED')
    sys.exit(1)
print('all expectations hold')
