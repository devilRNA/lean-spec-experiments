// 可单独运行的 Reducer 变体：原文 Bug 版（v0）、加守卫版（guarded）、Lean 生成的查表版（generated）。
import { reduceWs as fixed } from './reducer.ts';
import { reduceWsGen } from './reducerGen.ts';
import type { Reducer, WsEffect } from './types.ts';

/** 原文的设计 Bug：disconnect 不清 retryWaiting，也不发 cancelRetry。 */
export const v0: Reducer = (s, ev) => {
  if (ev.type === 'disconnect') {
    const effects: WsEffect[] = s.connected ? ['closeSocket'] : [];
    return { state: { ...s, connected: false, ready: false, retryCount: 0 }, effects };
  }
  return fixed(s, ev);
};

/** 环境前提失效时的第二种修法：Reducer 自己拒绝过期的计时器事件。 */
export const guarded: Reducer = (s, ev) => {
  if (ev.type === 'retryTimerFired' && !s.retryWaiting) return { state: s, effects: [] };
  return fixed(s, ev);
};

export const VARIANTS: Record<string, Reducer> = { fixed, v0, guarded, generated: reduceWsGen };
