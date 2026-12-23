// 方案 B3：用 Lean 生成的转换表取代手写 Reducer。
// 这里只有“运行时接口”：定义域校验 + 查表 + 解码，不含任何业务规则。
import { TABLE, GEN_MAX_RETRIES, GEN_ROW_COUNT } from './generated/wsTable.ts';
import type { Row } from './generated/wsTable.ts';
import { EVENT_TYPES } from './types.ts';
import type { Reducer, WsEvent, WsState, WsStep } from './types.ts';

const bit = (b: boolean) => (b ? 1 : 0);
const key = (c: number, r: number, w: number, k: number, ev: string) => `${c}${r}${w}:${k}:${ev}`;

export function makeTableReducer(table: readonly Row[], maxRetries: number, expectedRows: number): Reducer {
  // 生成物自检：行数与定义域一致、无重复键
  const expected = 8 * (maxRetries + 1) * EVENT_TYPES.length;
  if (table.length !== expectedRows || table.length !== expected) {
    throw new Error(`transition table size mismatch: ${table.length} vs ${expected}`);
  }
  const map = new Map<string, Row>();
  for (const row of table) {
    const k = key(row[0], row[1], row[2], row[3], row[4]);
    if (map.has(k)) throw new Error(`duplicate row ${k}`);
    map.set(k, row);
  }
  return (s: WsState, ev: WsEvent): WsStep => {
    if (!Number.isInteger(s.retryCount) || s.retryCount < 0 || s.retryCount > maxRetries) {
      throw new RangeError(`retryCount out of generated domain: ${s.retryCount}`);
    }
    const row = map.get(key(bit(s.connected), bit(s.ready), bit(s.retryWaiting), s.retryCount, ev.type));
    if (!row) throw new Error(`no transition for event ${ev.type}`);
    return {
      state: { connected: row[5] === 1, ready: row[6] === 1, retryWaiting: row[7] === 1, retryCount: row[8] },
      effects: [...row[9]],
    };
  };
}

export const reduceWsGen: Reducer = makeTableReducer(TABLE, GEN_MAX_RETRIES, GEN_ROW_COUNT);
