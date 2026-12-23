// Wrapper：执行 Reducer 返回的副作用、持有 socket 与计时器，并把外部事件交给 Reducer。
import { initWs } from './types.ts';
import type { EventType, Reducer, WsEffect, WsEvent, WsState } from './types.ts';

export interface SocketHandlers {
  onOpen(): void;
  onMessage(data: string): void;
  onClose(): void;
}
export interface SocketLike {
  send(data: string): void;
  close(): void;
}
export interface Transport {
  open(h: SocketHandlers): SocketLike;
}
export interface Clock {
  setTimeout(fn: () => void, ms: number): unknown;
  clearTimeout(id: unknown): void;
}

export type WrapperFaults = {
  /** 原文推测的环境问题：计时器句柄没保存好，cancelRetry 实际没取消掉计时器 */
  loseTimerHandle?: boolean;
};

export type StepRecord = { event: EventType; before: WsState; after: WsState; effects: WsEffect[] };

export type WrapperOptions = {
  retryDelayMs?: number;
  faults?: WrapperFaults;
  /** 每处理完一个事件（含副作用执行）后回调，测试用来做运行时监控 */
  onStep?: (rec: StepRecord) => void;
};

export class WsClient {
  state: WsState = initWs();
  /** 运行日志：阶段③ 交给 Lean 重放 */
  readonly log: { type: EventType }[] = [];
  readonly steps: StepRecord[] = [];
  private socket: SocketLike | null = null;
  private retryTimer: unknown = null;
  private readonly delay: number;
  private readonly faults: WrapperFaults;

  private readonly reducer: Reducer;
  private readonly transport: Transport;
  private readonly clock: Clock;
  private readonly opts: WrapperOptions;

  constructor(reducer: Reducer, transport: Transport, clock: Clock, opts: WrapperOptions = {}) {
    this.reducer = reducer;
    this.transport = transport;
    this.clock = clock;
    this.opts = opts;
    this.delay = opts.retryDelayMs ?? 1000;
    this.faults = opts.faults ?? {};
  }

  connect(): void {
    this.dispatch({ type: 'connect' });
  }
  disconnect(): void {
    this.dispatch({ type: 'disconnect' });
  }

  private dispatch(ev: WsEvent): void {
    const before = this.state;
    this.log.push({ type: ev.type });
    const step = this.reducer(before, ev);
    this.state = step.state;
    for (const eff of step.effects) this.exec(eff);
    const rec = { event: ev.type, before, after: step.state, effects: step.effects };
    this.steps.push(rec);
    this.opts.onStep?.(rec);
  }

  private exec(eff: WsEffect): void {
    switch (eff) {
      case 'openSocket': {
        const sock: SocketLike = this.transport.open({
          // 只处理“当前 socket”的事件（与原文命令式实现一致）
          onOpen: () => {
            if (this.socket === sock) this.dispatch({ type: 'socketOpened' });
          },
          onMessage: (data) => {
            if (this.socket === sock && data === 'helloAck') this.dispatch({ type: 'helloAck' });
          },
          onClose: () => {
            if (this.socket !== sock) return;
            this.socket = null;
            this.dispatch({ type: 'socketClosed' });
          },
        });
        this.socket = sock;
        return;
      }
      case 'sendHello':
        this.socket?.send('hello');
        return;
      case 'closeSocket': {
        const s = this.socket;
        this.socket = null;
        s?.close();
        return;
      }
      case 'scheduleRetry': {
        const id = this.clock.setTimeout(() => {
          this.retryTimer = null;
          this.dispatch({ type: 'retryTimerFired' });
        }, this.delay);
        if (!this.faults.loseTimerHandle) this.retryTimer = id;
        return;
      }
      case 'cancelRetry':
        if (this.retryTimer !== null) this.clock.clearTimeout(this.retryTimer);
        this.retryTimer = null;
        return;
    }
  }
}
