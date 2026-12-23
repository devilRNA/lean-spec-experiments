// 确定性模拟环境：虚拟时钟 + 虚拟服务端。没有真实网络。
// 同时充当“真实资源”的观测点：持有中的 socket 数、挂起中的计时器数。
import type { Clock, SocketHandlers, SocketLike, Transport } from './wrapper.ts';

class FakeSocket implements SocketLike {
  /** 客户端仍持有（未主动 close，也未收到 onClose） */
  held = true;
  /** 底层连接仍存活 */
  alive = true;
  private readonly sim: Sim;
  readonly h: SocketHandlers;
  readonly id: number;
  constructor(sim: Sim, h: SocketHandlers, id: number) {
    this.sim = sim;
    this.h = h;
    this.id = id;
  }
  handshake(): void {
    if (!this.alive) return;
    if (this.sim.serverUp) {
      this.h.onOpen();
    } else {
      this.alive = false;
      this.deliverClose();
    }
  }
  send(data: string): void {
    if (!this.alive || !this.held) return;
    if (data === 'hello' && this.sim.serverUp) {
      this.sim.enqueue(() => {
        if (this.alive && this.held) this.h.onMessage('helloAck');
      });
    }
  }
  close(): void {
    if (!this.held) return;
    this.held = false;
    this.alive = false;
    this.sim.enqueue(() => this.h.onClose()); // 自己关的 socket 仍会收到 onClose，Wrapper 应忽略
  }
  serverClose(): void {
    if (!this.alive) return;
    this.alive = false;
    this.sim.enqueue(() => this.deliverClose());
  }
  private deliverClose(): void {
    if (!this.held) return;
    this.held = false;
    this.h.onClose();
  }
}

export class Sim {
  now = 0;
  serverUp = true;
  readonly sockets: FakeSocket[] = [];
  /** 业务观测：transport.open 被调用的时刻 */
  readonly opens: number[] = [];
  private seq = 0;
  private readonly timers = new Map<number, { at: number; fn: () => void }>();
  private readonly queue: (() => void)[] = [];

  readonly clock: Clock = {
    setTimeout: (fn, ms) => {
      const id = ++this.seq;
      this.timers.set(id, { at: this.now + ms, fn });
      return id;
    },
    clearTimeout: (id) => {
      this.timers.delete(id as number);
    },
  };

  readonly transport: Transport = {
    open: (h) => {
      const s = new FakeSocket(this, h, this.sockets.length);
      this.sockets.push(s);
      this.opens.push(this.now);
      this.enqueue(() => s.handshake());
      return s;
    },
  };

  enqueue(task: () => void): void {
    this.queue.push(task);
  }

  /** 投递所有在途的网络事件 */
  settle(): void {
    for (let guard = 0; this.queue.length > 0; guard++) {
      if (guard > 10_000) throw new Error('network queue does not settle');
      this.queue.shift()!();
    }
  }

  /** 推进虚拟时间，按时间顺序触发计时器 */
  advance(ms: number): void {
    const end = this.now + ms;
    for (;;) {
      this.settle();
      let nextId = -1;
      let nextAt = Infinity;
      for (const [id, t] of this.timers) {
        if (t.at <= end && (t.at < nextAt || (t.at === nextAt && id < nextId))) {
          nextId = id;
          nextAt = t.at;
        }
      }
      if (nextId < 0) break;
      const t = this.timers.get(nextId)!;
      this.timers.delete(nextId);
      this.now = t.at;
      t.fn();
    }
    this.settle();
    this.now = end;
  }

  /** 服务端断开当前存活的连接 */
  dropAll(): void {
    for (const s of this.sockets) s.serverClose();
  }

  heldSockets(): number {
    return this.sockets.filter((s) => s.held).length;
  }
  pendingTimers(): number {
    return this.timers.size;
  }
}
