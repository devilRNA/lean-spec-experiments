// 真实运行环境适配：Node 内置 WebSocket 客户端 + 真实 setTimeout。
// 同时记录“真实资源”（客户端持有的 socket、挂起的计时器）供运行时监控使用。
import type { Clock, SocketHandlers, SocketLike, Transport } from './wrapper.ts';

export class RealTransport implements Transport {
  private readonly url: string;
  /** 客户端持有中：已创建、未主动 close、未收到 close 事件 */
  private readonly held = new Set<WebSocket>();
  opens = 0;
  constructor(url: string) {
    this.url = url;
  }
  open(h: SocketHandlers): SocketLike {
    const ws = new WebSocket(this.url);
    this.opens++;
    this.held.add(ws);
    ws.onopen = () => h.onOpen();
    ws.onmessage = (ev) => h.onMessage(String(ev.data));
    ws.onclose = () => {
      this.held.delete(ws);
      h.onClose(); // 自己关的 socket 也会收到 close；由 Wrapper 过滤
    };
    ws.onerror = () => {}; // 连接失败时随后会触发 close
    return {
      send: (d) => {
        if (ws.readyState === WebSocket.OPEN) ws.send(d);
      },
      close: () => {
        this.held.delete(ws);
        ws.close();
      },
    };
  }
  heldSockets(): number {
    return this.held.size;
  }
}

export class RealClock implements Clock {
  private readonly pending = new Set<ReturnType<typeof setTimeout>>();
  setTimeout(fn: () => void, ms: number): unknown {
    const id = setTimeout(() => {
      this.pending.delete(id);
      fn();
    }, ms);
    this.pending.add(id);
    return id;
  }
  clearTimeout(id: unknown): void {
    clearTimeout(id as ReturnType<typeof setTimeout>);
    this.pending.delete(id as ReturnType<typeof setTimeout>);
  }
  pendingTimers(): number {
    return this.pending.size;
  }
}
