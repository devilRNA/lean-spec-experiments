// 阶段③ 的真实网络冒烟测试：本机回环上的真实 WebSocket（RFC 6455）+ 真实计时器。
// 服务端为手写的最小实现（握手 + 文本帧 + 关闭），不依赖第三方包。
import http from 'node:http';
import { createHash } from 'node:crypto';
import type { Socket } from 'node:net';
import { lean } from '../src/leanBridge.ts';
import { VARIANTS } from '../src/variants.ts';
import { WsClient } from '../src/wrapper.ts';
import type { WrapperFaults } from '../src/wrapper.ts';
import { RealClock, RealTransport } from '../src/realTransport.ts';
import { expect, finish, save } from './util.ts';

const RETRY_MS = 100;

class MiniWsServer {
  up = true;
  readonly conns = new Set<Socket>();
  private readonly server = http.createServer((_, res) => res.writeHead(404).end());
  port = 0;
  constructor() {
    this.server.on('upgrade', (req, socket: Socket) => {
      if (!this.up) {
        socket.end('HTTP/1.1 503 Service Unavailable\r\nConnection: close\r\n\r\n');
        return;
      }
      const accept = createHash('sha1')
        .update(String(req.headers['sec-websocket-key']) + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11')
        .digest('base64');
      socket.write(`HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ${accept}\r\n\r\n`);
      this.conns.add(socket);
      socket.on('close', () => this.conns.delete(socket));
      socket.on('error', () => {});
      let buf = Buffer.alloc(0);
      socket.on('data', (chunk: Buffer) => {
        buf = Buffer.concat([buf, chunk]);
        while (buf.length >= 6) {
          const opcode = buf[0] & 0x0f;
          const len = buf[1] & 0x7f; // 本测试的帧都很短（< 126 字节）
          if (buf.length < 6 + len) break;
          const mask = buf.subarray(2, 6);
          const payload = Buffer.from(buf.subarray(6, 6 + len).map((b, i) => b ^ mask[i % 4]));
          buf = buf.subarray(6 + len);
          if (opcode === 0x1 && payload.toString() === 'hello') {
            const msg = Buffer.from('helloAck');
            socket.write(Buffer.concat([Buffer.from([0x81, msg.length]), msg]));
          } else if (opcode === 0x8) {
            socket.end(Buffer.from([0x88, 0x00]));
          }
        }
      });
    });
  }
  async start(): Promise<void> {
    await new Promise<void>((res) => this.server.listen(0, '127.0.0.1', res));
    this.port = (this.server.address() as { port: number }).port;
  }
  dropAll(): void {
    for (const c of this.conns) c.destroy();
  }
  async stop(): Promise<void> {
    this.dropAll();
    await new Promise<void>((res) => this.server.close(() => res()));
  }
}

const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
async function until(cond: () => boolean, ms = 3000): Promise<boolean> {
  const t0 = Date.now();
  while (Date.now() - t0 < ms) {
    if (cond()) return true;
    await sleep(5);
  }
  return cond();
}

type Run = {
  name: string;
  log: string[];
  leanOk: boolean;
  leanViolations: string[];
  incoherence: string | null;
  opensAfterDisconnect: number;
  finalState: unknown;
  passed: boolean;
};

async function runScenario(
  name: string,
  reducer: string,
  faults: WrapperFaults,
  body: (c: WsClient, srv: MiniWsServer, mark: { userOff: boolean }) => Promise<boolean>,
): Promise<Run> {
  const srv = new MiniWsServer();
  await srv.start();
  const transport = new RealTransport(`ws://127.0.0.1:${srv.port}`);
  const clock = new RealClock();
  const mark = { userOff: false };
  let opensAfterDisconnect = 0;
  let incoherence: string | null = null;
  const client = new WsClient(VARIANTS[reducer], transport, clock, {
    retryDelayMs: RETRY_MS,
    faults,
    onStep: (rec) => {
      const s = transport.heldSockets();
      const t = clock.pendingTimers();
      const ws = rec.after.connected ? 1 : 0;
      const wt = rec.after.retryWaiting ? 1 : 0;
      if (!incoherence && (s !== ws || t !== wt)) {
        incoherence = `#${client.log.length - 1} after ${rec.event}, sockets=${s} (expected ${ws}) timers=${t} (expected ${wt})`;
      }
      if (mark.userOff && rec.effects.includes('openSocket')) opensAfterDisconnect++;
    },
  });
  const passed = await body(client, srv, mark);
  await sleep(RETRY_MS * 3);
  client.disconnect();
  mark.userOff = true;
  await sleep(50);
  await srv.stop();
  const chk = lean.checkLog(client.log);
  return {
    name,
    log: client.log.map((e) => e.type),
    leanOk: chk.ok,
    leanViolations: chk.violations.map((v) => `#${v.index} ${v.event} violates ${v.violated.join(',')}`),
    incoherence,
    opensAfterDisconnect,
    finalState: client.state,
    passed,
  };
}

const runs: Run[] = [];
runs.push(
  await runScenario('Successful handshake', 'fixed', {}, async (c) => {
    c.connect();
    return until(() => c.state.ready);
  }),
);
runs.push(
  await runScenario('Reconnect after a server close', 'fixed', {}, async (c, srv) => {
    c.connect();
    await until(() => c.state.ready);
    srv.dropAll();
    await until(() => c.state.retryWaiting);
    return until(() => c.state.ready);
  }),
);
runs.push(
  await runScenario('Stop after three failed retries', 'fixed', {}, async (c, srv) => {
    c.connect();
    await until(() => c.state.ready);
    srv.up = false;
    srv.dropAll();
    const gaveUp = await until(() => !c.state.connected && !c.state.retryWaiting && c.state.retryCount === 3, 5000);
    return gaveUp && c.log.filter((e) => e.type === 'retryTimerFired').length === 3;
  }),
);
for (const [reducer, faults, label] of [
  ['fixed', { loseTimerHandle: true }, 'Lost timer handle on disconnect'],
  ['guarded', { loseTimerHandle: true }, 'Lost timer handle with a guarded reducer'],
] as const) {
  runs.push(
    await runScenario(label, reducer, faults, async (c, srv, mark) => {
      c.connect();
      await until(() => c.state.ready);
      srv.dropAll();
      await until(() => c.state.retryWaiting);
      mark.userOff = true;
      c.disconnect();
      await sleep(RETRY_MS * 3);
      return true;
    }),
  );
}

console.log('\n[D] 真实 WebSocket（127.0.0.1）+ 真实计时器');
for (const r of runs) {
  console.log(`  · ${r.name}: ${r.passed ? '场景达成' : '场景未达成'}`);
  console.log(`      日志: ${r.log.join(' → ')}`);
  console.log(`      Lean 日志检查: ${r.leanOk ? 'OK' : r.leanViolations.join('; ')}`);
  console.log(`      资源监控: ${r.incoherence ?? '一致'}；disconnect 后 openSocket ${r.opensAfterDisconnect} 次`);
}
expect(runs.slice(0, 3).every((r) => r.passed && r.leanOk && !r.incoherence), '正常 / 自动重连 / 重试 3 次后放弃：真实网络下日志满足前提、资源一致');
expect(!runs[3].leanOk && runs[3].opensAfterDisconnect > 0, '丢失句柄：真实计时器下也出现过期 retryTimerFired，Lean 日志检查发现 noSpuriousTimer');
expect(!runs[4].leanOk && runs[4].opensAfterDisconnect === 0, '加守卫：前提仍被违反，但不再重连');
save('d_real_network', runs);
finish();
