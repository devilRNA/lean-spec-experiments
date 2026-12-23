// WebSocket 连接管理的纯 Reducer 接口（与 Lean 模型 WsCore.Model 一一对应）。

export const MAX_RETRIES = 3;

export type WsState = {
  connected: boolean; // 持有当前 socket（含握手中）
  ready: boolean; // 已收到 helloAck，可通信
  retryWaiting: boolean; // 已预约 1 秒后的自动重连
  retryCount: number; // 连续自动重连次数
};

export const EVENT_TYPES = [
  'connect',
  'disconnect',
  'socketOpened',
  'helloAck',
  'socketClosed',
  'retryTimerFired',
] as const;
export type EventType = (typeof EVENT_TYPES)[number];
export type WsEvent = { type: EventType };

export const EFFECT_TYPES = ['openSocket', 'sendHello', 'closeSocket', 'scheduleRetry', 'cancelRetry'] as const;
export type WsEffect = (typeof EFFECT_TYPES)[number];

export type WsStep = { state: WsState; effects: WsEffect[] };
export type Reducer = (s: WsState, ev: WsEvent) => WsStep;

export const initWs = (): WsState => ({ connected: false, ready: false, retryWaiting: false, retryCount: 0 });
