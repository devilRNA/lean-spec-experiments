// Handwritten reducer reconstructed from the example and compared with WsCore.reduceWs.
import { MAX_RETRIES } from './types.ts';
import type { WsEffect, WsEvent, WsState, WsStep } from './types.ts';

export function reduceWs(s: WsState, ev: WsEvent): WsStep {
  switch (ev.type) {
    case 'connect': {
      if (s.connected) return { state: s, effects: [] };
      // A fresh user request cancels the previous timer.
      const effects: WsEffect[] = s.retryWaiting ? ['cancelRetry', 'openSocket'] : ['openSocket'];
      return { state: { connected: true, ready: false, retryWaiting: false, retryCount: 0 }, effects };
    }
    case 'disconnect': {
      const effects: WsEffect[] = [];
      if (s.connected) effects.push('closeSocket');
      if (s.retryWaiting) effects.push('cancelRetry');
      return { state: { connected: false, ready: false, retryWaiting: false, retryCount: 0 }, effects };
    }
    case 'socketOpened':
      return { state: s, effects: s.connected ? ['sendHello'] : [] };
    case 'helloAck': {
      if (!s.connected) return { state: s, effects: [] };
      return { state: { ...s, ready: true, retryCount: 0 }, effects: [] };
    }
    case 'socketClosed': {
      if (!s.connected) return { state: s, effects: [] };
      if (s.retryCount >= MAX_RETRIES) {
        // Stop after MAX_RETRIES consecutive failures.
        return { state: { ...s, connected: false, ready: false, retryWaiting: false }, effects: [] };
      }
      return {
        state: { connected: false, ready: false, retryWaiting: true, retryCount: s.retryCount + 1 },
        effects: ['scheduleRetry'],
      };
    }
    case 'retryTimerFired':
      // The wrapper contract rules out a stray timer here.
      return { state: { ...s, connected: true, ready: false, retryWaiting: false }, effects: ['openSocket'] };
  }
}
