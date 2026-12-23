"""Replay the review model's shortest all-empty terminal run with one more plan."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dirmodel as model


def describe(n, action, actor, state):
    generated, _, marker, _, _, records, _ = state
    worker = "planner" if actor == -1 else f"E{actor}"
    cells = "  ".join(f"{model.fmt_v(v):>3}" for v in records)
    print(f"{n:>4}  {worker:<7}  {action:<7}   v{generated}     v{marker}     {cells}")


def main():
    frozen = model.Cfg("gap", E=2, X=2, N=3, G=2)
    trace = model.find_spec_gap(frozen, lambda s: all(v == model.NONE for v in s[5]))
    if not trace or len(trace) - 1 != 13:
        raise ValueError("Expected the 13-step all-empty witness")
    extended = model.Cfg("recovery", E=2, X=2, N=4, G=2)
    state = model.initial(extended)
    print("step  actor    action    latest  marker    e0   e1")
    for n, (label, target) in enumerate(trace[1:], 1):
        [(action, actor, state)] = [
            (op, i, new) for text, op, i, new in model.successors(extended, state)
            if text == label and new == target
        ]
        describe(n, action, actor, state)
    print("Allow one new plan after the original terminal state")
    for n, (action, actor) in enumerate(
        [("gen", -1), ("pick", 0), ("write", 0), ("write", 0), ("finish", 0), ("clean", 0)], 14
    ):
        [state] = [new for _, op, i, new in model.successors(extended, state)
                   if op == action and i == actor]
        describe(n, action, actor, state)
    if state[5] != (4, 4) or state[2] != 4:
        raise ValueError("Expected recovery of both records at v4")


if __name__ == "__main__":
    main()
