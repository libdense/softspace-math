import glean.speak
open glean

/-! R = 43 SHA-256 SFS Coupled Zero-Word Deletion (K = 28, dW[12] = 0 -> dW[11] = 0, dW[10] = -delta).
    Closed glean 0.8.0 world: compiler proves bijectivity (R1) & strung uncomputation (R4),
    auto-derives *_back, and verifies zero-word annihilation over BitVec 32 arithmetic. -/

world r43_deletion closed where
  registers
    w12[i < 1]   : u32
    w11a[i < 1]  : u32
    w11b[i < 1]  : u32
    w10a[i < 1]  : u32
    w10b[i < 1]  : u32
    w19a[i < 1]  : u32
    w19b[i < 1]  : u32
    w20[i < 1]   : u32
    w24[i < 1]   : u32
    w25[i < 1]   : u32
    w26a[i < 1]  : u32
    w26b[i < 1]  : u32
    w27a[i < 1]  : u32
    w27b[i < 1]  : u32
    dw11[i < 1]  : u32
    dw10[i < 1]  : u32
    delta[i < 1] : u32
    t[k]         : u32 lent
  fns
    r32(x, n) = (((x & 4294967295) >> n) | (((x & 4294967295) << (32 - n)) & 4294967295)) & 4294967295
    s0(x)     = r32(x, 7) ^ r32(x, 18) ^ ((x & 4294967295) >> 3)
    s1(x)     = r32(x, 17) ^ r32(x, 19) ^ ((x & 4294967295) >> 10)
    sched(m16, m15, m7, m2) = (s1(m2) + m7 + s0(m15) + m16) & 4294967295

part enforce_quiet of r43_deletion {
  w27a[0] += sched(w11a[0], w12[0], w20[0], w25[0])
  w27b[0] += sched(w11b[0], w12[0], w20[0], w25[0])
  w26a[0] += sched(w10a[0], w11a[0], w19a[0], w24[0])
  w26b[0] += sched(w10b[0], w11b[0], w19b[0], w24[0])
}

part extract_diffs of r43_deletion {
  t[0] += w27a[0] - w27b[0]
  t[1] += (w26a[0] - w26b[0]) - (w19a[0] - w19b[0])
  t[2] += w19a[0] - w19b[0]
}

law r43_coupled_delete() of r43_deletion {
  do enforce_quiet
  borrow t[3] {
    do extract_diffs
    dw11[0]  += t[0]
    dw10[0]  += t[1]
    delta[0] += t[2]
    undo extract_diffs
  }
}

def main : IO Unit := speak "" r43_deletion [r43_coupled_delete.c]
