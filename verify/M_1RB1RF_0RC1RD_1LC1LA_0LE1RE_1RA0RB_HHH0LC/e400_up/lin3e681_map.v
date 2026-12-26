From L3 Require lin3e608_transfer lin3e618_gap lin3e93_sweep.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e476_step.reserve_at.
From L3 Require Import lin3e618_gap lin3e608_transfer lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD lin3e606_gate.LevelInv.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque sweepDigit.
Definition outDigit t T I := sweepDigit t (T mod 4) (bres I).
Definition outGap m t u T I := Z.to_nat (entryGap m t u T I).
