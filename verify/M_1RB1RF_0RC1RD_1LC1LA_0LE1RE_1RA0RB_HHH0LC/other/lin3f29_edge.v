From L3 Require lin3e41_tow lin3e637_depth.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e637_depth.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.altitude lin3e584_row.profile lin3e584_plan.amount lin3e550_first.firstPrice lin3e565_tail.thirdLength lin3e583_block.routePaid.
Local Open Scope nat_scope.
Local Opaque lin3e634_seed.next_input fundedRows lin3e583_four.initialBill finalPrice lin3e630_seed.fourFund lin3e570_row.rowFund.
Local Open Scope nat_scope.
Local Opaque lin3e584_plan.amount lin3e584_plan.altitude lin3e584_row.profile dP lin3e20_zone.Pnx.
Definition fromStart (f:nat->lin3e41_tow.ldat) i a s0 p0 s p :=
 match a with 0=>s=s0 /\ p=p0 | S b=>pathWidth f i (S b) s0 p0 s p end.
