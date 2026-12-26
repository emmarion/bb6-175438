From L3 Require lin3e34_tr lin3e530_ledger lin3e544_head.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e544_head.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR.
From L3 Require Import lin3e544_head.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition spare (a:option N) := match a with None=>1 | Some _=>0 end.
Definition recorded P l k r u z :=
 exists rs G a b t,
 z=lvOf P (rs,G,a,b)::t /\ solid P rs /\
 rs=ledger l k r u (length rs) /\ length rs<=u /\ u<=2*length rs+spare a.
