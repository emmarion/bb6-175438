From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e368_opening.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e257_measured lin3e420_clock lin3e374_dates lin3e313_peel.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition secondD ka := d3K ka (ka+7) (ka+8) 3.
Definition secondR n := let ka:=level n in
 next_cash (lowD ka 3) fourMode 795 (remB ka (branch n) 24 795).
Local Opaque next_cash remB.
