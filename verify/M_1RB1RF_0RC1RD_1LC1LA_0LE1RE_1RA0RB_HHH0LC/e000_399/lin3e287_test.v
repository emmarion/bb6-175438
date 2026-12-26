From L3 Require lin3e257_forget lin3e259_origin lin3e261_pay lin3e263_age lin3e283_age lin3e287_limit lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_forget lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e259_origin lin3e283_age lin3e287_limit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition first_input d z Q r :=
 incoming d 0 (countAt (source z) Q) r.
Definition start_fields d z Q r :=
 recover d 0 (countAt (source z) Q) r.
Definition open_row d e r v :=
 let x:=atR d 3 (r,v) in prices d 1 r v /\ birthOK d e (fst x) (snd x).
Fixpoint row_tail n (D:nat->ldat) :=
 match n with
 | 0=>[]
 | S k=>D 1::row_tail k (fun i=>D (S i))
 end.
Local Opaque lin3e258_forecast.forecast incoming recover prices birthOK.
