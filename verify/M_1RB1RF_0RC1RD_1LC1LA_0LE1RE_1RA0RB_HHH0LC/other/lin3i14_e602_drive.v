From BusyCoq Require Helper Individual62.
From L3 Require lin3b2_rle lin3c3_marker lin3e203_ret lin3e359_return lin3e476_step lin3e525_bridge lin3e532_budget lin3i14_e476_step.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker lin3e203_ret lin3e359_return lin3e476_step lin3i14_e476_step lin3e532_budget lin3e525_bridge.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque power lin3e93_sweep.p4.
Definition measured n Fb bare j f Q (db:bool) p z c :=
 creditAt (reserve_at bare j) p f /\
 exists R,mk6 *> (if db then trainE p f (right_at bare j)
                 else end_train p f (right_at bare j))=den R 0inf /\ freeAt n Fb R Q z c.
