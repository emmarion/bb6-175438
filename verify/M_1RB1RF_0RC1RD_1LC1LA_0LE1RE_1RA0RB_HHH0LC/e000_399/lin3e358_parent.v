From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e16_res lin3e35_kap lin3e78_old lin3e96_ind lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regular_window m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 (d<=Z.of_nat g)%Z /\
 src -[tm]->+ dead ka 0 x y
 (resN (Lres m Fb) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2))))
 u (lin3e197_span.behind (wide p) g R).
