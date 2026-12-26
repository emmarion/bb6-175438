From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e261_birth lin3e259_block lin3e255_base lin3e221_loop lin3e227_relay lin3e283_request lin3e268_profile lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_limit lin3e287_level lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e298_next lin3e20_zone lin3e227_upper lin3e299_loose lin3e228_loop lin3e223_cycle lin3e299_pay lin3e299_step lin3e298_range lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque full_payment reset_rows TowerAt higher new_offer.
Theorem intermediate_turn n N k i t l Rt v x u y a j w A b m top span s rows c look :
 let ka:=level n in let D:=table_at ka v x u y a j w in
 let Q:=16*b+cycle_length m in let d:=D (S m) in let P:=Pnx (dP d) in
 let r:=terminal_input (S m) D (delayed A b m 1) Q (currentR ka A Q) in
 let offer:=new_offer d r top in
 let ds:=shelf (lowD ka v) (d3K ka x u y) (higher ka a j w) m in
 let out:=reset_rows ds (s::rows) (balanceAt ka i t) in
 exception ka v x u y a j w A b m top span -> prices d 1 r top ->
 TowD ds -> full_payment ds (s::rows) (balanceAt ka i t) P offer ->
 window ka i t look -> 2*fourMore k<=N ->
 TowerAt n N k i t l Rt ds (s::rows) c ->
 (4100<=offer-tollL P)%Z /\
 (forall e,dP e=P -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, c -[tm]->+ dst /\
 TowerAt n N (fourMore k) (nextEight i) (twoExtra t) l
   (runsZ P [loose P offer] Rt) ds out dst.
Proof.
 intros ka D Q d P r offer ds out [_ [_ G]] Y L F W J T.
 pose proof (proj1 (G Y)) as B.
 assert (E:dP (D (S (S m)))=P).
 { unfold P,d,D. rewrite (proj1 (upper_scale ka v x u y a j w (S m))),
     (proj1 (upper_scale ka v x u y a j w m)). reflexivity. }
 pose proof (proj1 (upper_regular ka v x u y a j w (S m)
    ltac:(unfold ka,level;lia))) as R.
 fold D in R. rewrite E in R.
 change (8*p4 (S P)<offer<200*p4 (dP (D (S (S m)))+dP (D (S (S m)))))%Z in B.
 rewrite E in B. destruct (untracked _ _ R B) as (K & _ & Fail).
 split;[exact K|]. split;[exact Fail|].
 exact (place_step n N k i t l Rt (ka+5) (ka+6) v
   (d3K ka x u y::map (higher ka a j w) (seq 0 m)) s rows c look P offer L R B F W J T).
Qed.
