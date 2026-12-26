From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e36_res lin3e96_ind lin3e17_any lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e204_marker lin3e205_arrival lin3e205_pair lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e356_width lin3e212_bill lin3e358_parent lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regular_four_at m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 (d<=Z.of_nat g)%Z /\
 exists b W n, birth_cost p b /\ b<=4 /\ length W=2*p+3 /\ Ew W=arriveV ka 2 /\
 (Z.of_nat n<=65*p4 (S p))%Z /\
 n+cl K1 [0] W+gap4 ka 2 u b+3=u+pair_width ka 2 /\
 src -[tm]->+ arrival4 ka 2 u b W n (residual m false (Lres m Fb))
 (restE (S (PbK ka)) (endI ka 0 x y) (lin3e197_span.behind (wide p) g R)).
Theorem regular_four_more m Fb R d src : 1<=m -> regular_window m Fb R d src -> regular_four_at m Fb R d src.
Proof.
 intros M (c & x & y & u & g & B & C & D & Y & U & T & G & Run).
 set (ka:=S m+2) in *. assert (I:S 2<=i0K ka) by (clear - M ka;unfold i0K;pose proof (Nat.div_mod ka 2 ltac:(lia));pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));unfold ka in *;lia).
 destruct (lin3e212_bill.metered ka 2 u ltac:(unfold ka;clear - M;lia) I U) as (b & W & n & A & F & L & V & N & P).
 exists c,x,y,u,g. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact Y|]. split;[exact U|]. split;[exact T|]. split;[exact G|].
 exists b,W,n. split;[exact A|]. split;[exact F|]. split;[exact L|]. split;[exact V|].
 split;[exact N|]. split;[exact (arrival_width _ _ _ _ _ _ P)|].
 eapply progress_trans;[exact Run|]. unfold dead. unfold ka. rewrite (lin3e205_pair.next m false). apply P.
Qed.
