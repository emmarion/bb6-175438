(* lin3xs6_z_h26_three: lin3h26_three WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3h26_three. *)
From BusyCoq Require TM.
From L3 Require lin3e714_reserve lin3xs6_z_e714_reserve.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e281_clear lin3e279_rows lin3b2_rle lin3h05_origin lin3h07_young lin3e233_train lin3e233_mark lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e249_guard lin3e52_even lin3h23_blank lin3xs6_z_h23_blank lin3h25_all lin3xs6_z_h25_all lin3h26_deadv lin3f83_class lin3f07_parent.
From L3 Require Import lin3h26_three.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Theorem exit_fail_three n Fb Q d ds row t c p b v r X kd hd bb st :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=2+v+f in
 let zone:=fun a=>zoneT (d::ds) (cleared (d::ds) (row::t) rr a) [] in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b /\ Z.of_nat b<p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 lin3xs6_z_e714_reserve.margin r X kd hd (S v) bb st -> kinds8 kd hd ->
 irrFar n Fb true (S (S p)) b (lin3f07_parent.endTail st) Q (zoneT (d::ds) (row::t) []) c ->
 (kd=KV /\ exists a dst, (2<=a)%N /\ c -[tm]->+ dst /\ farBlank n Fb false e (S Q) (zone a) dst) \/
 (kd=KE /\ exists y dst, (p4 e<=Z.of_nat y)%Z /\ c -[tm]->+ dst /\ farBlank n Fb true e (S Q) (zone (N.of_nat y)) dst) \/
 (kd=K1 /\ exists w R dst, c -[tm]->+ dst /\ lin3e52_even.fzV (e+2) 0inf=den R 0inf /\
   freeAtT n Fb R (S Q) (zone (N.of_nat (w+2))) dst).
Proof.
 intros ka rr f e zone E Size K Band Young Room H Mg Kn Far.
 assert (Band0:(2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z) by (clear - Band;lia).
 destruct (exit_fail_all n Fb Q d ds row t c p b v r X kd hd bb st E Size K Band0 Young Room H Mg Kn Far)
   as [A|[A|(-> & _)]];[left;exact A|right;left;exact A|].
 right. right. split;[reflexivity|].
 assert (V1:2<=S v) by (destruct K as ((V10 & _) & _);lia).
 destruct (tail_table9 r X K1 hd (S v) bb st 0 V1 Mg Kn) as [(D & _)|[(_ & _ & Tl)|(D & _)]];try discriminate.
 rewrite Tl in Far.
 destruct (exit_fail_K1 n Fb Q d ds row t c p b v 0 E Size K ltac:(clear - Band;lia) Young Room H Far)
   as (w & R & dst & Run & U & A).
 exists w,R,dst. split;[exact Run|]. split;[|exact A].
 rewrite <-U. unfold e,f. rewrite sizeT_eq. reflexivity.
Qed.
