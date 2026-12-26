(* lin3xs6_z_h25_all: lin3h25_all WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3h25_all. *)
From BusyCoq Require Helper TM.
From L3 Require lin3e714_reserve lin3xs6_z_e714_reserve.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e281_clear lin3e279_rows lin3e197_span lin3c3_marker lin3h05_origin lin3e233_train lin3e233_mark lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e249_guard lin3h21_fail lin3h23_blank lin3xs6_z_h23_blank lin3h25_failb lin3h25_dead lin3f83_class lin3f07_parent.
From L3 Require Import lin3h25_all.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Theorem exit_fail_all n Fb Q d ds row t c p b v r X kd hd bb st :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=2+v+f in
 let zone:=fun a=>zoneT (d::ds) (cleared (d::ds) (row::t) rr a) [] in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 lin3xs6_z_e714_reserve.margin r X kd hd (S v) bb st -> kinds8 kd hd ->
 irrFar n Fb true (S (S p)) b (lin3f07_parent.endTail st) Q (zoneT (d::ds) (row::t) []) c ->
 (kd=KV /\ exists a dst, (2<=a)%N /\ c -[tm]->+ dst /\ farBlank n Fb false e (S Q) (zone a) dst) \/
 (kd=KE /\ exists y dst, (p4 e<=Z.of_nat y)%Z /\ c -[tm]->+ dst /\ farBlank n Fb true e (S Q) (zone (N.of_nat y)) dst) \/
 (kd=K1 /\ irrFar n Fb true (S (S p)) (S b) (mk6 *> lin3e197_span.behind (S v) 0 0inf) Q (zoneT (d::ds) (row::t) []) c).
Proof.
 intros ka rr f e zone E Size K Band Young Room H Mg Kn Far.
 assert (V1:2<=S v) by (destruct K as ((V10 & _) & _);lia).
 destruct (tail_table9 r X kd hd (S v) bb st 0 V1 Mg Kn) as [(-> & _ & Tl)|[(-> & _ & Tl)|(-> & _ & Tl)]];
  rewrite Tl in Far.
 - left. split;[reflexivity|].
   destruct (exit_fail_any n Fb Q d ds row t c p b v E Size K Band Young Room H Far) as (a & dst & Low & Run & A).
   exists a,dst. split;[exact Low|]. split;[exact Run|]. intro g.
   apply (irr_blank n Fb false e 0 g). exact A.
 - right. right. split;[reflexivity|]. exact (irr_dead _ _ _ _ _ _ _ _ _ Far).
 - right. left. split;[reflexivity|].
   destruct (exit_fail_B n Fb Q d ds row t c p b v E Size K Band Young Room H Far) as (y & dst & Low & Run & A).
   exists y,dst. split;[exact Low|]. split;[exact Run|]. exact A.
Qed.
