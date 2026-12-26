From L3 Require lin3e20_zone lin3e221_loop lin3e228_loop lin3e233_mark lin3e251_deposit lin3e255_run lin3e279_rows lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e390_span lin3e394_scale lin3e401_scale lin3e409_rows lin3e419_tune lin3e420_room lin3e423_block.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e251_deposit lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e390_depth lin3e372_entry lin3e388_link lin3e394_scale lin3e401_scale lin3e279_rows lin3e409_rows lin3e255_run lin3e228_loop lin3e374_dates lin3e20_zone lin3e419_tune lin3e390_span lin3e420_room lin3e423_block lin3e233_mark.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bare_scale n p w :
 let ka:=level n in let D:=payTable ka w in let ds:=descriptors 3 D in
 let h:=height (threeD ka 3) (returnSize n) p in
 branch n=false -> far_scale (acrossSize n) p -> scales3 (child_size ds) (h-2).
Proof.
 intros ka D ds h Br Scale. set (P:=Pnx (front4 ka)).
 pose proof (return_separation n p Br Scale) as T.
 change (P+P+7<=h /\ h+3<=Pnx P) in T.
 change (scales3 (S (Pnx P)) (h-2)).
 assert (L:8<=P) by (unfold P,Pnx;lia). unfold scales3,Pnx in *. lia.
Qed.
Lemma last_room n :
 let irr:=branch n in 2<=n -> initialTests n ->
 window (level n) (indexB irr 24 335) (waitB irr 24 335) 47.
Proof.
 intros irr N T. destruct (advance_indices irr 24 144 191 ltac:(lia)) as [I J].
 change (144+191) with 335 in I,J. rewrite I,J.
 exact (window_tail _ _ _ 47 191 (four_window n N T) ltac:(lia)).
Qed.
Local Opaque lin3e283_scheme.scheduled outputB lin3e283_scheme.rows_at lin3e41_tow.TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA.
