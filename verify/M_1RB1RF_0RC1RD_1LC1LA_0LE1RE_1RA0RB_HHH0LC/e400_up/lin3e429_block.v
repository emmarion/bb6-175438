From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e245_window lin3e251_deposit lin3e257_budget lin3e261_birth lin3e267_law lin3e272_lift lin3e281_clear lin3e292_room lin3e368_opening lin3e372_entry lin3e374_dates lin3e386_fund lin3e388_link lin3e390_depth lin3e390_edge lin3e390_guard lin3e394_scale lin3e401_scale lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e420_room lin3e423_amount lin3e423_block lin3e427_room lin3e428_rows lin3e428_six lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e251_deposit lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e390_depth lin3e245_window lin3e372_entry lin3e388_link lin3e390_edge lin3e390_guard lin3e267_law lin3e272_lift lin3e394_scale lin3e401_scale lin3e409_rows lin3e374_dates lin3e281_clear lin3e20_zone lin3e261_birth lin3e419_tune lin3e420_clock lin3e420_room lin3e423_amount lin3e423_block lin3e427_room lin3e428_six lin3e428_rows lin3e292_room.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bare_separation n p w :
 let ka:=level n in let D:=payTable ka w in
 let h:=height (threeD ka 3) (returnSize n) p in
 branch n=false -> far_scale (acrossSize n) p ->
 separation (S (Pnx (dP (D 3)))) (h-2).
Proof.
 intros ka D h Br Scale. set (P:=Pnx (front4 ka)).
 pose proof (return_separation n p Br Scale) as T.
 change (P+P+7<=h /\ h+3<=Pnx P) in T.
 change (separation (S (Pnx P)) (h-2)).
 assert (L:8<=P) by (unfold P,Pnx;lia). unfold separation,Pnx in *. lia.
Qed.
Definition capped_request n p w chunks idx wait :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 chunks=2*pairsB irr 24 591 /\ idx=indexB irr 24 591 /\ wait=waitB irr 24 591 /\
 first_request ds (D 4) fourMode 336 255 /\
 exists l R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 offer_band h u /\ capped_bare ds h v R /\
 DatedBoth n irr l R ds 24 fourMode 336 top src /\ c0 -[tm]->+ src /\
 c0 -[tm]->+ dst /\ at_request n irr l R ds 24 fourMode 591 out dst.
Local Opaque lin3e283_scheme.scheduled outputB lin3e283_scheme.rows_at TInv lin3e227_relay.balanceAt lin3e137_cnt.cntA.
Theorem capped_block n p w ch i t :
 let ka:=level n in let irr:=branch n in
 2<=n -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 bounded_date n p w ch i t ->
 capped_request n p w (2*pairsB irr 24 591) (indexB irr 24 591) (waitB irr 24 591).
Proof.
 intros ka irr N Test M Gate (_ & _ & _ & l & R & v & u & src & Offer & Train & Path & Start).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (bare_window n N Test) as W. set (D:=payTable ka w).
 destruct bare_clock as (Clock & Cover & _).
 destruct (priced_request 3 n irr l R 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
   24 fourMode 336 _ src 96 255 12200%Z c0 ltac:(lia)
   (four_ready ka w K) (four_uniform ka w K (proj2 Test) M Gate) Clock
   (call591 (D 0) (D 1) (D 2) (D 3) (D 4)) Cover ltac:(lia) ltac:(lia) W
   (span_room n irr 24 336 350 255 W ltac:(lia)) Path Start) as (First & dst & Run & At).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact First|].
 exists l,R,v,u,src,dst. exact (conj Offer (conj Train (conj Start (conj Path (conj Run At))))).
Qed.
Local Opaque bounded_date.
