From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e203_ret lin3e216_room lin3e221_loop lin3e236_fresh lin3e241_size lin3e243_affine lin3e243_range lin3e245_window lin3e251_action lin3e251_loaded lin3e251_loop lin3e252_amount lin3e252_class lin3e253_transfer lin3e368_opening lin3e374_dates lin3e378_bounds lin3e378_refusal lin3e378_visit lin3e380_budget lin3e382_fund lin3e383_test lin3e385_balance lin3e385_gap lin3e407_stack lin3e408_dv lin3e93_sweep lin3r_rules.
From L3 Require Import lin3e383_test.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e203_ret lin3e216_room lin3r_rules lin3e368_opening lin3e374_dates lin3e236_fresh lin3e241_size lin3e243_affine lin3e243_range lin3e378_visit lin3e378_bounds lin3e245_window lin3e378_refusal lin3e380_budget lin3e251_loaded lin3e251_action lin3e251_loop.
Import ListNotations.
From L3 Require Import lin3e382_fund lin3e252_amount lin3e252_class lin3e253_transfer lin3e385_gap lin3e385_balance lin3e408_dv lin3e407_stack lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shortEntry_tag n tail lim (room:Z) :=
 let ka:=level n in let irr:=branch n in let r:=seedBalance n in
 let k:=pairsB irr 8 32 in let i:=indexB irr 8 32 in let t:=waitB irr 8 32 in
 exists l R xs a rs y v h f src,
 let st:=freshL xs a in let Rt:=stored4 ka h R in
 mk6 *> end_train (exitHeight n) f tail=den R 0inf /\ tagged lim room f /\
 length xs=4 /\ length rs=22 /\ series3 ka r 19 /\
 syncedAt ka xs a v /\ allows4 ka v /\
 (p4 (odd4 n)<=Z.of_nat a)%Z /\ paidGap n h /\
 belowRow ka (exitHeight n) h /\
 c0 -[tm]->+ src /\
 paired n irr k i t l Rt rs y (shift3 ka 9 r) st src /\
 boundary n irr k i t l Rt 15 [freshL rs y;st] src.
Local Opaque power p4 lin3e137_cnt.cntA lin3e35_kap.P0K lin3e35_kap.PK shift3 lin3e255_run.path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt.
Theorem prepare_short_tag n tail lim b room :
 let ka:=level n in let irr:=branch n in let e:=exitHeight n in
 branch n=false -> ka<=38 -> lifts3 ka 3 ->
 tagged lim (room+power e) b ->
 tested47 n (seedBalance n) (belowRow ka e) (smallDv_tag n b tail) e
   (2*pairsB irr 8 47) (indexB irr 8 47) (waitB irr 8 47) ->
 shortEntry_tag n tail lim room.
Proof.
 intros ka irr e Br K W Extra
   (y & rear & R & l & xs & h & a & ts & w & c &
    Bad & (_ & f & V & -> & Money & Far & _ & Same) & Rear & F & Al & Len & M &
    Size & Paid & Iss & _ & Price & Run & Pair & _ & Edge & _).
 set (r:=seedBalance n) in *.
 fold ka irr e in Bad,Rear,F,Al,Size,Paid,Iss,Pair,Edge.
 assert (X:xs<>[]) by (intro E;rewrite E in Len;discriminate).
 assert (Y:(p4 (odd4 n)<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact Money]. apply compare_p4. pose proof (proj2 (regular_price n)). lia. }
 destruct (placed_balance n r 19 5 xs y a h X ltac:(lia) ltac:(lia) ltac:(lia) F W Al Y Iss)
   as (Ok & Sync).
 rewrite reset_fresh3 in Size,Pair,Edge.
 set (us:=rebuilt3 ka (shift3 ka 8 r) (fill3 ka r 5 xs y)) in *.
 change (length us=4) in Size.
 exists l,R,us,(N.to_nat a),ts,w. exists (budget4 ka (last xs 0%Z)),h,f,c.
 split;[unfold irr in Rear;rewrite Br in Rear;exact Rear|].
 split;[fold e in Far;unfold tagged in *;clear - Far Extra Same;lia|].
 split;[exact Size|]. split;[exact M|]. split;[exact F|].
 split;[exact Sync|]. split;[exact Ok|]. split;[exact Price|].
 split;[exact (gap_regular n h Br Paid (proj1 (proj1 Bad)))|].
 exact (conj Bad (conj Run (conj Pair Edge))).
Qed.
