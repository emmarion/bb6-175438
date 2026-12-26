From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e25_body lin3e241_size lin3e256_join lin3e243_affine lin3e243_range lin3e378_visit lin3e378_bounds lin3e237_amount lin3e380_budget lin3e380_return lin3e382_renew lin3e252_class lin3e253_transfer lin3e382_date lin3e386_fund lin3e386_cross lin3e386_offer lin3e407_stack lin3e408_date.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e93_sweep lin3e221_loop lin3e245_fire lin3e262_seed lin3e368_opening lin3e257_budget lin3e390_depth lin3e203_ret lin3e359_return lin3e245_window lin3e255_run lin3e374_dates lin3e372_entry lin3e388_link lin3e389_date lin3e390_edge lin3e390_guard lin3e391_range lin3e391_credit lin3e391_front lin3e391_test lin3e267_law lin3e272_lift lin3e273_local lin3e391_column lin3e392_tune lin3e392_block lin3e393_stop lin3e393_last lin3e398_chain lin3e408_train lin3e454_base lin3e454_short.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
Definition at_afterShort_tag n tail lim chunks idx wait :=
 let ka:=level n in let irr:=branch n in let r:=seedBalance n in
 exists R ts w xs b v h f dst,
 let st:=freshL xs (N.to_nat b) in
 recovered n v h f tail R /\ tagged lim (returnReserve n) f /\
 allows4 ka v /\ syncedAt ka xs (N.to_nat b) (update4 ka v) /\
 length ts=30 /\ length xs=6 /\ series3 ka r 19 /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 budget3 ka (last ts 0%Z)=shift3 ka 14 r /\
 c0 -[tm]->+ dst /\
 paired n irr (chunks/2) idx wait bottomSix R ts w (shift3 ka 13 r) st dst /\
 DatedBoth n irr bottomSix R (specs ka 3) 8 placedMode 48 (brief st) dst.
Theorem at_short_return_tag n tail lim :
 let ka:=level n in let irr:=branch n in
 1<=n -> branch n=false -> Fin tail -> initialTests n -> lifts3 ka 3 ->
 at_shortEntry_tag n tail lim (returnReserve n) ->
 at_afterShort_tag n tail lim (2*pairsB irr 8 48) (indexB irr 8 48) (waitB irr 8 48).
Proof.
 intros ka irr N Br FinR Test G
    (R & xs & a & rs & y & v & h & f & c & Rear & Pay & Len & M & F &
     Sync & Ok & Price & Gap & Bad & Run & Pair & Edge).
 set (r:=seedBalance n) in *. set (k:=pairsB irr 8 32) in *.
 set (i:=indexB irr 8 32) in *. set (t:=waitB irr 8 32) in *.
 fold ka irr k i t in Pair,Edge.
 pose proof Pair as (_ & _ & _ & _ & Al & _).
 destruct (guard32 n N Test) as (Count & W & _). fold irr k in Count.
 assert (X:xs<>[]) by (intro E;rewrite E in Len;discriminate).
 assert (Paid:(power (returnSize n)<=Z.of_nat f)%Z)
    by (unfold tagged,returnReserve in Pay;pose proof (power_nonnegative (returnSize n));lia).
 pose proof (offer_short n r 19 9 xs a v h R f tail Br FinR Gap Ok Rear Paid X F ltac:(lia) Al Sync) as Offer.
 destruct (carry_refusal n irr k i t bottomSix _ rs y r 19 9 xs a c
    (fun ys b Rt=>recovered n v h f tail Rt /\ syncedAt ka ys (N.to_nat b) (update4 ka v))
    (proj2 Test) G (window_shrink _ _ _ _ 17 W ltac:(lia) ltac:(lia))
    ltac:(lia) Count F ltac:(lia) Price Pair Edge Offer)
   as (us & b & ts & w & Rt & dst & (Size & Keep & Syn) & V & P & Renew & L & Step & Next).
 rewrite M in L. rewrite Len in Size.
 replace (k+64) with (pairsB irr 8 48) in Next by (unfold k;destruct irr;reflexivity).
 replace (i+128) with (indexB irr 8 48) in Next by (unfold i;destruct irr;reflexivity).
 replace (t+32) with (waitB irr 8 48) in Next by (unfold t;destruct irr;reflexivity).
 exists Rt,ts,w,us,b. exists v,h,f,dst.
 split;[exact Keep|]. split;[exact Pay|]. split;[exact Ok|]. split;[exact Syn|].
 split;[exact L|]. split;[exact Size|]. split;[exact F|]. split;[exact V|].
 split;[exact P|]. split;[exact Renew|]. split;[exact (progress_trans _ _ _ _ Run Step)|].
 rewrite Nat.mul_comm,Nat.div_mul by lia.
 exact (conj Next (cap_date48 n irr r bottomSix Rt ts w us _ dst L Size Next)).
Qed.
Definition at_fundedEnd_tag n k tail lim chunks idx wait :=
 let ka:=level n in let irr:=branch n in let e:=returnSize n in
 let D:=highTable ka in let ds:=threeD ka 3 in
 let r:=remB ka irr 8 111 in
 chunks=2*pairsB irr 8 111 /\ idx=indexB irr 8 111 /\ wait=waitB irr 8 111 /\
 first_request ds (D 3) highMode 48 63 /\
 exists R y b dst,
 let out:=outputB 2 D ka irr highMode 8 48 (empty_fields y) 63 in
 mk6 *> trainE e b tail=den R 0inf /\
 (p4 (S e)<=Z.of_nat y<=16*p4 e /\ tagged lim (power e) b)%Z /\
 short_column 2 D highMode 111 r e out /\
 payable (tuned ka k) (column_input 2 D highMode 111 r) out /\
 c0 -[tm]->+ dst /\ at_request n irr bottomSix R ds 8 highMode 111 out dst.
Theorem at_from_funded_tag n k tail lim :
 let ka:=level n in let irr:=branch n in
 1<=n -> branch n=false -> initialTests n -> lifts3 ka 3 ->
 frozenLifts (contactWidth ka) (ka+9) k (lin3e267_law.target ka 1) ->
 at_afterShort_tag n tail lim (2*pairsB irr 8 48) (indexB irr 8 48) (waitB irr 8 48) ->
 at_fundedEnd_tag n k tail lim (2*pairsB irr 8 111) (indexB irr 8 111) (waitB irr 8 111).
Proof.
 intros ka irr N Br Test Lift Gate (Rt & ts & w & xs & b & v & h & f & src &
    (a & g & R & -> & Info & Pre & Rear & Low & Val & Far & EqG) & Bill & Ok & Sync &
    Len & Size & _ & _ & _ & _ & Run & Pair & _).
 rewrite Nat.mul_comm,Nat.div_mul in Pair by lia.
 assert (X:xs<>[]) by (intro E;rewrite E in Size;discriminate).
 pose proof (attach n irr _ _ _ bottomSix R ts w xs b v a _ src 3 X Sync Ok Pre Pair) as Start.
 pose proof (early_clock n irr bottomSix R ts w xs (N.to_nat b) a src Len Size Start) as Date.
 pose proof (window_shrink _ _ _ _ 75 (long_window n N Test) ltac:(lia) ltac:(lia)) as W.
 assert (Y:(p4 (S (returnSize n))<=Z.of_nat a<=16*p4 (returnSize n))%Z).
 { split;[exact Low|]. rewrite Val. exact (token_cap _ _ _ Br Ok Info). }
 destruct (one_block n irr bottomSix R a src Br (proj2 Test) Lift W Y Run Date)
   as (Early & Guard & dst & Path & End).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact Early|].
 pose proof (debt_nonnegative (highQ n) (exitHeight n) _ (high_scale n Br)
   (proj2 (proj1 Info))) as Pos.
 exists R,a,g,dst.
 split;[exact Rear|]. split;[split;[exact Y|pose proof (same_dv _ _ _ _ _ _ EqG) as Same;unfold tagged in *;unfold returnReserve in Bill;unfold returnSize in Far,EqG,Bill |- *;clear - Far Bill EqG Pos Same;lia]|].
 split;[exact Guard|]. split;[|exact (conj Path End)].
 exact (block_payment n irr bottomSix R a src k Br (proj2 Test) Lift Gate W Y Date).
Qed.
Definition at_shortPath_tag n k tail lim chunks idx wait :=
 let ka:=level n in let irr:=branch n in let e:=returnSize n in
 let D:=highTable ka in let ds:=threeD ka 3 in
 let r:=remB ka irr 8 111 in
 chunks=2*pairsB irr 8 111 /\ idx=indexB irr 8 111 /\ wait=waitB irr 8 111 /\
 first_request ds (D 3) highMode 48 63 /\
 exists R y b src dst,
 let out:=outputB 2 D ka irr highMode 8 48 (empty_fields y) 63 in
 mk6 *> trainE e b tail=den R 0inf /\
 (p4 (S e)<=Z.of_nat y<=16*p4 e /\ tagged lim (power e) b)%Z /\
 short_column 2 D highMode 111 r e out /\
 payable (tuned ka k) (column_input 2 D highMode 111 r) out /\
 c0 -[tm]->+ src /\ at_request n irr bottomSix R ds 8 highMode 111 out src /\
 src -[tm]->+ dst /\ short_at n irr bottomSix R ds 8 highMode 111 out dst.
Theorem at_pass_request_tag n k tail lim chunks idx wait :
 let ka:=level n in
 initialTests n -> lifts3 ka 3 ->
 at_fundedEnd_tag n k tail lim chunks idx wait -> at_shortPath_tag n k tail lim chunks idx wait.
Proof.
 intros ka Test L (A & B & C & First & R & y & b & src & Rear & Cap & Short & Pay & Run & At).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 Short) as Fit. pose proof (proj2 (proj2 (proj2 Short))) as Last.
 pose proof (tuned_stop ka k _ _ Last Pay) as End.
 destruct (short_request 2 n (branch n) bottomSix R 3 (ka+7) (ka+8) 3 0 0 0 8 highMode 111
   _ src (sizes_ok ka 3 3 K) (high_uniform ka K (proj2 Test) L)
   (call111 _ _ _ _) Fit End (proj1 At)) as [dst [Path Stop]].
 split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact First|].
 exists R,y,b,src,dst.
 exact (conj Rear (conj Cap (conj Short (conj Pay (conj Run (conj At (conj Path Stop))))))).
Qed.
