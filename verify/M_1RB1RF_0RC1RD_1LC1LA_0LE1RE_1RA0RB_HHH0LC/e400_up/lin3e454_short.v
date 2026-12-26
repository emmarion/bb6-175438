From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e137_cnt lin3e203_ret lin3e216_room lin3e221_loop lin3e228_two lin3e236_deposit lin3e236_fresh lin3e237_amount lin3e241_size lin3e243_affine lin3e243_range lin3e244_cap lin3e244_five lin3e245_fire lin3e245_window lin3e250_gaps lin3e251_action lin3e251_deposit lin3e251_loaded lin3e251_loop lin3e251_offer lin3e252_amount lin3e252_class lin3e253_transfer lin3e255_clock lin3e255_run lin3e256_join lin3e257_budget lin3e368_opening lin3e369_depth lin3e372_entry lin3e372_split lin3e374_dates lin3e377_date lin3e378_bounds lin3e378_refusal lin3e378_series lin3e378_visit lin3e380_budget lin3e380_return lin3e381_forms lin3e381_next lin3e381_reset lin3e382_date lin3e382_fund lin3e382_place lin3e382_renew lin3e383_gap lin3e383_test lin3e384_deficit lin3e385_balance lin3e385_gap lin3e38_up lin3e407_stack lin3e408_dv lin3e454_base lin3e454_early lin3e91_chain lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e255_clock lin3e221_loop lin3e255_run lin3e137_cnt lin3e369_depth lin3e203_ret lin3e216_room lin3e372_entry lin3e372_split lin3e368_opening lin3e374_dates lin3e257_budget lin3e241_size lin3e377_date lin3e256_join lin3e244_cap lin3e243_affine lin3e243_range lin3e378_visit lin3e378_series lin3e378_bounds lin3e245_window lin3e245_fire lin3e244_five lin3e237_amount lin3e378_refusal lin3e380_budget lin3e380_return lin3e250_gaps lin3e381_forms lin3e381_reset lin3e381_next lin3e251_loaded lin3e251_action lin3e251_deposit lin3e251_loop lin3e251_offer lin3e382_fund lin3e382_place lin3e382_date lin3e382_renew lin3e383_gap lin3e383_test lin3e384_deficit lin3e252_amount lin3e252_class lin3e253_transfer lin3e385_gap lin3e385_balance lin3e408_dv lin3e407_stack lin3e91_chain lin3e96_ind.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e228_two lin3e236_fresh lin3e236_deposit lin3e93_sweep lin3e454_base lin3e454_early.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Lres Fb1R.
Lemma bottom_is_six : Lres 3 (Fb1R 3)=bottomSix. Proof. unfold bottomSix. reflexivity. Qed.
Local Opaque bottomSix.
Definition at_edge31 n r v (P:nat -> side -> Prop) chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 16 in let i:=indexB irr 8 16 in let t:=waitB irr 8 16 in
 exists y tail R rs w c,
 let st:=rowAgain ka r v y in
 P y tail /\ tailRows irr tail=den R 0inf /\
 series3 ka r 14 /\ length rs=14 /\ length (rsOf st)=2 /\ digit st=0 /\
 c0 -[tm]->+ c /\ paired n irr k i t bottomSix R rs w (shift3 ka 5 r) st c /\
 DatedBoth n irr bottomSix R (specs ka 3) 8 twoMode 16 (brief st) c /\
 boundary n irr k i t bottomSix R 15 [freshL rs w;st] c /\
 exists x z dst,
 bothPresent x /\ digit z=3 /\ refused (specs ka 3) ka idx wait [x;z] /\
 c -[tm]->+ dst /\ c0 -[tm]->+ dst /\
 TowerBoth n irr (chunks/2) idx wait bottomSix R (specs ka 3) [x;z] dst.
Theorem at_next_refusal n r v P :
 let irr:=branch n in
 1<=n -> initialTests n -> at_entry16 n r v P ->
 at_edge31 n r v P (2*pairsB irr 8 31) (indexB irr 8 31) (waitB irr 8 31).
Proof.
 intros irr N Test (y & tail & R & rs & w & c & Pay & Rear & F & Len & Size & D & H & Pair & Clock).
 set (ka:=level n) in *. set (st:=rowAgain ka r v y) in *.
 set (k:=pairsB irr 8 16). set (i:=indexB irr 8 16). set (t:=waitB irr 8 16).
 destruct (guards16 n N Test) as (J & W).
 pose proof (proj2 (depth_refusal 7 3 n irr k i t bottomSix R rs w r 14 5 st c
   ltac:(lia) ltac:(change (15<16);lia) (proj2 Test) W ltac:(rewrite Len;lia)
   J F ltac:(rewrite Size;lia) ltac:(rewrite D;reflexivity) Pair)) as A.
 exists y,tail,R. exists rs,w,c.
 split;[exact Pay|]. split;[exact Rear|]. split;[exact F|]. split;[exact Len|].
 split;[exact Size|]. split;[exact D|]. split;[exact H|]. split;[exact Pair|].
 split;[exact Clock|]. split;[exact A|].
 destruct A as (xs & a & z & dst & Digit & (_ & Both & _) & _ & _ & _ & Run & End).
 eexists. exists z,dst. split;[exact Both|]. split;[exact Digit|].
 split;[exact (refused_pair _ _ _ _ _ _ _ Both Digit)|].
 split;[exact Run|]. split;[exact (progress_trans _ _ _ _ H Run)|].
 rewrite Nat.mul_comm,Nat.div_mul by lia. replace (pairsB irr 8 31) with (k+60) by (unfold k;destruct irr;reflexivity).
 replace (indexB irr 8 31) with (i+120) by (unfold i;destruct irr;reflexivity).
 replace (waitB irr 8 31) with (t+30) by (unfold t;destruct irr;reflexivity).
 exact End.
Qed.
Definition at_at32 n r (P:nat -> side -> Prop) e chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 exists y tail R xs h b ts w dst,
 let z:=fill3 ka r 5 xs y in let d:=shift3 ka 8 r in
 let st:=reset3 ka d (rsOf z) b in
 P y tail /\ tailRows irr tail=den R 0inf /\ series3 ka r 14 /\
 aligned3 ka (shift3 ka 5 r) (freshL xs y) /\
 length xs=2 /\ length ts=22 /\ length (rsOf st)=4 /\
 (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z b h /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 budget3 ka (last ts 0%Z)=shift3 ka 10 r /\
 c0 -[tm]->+ dst /\
 paired n irr (chunks/2) idx wait bottomSix (stored4 ka h R) ts w (shift3 ka 9 r) st dst /\
 DatedBoth n irr bottomSix (stored4 ka h R) (specs ka 3) 8 placedMode 32 (brief st) dst.
Theorem at_next_placement n r v (P:nat -> side -> Prop) e chunks idx wait :
 let ka:=level n in let irr:=branch n in
 1<=n -> initialTests n -> lifts3 ka 3 -> front4 ka+5<=e -> odd4 n<=e ->
 (forall y tail, P y tail -> (p4 e<=Z.of_nat y)%Z) ->
 at_edge31 n r v P chunks idx wait ->
 at_at32 n r P e (2*pairsB irr 8 32) (indexB irr 8 32) (waitB irr 8 32).
Proof.
 intros ka irr N Test G Gap Scale Money (y & tail & R & rs & w & c & Pay & Rear & F &
   Len & Size & D & H & Pair & Clock & Edge & _).
 fold ka irr in Size,Pair,Edge.
 unfold rowAgain in Size,Pair,Edge.
 rewrite reset_fresh3,Nat2N.id in Size,Pair,Edge.
 set (xs:=rebuilt3 ka (shift3 ka 4 r) (both3 ka r v)) in *.
 change (length xs=2) in Size.
 set (k:=pairsB irr 8 16) in *. set (i:=indexB irr 8 16) in *. set (t:=waitB irr 8 16) in *.
 destruct (place_refusal n irr k i t bottomSix R rs w r 14 5 xs y e c (proj2 Test) G
   (proj2 (guards16 n N Test)) ltac:(rewrite Len;lia) (room32 n N) F ltac:(rewrite Size;lia)
   Gap Scale (Money _ _ Pay) Pair Edge)
   as (h & b & ts & w' & dst & Bound & Issued & V & Price & Renew & M & S0a & Step & Next).
 rewrite Len in M. rewrite Size in S0a.
 replace (k+64) with (pairsB irr 8 32) in Next by (unfold k;destruct irr;reflexivity).
 replace (i+128) with (indexB irr 8 32) in Next by (unfold i;destruct irr;reflexivity).
 replace (t+32) with (waitB irr 8 32) in Next by (unfold t;destruct irr;reflexivity).
 exists y,tail,R,xs. exists h,b,ts,w',dst.
 split;[exact Pay|]. split;[exact Rear|]. split;[exact F|]. split;[exact (proj1 (proj2 (proj2 (proj2 (proj2 Pair)))))|]. split;[exact Size|].
 split;[exact M|]. split;[exact S0a|]. split;[exact Bound|]. split;[exact Issued|].
 split;[exact V|]. split;[exact Price|]. split;[exact Renew|]. split;[exact (progress_trans _ _ _ _ H Step)|].
 rewrite Nat.mul_comm,Nat.div_mul by lia.
 exact (conj Next (date32 n irr r bottomSix _ ts w' (fill3 ka r 5 xs y) b dst M S0a Next)).
Qed.
Definition at_at47 n r (P:nat -> side -> Prop) e chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 32 in let i:=indexB irr 8 32 in let t:=waitB irr 8 32 in
 exists y tail R xs h b ts w src,
 let z:=fill3 ka r 5 xs y in let d:=shift3 ka 8 r in
 let st:=reset3 ka d (rsOf z) b in let Rt:=stored4 ka h R in
 P y tail /\ tailRows irr tail=den R 0inf /\ series3 ka r 19 /\
 aligned3 ka (shift3 ka 5 r) (freshL xs y) /\
 length xs=2 /\ length ts=22 /\ length (rsOf st)=4 /\
 (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z b h /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 c0 -[tm]->+ src /\
 paired n irr k i t bottomSix Rt ts w (shift3 ka 9 r) st src /\
 DatedBoth n irr bottomSix Rt (specs ka 3) 8 placedMode 32 (brief st) src /\
 boundary n irr k i t bottomSix Rt 15 [freshL ts w;st] src /\
 exists x a dst, bothPresent x /\ digit a=3 /\ refused (specs ka 3) ka idx wait [x;a] /\
 src -[tm]->+ dst /\ c0 -[tm]->+ dst /\
 TowerBoth n irr (chunks/2) idx wait bottomSix Rt (specs ka 3) [x;a] dst.
Theorem at_after_placement n r P e :
 let irr:=branch n in
 1<=n -> initialTests n ->
 at_at32 n r P e (2*pairsB irr 8 32) (indexB irr 8 32) (waitB irr 8 32) ->
 at_at47 n r P e (2*pairsB irr 8 47) (indexB irr 8 47) (waitB irr 8 47).
Proof.
 intros irr N Test (y & tail & R & xs & h & b & ts & w & c & Pay & Rear & F & Al &
    X & Len & Size & Paid & Iss & V & Price & Renew & H & Pair & Clock).
 rewrite Nat.mul_comm,Nat.div_mul in Pair by lia.
 set (ka:=level n) in *. set (st:=reset3 ka (shift3 ka 8 r) (rsOf (fill3 ka r 5 xs y)) b) in *.
 set (k:=pairsB irr 8 32). set (i:=indexB irr 8 32). set (t:=waitB irr 8 32).
 destruct (guard32 n N Test) as (Count & W & D).
 pose proof Pair as (Ne & _ & _ & _ & _ & _ & A & _).
 pose proof (renew_series ka i t ts w r 9 14 72 9 ltac:(unfold ka,level;lia) Ne A W
    ltac:(rewrite Len;lia) ltac:(rewrite Len;exact D) Renew ltac:(lia) F) as Series.
 assert (J:2*(k+60)<=cntA (S n) irr) by (fold irr k in Count;lia).
 pose proof (proj2 (depth_refusal 7 3 n irr k i t bottomSix (stored4 ka h R) ts w r 19 9 st c
    ltac:(lia) ltac:(change (15<16);lia) (proj2 Test) (window_shrink _ _ _ _ 17 W ltac:(lia) ltac:(lia))
    ltac:(rewrite Len;lia) J Series ltac:(rewrite Size;lia) eq_refl Pair)) as E.
 exists y,tail,R,xs. exists h,b,ts,w,c.
 split;[exact Pay|]. split;[exact Rear|]. split;[exact Series|]. split;[exact Al|].
 split;[exact X|]. split;[exact Len|]. split;[exact Size|]. split;[exact Paid|].
 split;[exact Iss|]. split;[exact V|]. split;[exact Price|]. split;[exact H|].
 split;[exact Pair|]. split;[exact Clock|]. split;[exact E|].
 destruct E as (us & a & z & dst & Digit & (_ & Both & _) & _ & _ & _ & Run & End).
 eexists. exists z,dst. split;[exact Both|]. split;[exact Digit|].
 split;[exact (refused_pair _ _ _ _ _ _ _ Both Digit)|].
 split;[exact Run|]. split;[exact (progress_trans _ _ _ _ H Run)|].
 rewrite Nat.mul_comm,Nat.div_mul by lia.
 replace (pairsB irr 8 47) with (k+60) by (unfold k;destruct irr;reflexivity).
 replace (indexB irr 8 47) with (i+120) by (unfold i;destruct irr;reflexivity).
 replace (waitB irr 8 47) with (t+30) by (unfold t;destruct irr;reflexivity).
 exact End.
Qed.
Definition at_tested47 n r (Q:nat -> Prop) (P:nat -> side -> Prop) e chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 32 in let i:=indexB irr 8 32 in let t:=waitB irr 8 32 in
 exists y tail R xs h b ts w src,
 let z:=fill3 ka r 5 xs y in let d:=shift3 ka 8 r in
 let st:=reset3 ka d (rsOf z) b in let Rt:=stored4 ka h R in
 Q h /\ P y tail /\ tailRows irr tail=den R 0inf /\ series3 ka r 19 /\
 aligned3 ka (shift3 ka 5 r) (freshL xs y) /\
 length xs=2 /\ length ts=22 /\ length (rsOf st)=4 /\
 (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z b h /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 c0 -[tm]->+ src /\
 paired n irr k i t bottomSix Rt ts w (shift3 ka 9 r) st src /\
 DatedBoth n irr bottomSix Rt (specs ka 3) 8 placedMode 32 (brief st) src /\
 boundary n irr k i t bottomSix Rt 15 [freshL ts w;st] src /\
 exists x a dst, bothPresent x /\ digit a=3 /\ refused (specs ka 3) ka idx wait [x;a] /\
 src -[tm]->+ dst /\ c0 -[tm]->+ dst /\
 TowerBoth n irr (chunks/2) idx wait bottomSix Rt (specs ka 3) [x;a] dst.
Theorem at_test_gap n r (Q:nat->Prop) (P:nat->side->Prop) e chunks idx wait :
 let ka:=level n in
 (forall y tail h,
    P y tail -> (p4 e<=3*Z.of_nat h)%Z ->
    (Z.of_nat h<=Z.of_nat y+32*p4 (front3 ka))%Z -> Q h) ->
 at_at47 n r P e chunks idx wait -> at_tested47 n r Q P e chunks idx wait.
Proof.
 intros ka Test (y & tail & R & xs & h & b & ts & w & src &
    Pay & Rear & F & Al & Len & M & Size & Paid & Iss & Rest).
 pose proof (placed_ceiling ka r 5 xs y 19 _ b h ltac:(unfold ka,level;lia)
    F ltac:(rewrite Len;lia) Al Iss) as Cap.
 exists y,tail,R,xs. exists h,b,ts,w,src.
 split;[exact (Test _ _ _ Pay Paid Cap)|].
 split;[exact Pay|]. split;[exact Rear|]. split;[exact F|]. split;[exact Al|].
 split;[exact Len|]. split;[exact M|]. split;[exact Size|]. split;[exact Paid|].
 exact (conj Iss Rest).
Qed.
Definition at_shortEntry_tag n tail lim (room:Z) :=
 let ka:=level n in let irr:=branch n in let r:=seedBalance n in
 let k:=pairsB irr 8 32 in let i:=indexB irr 8 32 in let t:=waitB irr 8 32 in
 exists R xs a rs y v h f src,
 let st:=freshL xs a in let Rt:=stored4 ka h R in
 mk6 *> end_train (exitHeight n) f tail=den R 0inf /\ tagged lim room f /\
 length xs=4 /\ length rs=22 /\ series3 ka r 19 /\
 syncedAt ka xs a v /\ allows4 ka v /\
 (p4 (odd4 n)<=Z.of_nat a)%Z /\ paidGap n h /\
 belowRow ka (exitHeight n) h /\
 c0 -[tm]->+ src /\
 paired n irr k i t bottomSix Rt rs y (shift3 ka 9 r) st src /\
 boundary n irr k i t bottomSix Rt 15 [freshL rs y;st] src.
Theorem at_prepare_short_tag n tail lim b room :
 let ka:=level n in let irr:=branch n in let e:=exitHeight n in
 branch n=false -> ka<=38 -> lifts3 ka 3 ->
 tagged lim (room+power e) b ->
 at_tested47 n (seedBalance n) (belowRow ka e) (smallDv_tag n b tail) e
   (2*pairsB irr 8 47) (indexB irr 8 47) (waitB irr 8 47) ->
 at_shortEntry_tag n tail lim room.
Proof.
 intros ka irr e Br K W Extra
   (y & rear & R & xs & h & a & ts & w & c &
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
 exists R,us,(N.to_nat a),ts,w. exists (budget4 ka (last xs 0%Z)),h,f,c.
 split;[unfold irr in Rear;rewrite Br in Rear;exact Rear|].
 split;[fold e in Far;unfold tagged in *;clear - Far Extra Same;lia|].
 split;[exact Size|]. split;[exact M|]. split;[exact F|].
 split;[exact Sync|]. split;[exact Ok|]. split;[exact Price|].
 split;[exact (gap_regular n h Br Paid (proj1 (proj1 Bad)))|].
 exact (conj Bad (conj Run (conj Pair Edge))).
Qed.
Theorem at_supply_at_refusal_tag n tail lim extra :
 let ka:=level n in let irr:=branch n in let e:=exitHeight n in
 1<=n -> branch n=false -> ka<=38 -> initialTests n -> lifts3 ka 3 ->
 at_retained_tag n tail lim extra -> at_shortEntry_tag n tail lim extra.
Proof.
 intros ka irr e N Br K Test L (b & v & Paid & E).
 refine (at_prepare_short_tag n tail lim b extra Br K L _ _).
 - unfold tagged in *. unfold savedBill in Paid. pose proof (power_nonnegative (exitHeight n)). lia.
 - refine (at_test_gap _ _ _ _ _ _ _ _ _ _).
   + intros y t h (Y & _) _ Cap. exact (below_threshold n y h (regular_below n Br) Y Cap).
   + apply at_after_placement;[exact N|exact Test|].
     pose proof (at_next_refusal n _ _ _ N Test E) as Edge.
     refine (at_next_placement n _ v _ _ _ _ _ N Test L (proj1 (regular_price n))
       (proj2 (regular_price n)) _ Edge).
     intros y r (_ & f & V & _ & B & _).
     exact (Z.le_trans _ _ _ (compare_p4 _ _ (Nat.le_succ_diag_r _)) B).
Qed.
Local Opaque lin3e386_fund.returnReserve lin3e407_relay.firstRelay_tag at_shortEntry_tag p4 lin3e386_fund.returnSize.
