From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e221_loop lin3e228_two lin3e236_fresh lin3e241_size lin3e243_affine lin3e243_range lin3e244_cap lin3e245_fire lin3e250_gaps lin3e251_action lin3e251_loaded lin3e251_offer lin3e255_clock lin3e255_run lin3e256_join lin3e257_budget lin3e368_opening lin3e369_depth lin3e372_entry lin3e372_split lin3e374_dates lin3e378_refusal lin3e378_series lin3e378_visit lin3e381_forms lin3e382_date lin3e382_renew lin3e38_up lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_clock lin3e221_loop lin3e255_run lin3e38_up lin3e137_cnt lin3e369_depth lin3e228_two lin3r_rules lin3e372_entry lin3e372_split lin3e368_opening lin3e374_dates lin3e236_fresh lin3e257_budget lin3e241_size lin3e256_join lin3e244_cap lin3e243_affine lin3e243_range lin3e378_visit lin3e378_series lin3e245_fire lin3e378_refusal lin3e250_gaps lin3e381_forms lin3e251_loaded lin3e251_action lin3e251_offer.
Import ListNotations.
From L3 Require Import lin3e382_date lin3e382_renew lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition at47 n r (P:nat -> side -> Prop) e chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 32 in let i:=indexB irr 8 32 in let t:=waitB irr 8 32 in
 exists y tail R l xs h b ts w src,
 let z:=fill3 ka r 5 xs y in let d:=shift3 ka 8 r in
 let st:=reset3 ka d (rsOf z) b in let Rt:=stored4 ka h R in
 P y tail /\ tailRows irr tail=den R 0inf /\ series3 ka r 19 /\
 aligned3 ka (shift3 ka 5 r) (freshL xs y) /\
 length xs=2 /\ length ts=22 /\ length (rsOf st)=4 /\
 (p4 e<=3*Z.of_nat h)%Z /\ issued4 ka d z b h /\
 (p4 (fourthSize ka)<=2*Z.of_N (b-2))%Z /\
 (p4 (odd4 n)<=Z.of_nat (N.to_nat b))%Z /\
 c0 -[tm]->+ src /\
 paired n irr k i t l Rt ts w (shift3 ka 9 r) st src /\
 DatedBoth n irr l Rt (specs ka 3) 8 placedMode 32 (brief st) src /\
 boundary n irr k i t l Rt 15 [freshL ts w;st] src /\
 exists x a dst, bothPresent x /\ digit a=3 /\ refused (specs ka 3) ka idx wait [x;a] /\
 src -[tm]->+ dst /\ c0 -[tm]->+ dst /\
 TowerBoth n irr (chunks/2) idx wait l Rt (specs ka 3) [x;a] dst.
Local Opaque path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt shift3.
Theorem after_placement n r P e :
 let irr:=branch n in
 1<=n -> initialTests n ->
 at32 n r P e (2*pairsB irr 8 32) (indexB irr 8 32) (waitB irr 8 32) ->
 at47 n r P e (2*pairsB irr 8 47) (indexB irr 8 47) (waitB irr 8 47).
Proof.
 intros irr N Test (y & tail & R & l & xs & h & b & ts & w & c & Pay & Rear & F & Al &
    X & Len & Size & Paid & Iss & V & Price & Renew & H & Pair & Clock).
 rewrite Nat.mul_comm,Nat.div_mul in Pair by lia.
 set (ka:=level n) in *. set (st:=reset3 ka (shift3 ka 8 r) (rsOf (fill3 ka r 5 xs y)) b) in *.
 set (k:=pairsB irr 8 32). set (i:=indexB irr 8 32). set (t:=waitB irr 8 32).
 destruct (guard32 n N Test) as (Count & W & D).
 pose proof Pair as (Ne & _ & _ & _ & _ & _ & A & _).
 pose proof (renew_series ka i t ts w r 9 14 72 9 ltac:(unfold ka,level;lia) Ne A W
    ltac:(rewrite Len;lia) ltac:(rewrite Len;exact D) Renew ltac:(lia) F) as Series.
 assert (J:2*(k+60)<=cntA (S n) irr) by (fold irr k in Count;lia).
 pose proof (proj2 (depth_refusal 7 3 n irr k i t l (stored4 ka h R) ts w r 19 9 st c
    ltac:(lia) ltac:(change (15<16);lia) (proj2 Test) (window_shrink _ _ _ _ 17 W ltac:(lia) ltac:(lia))
    ltac:(rewrite Len;lia) J Series ltac:(rewrite Size;lia) eq_refl Pair)) as E.
 exists y,tail,R,l,xs. exists h,b,ts,w,c.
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
