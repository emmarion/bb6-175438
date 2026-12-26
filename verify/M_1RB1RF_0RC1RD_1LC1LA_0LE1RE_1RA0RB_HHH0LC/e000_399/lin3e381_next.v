From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e221_loop lin3e228_loop lin3e228_two lin3e236_fresh lin3e243_affine lin3e243_range lin3e255_clock lin3e255_run lin3e256_join lin3e257_budget lin3e368_opening lin3e369_depth lin3e372_entry lin3e372_split lin3e374_dates lin3e377_date lin3e378_refusal lin3e378_series lin3e378_visit lin3e381_date lin3e381_forms lin3e381_guards lin3e381_reset lin3e38_up lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e255_clock lin3e221_loop lin3e255_run lin3e38_up lin3e137_cnt lin3e369_depth lin3e228_two lin3r_rules lin3e372_entry lin3e372_split lin3e368_opening lin3e374_dates lin3e236_fresh lin3e257_budget lin3e377_date lin3e256_join lin3e243_affine lin3e243_range lin3e378_visit lin3e378_series lin3e378_refusal.
Import ListNotations.
From L3 Require Import lin3e381_forms lin3e381_reset lin3e381_date lin3e381_guards.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition edge31 n r v (P:nat -> side -> Prop) chunks idx wait :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 16 in let i:=indexB irr 8 16 in let t:=waitB irr 8 16 in
 exists y tail R l rs w c,
 let st:=rowAgain ka r v y in
 P y tail /\ tailRows irr tail=den R 0inf /\
 series3 ka r 14 /\ length rs=14 /\ length (rsOf st)=2 /\ digit st=0 /\
 c0 -[tm]->+ c /\ paired n irr k i t l R rs w (shift3 ka 5 r) st c /\
 DatedBoth n irr l R (specs ka 3) 8 twoMode 16 (brief st) c /\
 boundary n irr k i t l R 15 [freshL rs w;st] c /\
 exists x z dst,
 bothPresent x /\ digit z=3 /\ refused (specs ka 3) ka idx wait [x;z] /\
 c -[tm]->+ dst /\ c0 -[tm]->+ dst /\
 TowerBoth n irr (chunks/2) idx wait l R (specs ka 3) [x;z] dst.
Lemma guards16 n :
 let ka:=level n in let irr:=branch n in
 1<=n -> initialTests n ->
 2*(pairsB irr 8 16+60)<=cntA (S n) irr /\
 window ka (indexB irr 8 16) (waitB irr 8 16) 17.
Proof.
 intros ka irr N Test.
 destruct (return_guards n N Test) as (_ & Count & _ & W & _).
 fold ka irr in Count,W.
 pose proof (window_tail _ _ _ 17 16 W ltac:(lia)) as W'.
 destruct irr;exact (conj Count W').
Qed.
Local Opaque path lin3e41_tow.TInv lin3e369_relay.RelayAt lin3e228_free.Aligned lin3e227_relay.balanceAt rowAgain.
Theorem next_refusal n r v P :
 let irr:=branch n in
 1<=n -> initialTests n -> entry16 n r v P ->
 edge31 n r v P (2*pairsB irr 8 31) (indexB irr 8 31) (waitB irr 8 31).
Proof.
 intros irr N Test (y & tail & R & l & rs & w & c & Pay & Rear & F & Len & Size & D & H & Pair & Clock).
 set (ka:=level n) in *. set (st:=rowAgain ka r v y) in *.
 set (k:=pairsB irr 8 16). set (i:=indexB irr 8 16). set (t:=waitB irr 8 16).
 destruct (guards16 n N Test) as (J & W).
 pose proof (proj2 (depth_refusal 7 3 n irr k i t l R rs w r 14 5 st c
   ltac:(lia) ltac:(change (15<16);lia) (proj2 Test) W ltac:(rewrite Len;lia)
   J F ltac:(rewrite Size;lia) ltac:(rewrite D;reflexivity) Pair)) as A.
 exists y,tail,R,l. exists rs,w,c.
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
