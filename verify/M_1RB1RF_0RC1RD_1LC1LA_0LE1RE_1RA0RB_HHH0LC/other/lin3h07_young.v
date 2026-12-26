From BusyCoq Require BB62 Helper TM.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3h05_origin.
Local Open Scope Z_scope.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3w_wipe lin3e610_place.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e227_relay lin3e369_depth lin3e369_relay lin3e368_origin lin3e92_crossz lin3e223_cycle lin3e221_loop lin3e36_res lin3e137_cnt lin3e96_ind lin3e506_move lin3e502_tower lin3e221_blocks lin3e223_eight lin3e224_rear lin3e360_open lin3e36_resK lin3e508_gate lin3e509_merge lin3e506_cycle lin3e494_front lin3e510_size lin3e514_gate lin3e221_next lin3e224_class lin3e525_young lin3e500_amount lin3e223_return lin3e224_margin lin3e228_loop lin3e577_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition first_dateT ka := first_dateO true ka.
Lemma correct_dateT ka Q : first_dateT ka<=Q <-> ka<=17+8*Q.
Proof. unfold first_dateT. rewrite correct_dateO. cbn [origin]. lia. Qed.
Definition matureT n Fb Q r c :=
 RelayAt n true (16+4*Q) (17+8*Q) (2+2*Q) (Lres (S n) Fb) r c.
Definition freeAtT n Fb R Q z c :=
 let ka:=level n in let r:=denZ (upperP ka) z R in
 if Q <? first_dateT ka then young n Fb (17+8*Q) (2+2*Q) r c
 else matureT n Fb Q r c.
Definition freeLeftT n Fb Q :=
 let ka:=level n in let i:=17+8*Q in let t:=2+2*Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 if Q <? first_dateT ka then ls (from_index (S n) Fb (i+16)) (btoks (stripe ka b a))
 else ls (restAt ka true (cntA (S n) true) (16+4*Q) (Lres (S n) Fb)) (btoks (blocks ka b a)).
Definition resetRoomT ka Q := 20<=ka /\ 17+4*Q<=2*ka /\ 1<=Q.
Lemma date_gatesT n Q :
 let ka:=level n in 20<=ka -> 2*Q<=ka+2 -> first_dateT ka<=Q ->
 let i:=17+8*Q in let t:=2+2*Q in
 i0K ka+4<=firstIndex true (16+4*Q) /\ 2*(16+4*Q)<=cntA (S n) true /\
 relayIndex true (16+4*Q) i /\ gates ka i t /\ gates ka (nextEight i) (twoExtra t).
Proof.
 intros ka K H D i t. apply correct_dateT in D.
 assert (B:window ka i t 5).
 { pose proof (pK_big ka ltac:(lia)). unfold window,largeExp,margin,smallIndex,i,t. lia. }
 pose proof (window_checks ka i t 5 ltac:(lia) B) as C.
 split;[unfold firstIndex,lin3e368_origin.origin,i0K;pose proof (Nat.Div0.mul_div_le ka 2);lia|].
 split;[pose proof (kL_ge (S n));unfold cntA;unfold ka,level in *;destruct (Nat.even (S n));lia|].
 split;[unfold relayIndex,firstIndex,lin3e368_origin.origin,i;lia|].
 split.
 - pose proof (proj1 (C 0 ltac:(lia))) as A. rewrite !Nat.add_0_r in A. exact A.
 - replace (twoExtra t) with (t+2*1) by (unfold twoExtra;lia). exact (proj1 (C 1 ltac:(lia))).
Qed.
Lemma lower_roomT n Q :
 let ka:=level n in 20<=ka -> first_dateT ka<=Q -> 2*Q<=ka+2 ->
 fitsK ka (pairBase ka true (16+4*Q)+10).
Proof.
 intros ka K L H. destruct (date_gatesT n Q K H L) as (I & _ & A & _).
 apply (window_both ka true _ _ (2+2*Q) 5 I A).
 apply correct_dateT in L. pose proof (pK_big ka ltac:(lia)).
 unfold window,largeExp,margin,smallIndex. lia.
Qed.
Lemma reset_gateT n Q :
 let ka:=level n in let b:=17+8*Q+8 in
 resetRoomT ka Q ->
 b+14<=12*ka /\ b+16<=cntA (S n) false /\
 stripeGate ka b (S (S (2+2*Q))).
Proof.
 intros ka b (K & D & Q1). unfold b. split;[lia|]. split.
 - pose proof (kL_ge (S n)). unfold cntA. unfold ka,level in *. destruct (Nat.even (S n));lia.
 - fold ka. unfold stripeGate,lowerCycle,lowerPair. cbv zeta.
   split;[apply uniform_trail;lia|]. split.
   + split;[split;[apply uniform_trail|apply uniform_merge];lia|].
     split;[apply uniform_trail;lia|]. split;[apply uniform_trail|apply uniform_merge];lia.
   + exists (widthR (17+4*Q)-1). apply (larger_child _ _ _ (17+4*Q));lia.
Qed.
Lemma stripe_leftT n Fb Q :
 let ka:=level n in let i:=17+8*Q in let t:=2+2*Q in
 20<=ka -> 2*Q<=ka+2 ->
 freeLeftT n Fb Q =
 ls (from_index (S n) Fb (i+16)) (btoks (stripe ka (i+8+6) (S (S (S (S t)))))).
Proof.
 intros ka i t K H. unfold freeLeftT. fold ka i t.
 destruct (Q <? first_dateT ka) eqn:D;[reflexivity|]. apply Nat.ltb_ge in D.
 destruct (date_gatesT n Q K H D) as (I & L & S0' & G & G1).
 pose proof (lower_roomT n Q K D H) as F.
 fold i t ka in S0',F,I.
 assert (T:stripe ka (i+8+6) (S (S (S (S t))))=blocks ka (i+8+6) (S (S (S (S t))))).
 { unfold relayIndex in S0'. eapply stripe_blocks;[lia|lia|exact F|].
   unfold pairBase. lia. }
 rewrite T. unfold from_index,restAt.
 replace (i+16) with (firstIndex true (16+4*Q)) by exact (eq_sym S0').
 unfold firstIndex,lin3e368_origin.origin.
 replace (cntA (S n) false-(2*(16+4*Q)+1)) with (cntA (S n) true-2*(16+4*Q))
  by (unfold cntA;destruct (Nat.even (S n));lia). reflexivity.
Qed.
Lemma mature_atT n Fb Q r c :
 let ka:=level n in 20<=ka -> first_dateT ka<=Q -> 2*Q<=ka+2 ->
 young n Fb (17+8*Q) (2+2*Q) r c ->
 (exists s m, carryData ka (17+8*Q) (2+2*Q) s m) ->
 matureT n Fb Q r c.
Proof.
 intros ka K D H (A & u & x & C & V & P) (s & m & E).
 destruct (date_gatesT n Q K H D) as (I & L & S0' & G & G1).
 pose proof (lower_roomT n Q K D H) as F.
 set (i:=17+8*Q) in *. set (t:=2+2*Q) in *. set (b:=i+8) in *.
 assert (T:stripe ka (b+6) (S (S (S (S t))))=blocks ka (b+6) (S (S (S (S t))))).
 { unfold relayIndex in S0'. fold ka in I,F. eapply stripe_blocks;[lia|unfold b;lia|exact F|].
   unfold b,pairBase. lia. }
 assert (X:from_index (S n) Fb (i+16)=
    restAt ka true (cntA (S n) true) (16+4*Q) (Lres (S n) Fb)).
 { unfold from_index,restAt. replace (i+16) with (firstIndex true (16+4*Q)) by exact (eq_sym S0').
   unfold firstIndex,lin3e368_origin.origin.
 replace (cntA (S n) false-(2*(16+4*Q)+1)) with (cntA (S n) true-2*(16+4*Q))
  by (unfold cntA;destruct (Nat.even (S n));lia). reflexivity. }
 assert (Y:saved_gap ka i t=newGap ka b (S (S t)) s m).
 { unfold saved_gap,newGap,upperReturn. rewrite (saved_exact ka i t s m ltac:(lia)
     ltac:(unfold i,t;lia) E). reflexivity. }
 fold ka in P. rewrite T,X,Y in P.
 refine (conj I (conj L (conj S0' (conj G (conj G1 _))))).
 exists s,m,u,x. exact (conj E (conj C P)).
Qed.
Theorem shift_allT n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=17+8*Q+8 in let u:=S (S (2+2*Q)) in
 resetRoomT ka Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftT n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtT n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (reset_gateT n Q D) as (W & Count & Gate).
 destruct D as (K & H & Q1). fold ka in K,H.
 rewrite stripe_leftT by (fold ka;lia).
 replace (17+8*Q+16) with (17+8*Q+8+8) by lia.
 pose proof (shift_return_word n Fb b u s m Bs ts r _ ltac:(unfold ka in K;lia)
   ltac:(unfold b,u;lia) W Count Gate C V G Gap) as Move.
 destruct Move as (A & s1 & w & Valid & Paid & Path).
 eexists. split;[exact Path|].
 unfold freeAtT. fold ka.
 destruct (S Q <? first_dateT ka) eqn:J.
 - replace (17+8*S Q) with b by (unfold b;lia).
   replace (2+2*S Q) with u by (unfold u;lia).
   split;[exact A|exists s1,w;auto].
 - apply Nat.ltb_ge in J. apply mature_atT;[exact K|exact J|fold ka;lia| |].
   all: replace (17+8*S Q) with b by (unfold b;lia);
        replace (2+2*S Q) with u by (unfold u;lia).
   + split;[exact A|exists s1,w;auto].
   + exists s,m. exact C.
Qed.
Theorem early_upT n Fb R Q z z' c :
 let ka:=level n in 1<=Q -> Q<first_dateT ka ->
 freeAtT n Fb R Q z c -> goesUp (upperP ka) (balanceAt ka (17+8*Q) (2+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAtT n Fb R (S Q) z' dst.
Proof.
 intros ka Q1 D H T. unfold freeAtT in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_lt _ _) D) in H.
 assert (V:~ka<=17+8*Q) by (rewrite <-correct_dateT;lia).
 assert (RR:resetRoomT ka Q) by (unfold resetRoomT;lia).
 assert (K:20<=ka) by lia.
 assert (N:17+8*Q+8+16<=cntA (S n) false).
 { pose proof (kL_ge (S n)). unfold cntA. unfold ka,level in *. destruct (Nat.even (S n));lia. }
 destruct (young_move n Fb c (17+8*Q) (2+2*Q) z z' R ltac:(fold ka;lia) ltac:(lia)
    ltac:(fold ka;lia) N (proj2 (proj2 (reset_gateT n Q RR))) H
    (fun X=>ltac:(pose proof (T (Z.of_N X)) as W;rewrite N2Z.id in W;exact W)))
    as (dst & P & A & B).
 exists dst. split;[exact P|].
 replace (17+8*S Q) with (17+8*Q+8) by lia.
 replace (2+2*S Q) with (S (S (2+2*Q))) by lia.
 destruct (S Q <? first_dateT ka) eqn:J;[exact A|]. apply Nat.ltb_ge in J.
 apply mature_atT;[exact K|exact J|fold ka;lia| |].
 all: replace (17+8*S Q) with (17+8*Q+8) by lia;
      replace (2+2*S Q) with (S (S (2+2*Q))) by lia;assumption.
Qed.
