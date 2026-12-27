(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c6_to_m1_ucert d0_to_e12_ret e115_to_e362_gate e17_to_f74_low e184_to_e227_upper e208_to_e371_end
 e213_to_e220_choice e227_to_e335_child e227_to_e610_mature e239_to_e506_start e252_to_e391_range e354_to_e490_anchor e36_to_e78_old e492_to_e500_up
 e493_to_e497_balance e499_to_e512_hit e506_cycle_to_wipe e509_amount_to_merge e577_to_h36_gate e74_to_e196_spill e89_to_e701_range e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e610_place.
Import lin3r_rules lin3d27_death lin3e13_turn lin3e20_asc lin3e223_place lin3e223_token lin3e486_front lin3e494_front lin3e494_place lin3e506_follow
 lin3e506_wipe lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_loop lin3e222_pair lin3e224_rear
 lin3e360_open lin3e500_amount lin3e500_join lin3e500_rise lin3e500_up lin3e506_cycle lin3e506_move lin3e92_inv lin3e93_sweep.
Local Open Scope nat_scope.
Lemma place_returned_word ka b t X l r ts Bs out :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (X-2)) *> out ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 lin3w_wipe.CHr (ls (ls (two_in ka b l) (btoks (stripe ka b t))) (btoks Bs))
      [] ts r -[tm]->+ placed ka i (S t) l w out.
Proof.
 intros K F J U V GE Gap i w.
 pose proof (btoks_ge2 Bs GE) as OK.
 pose proof (walk_blocks Bs ts r V GE) as Side. rewrite Gap in Side.
 destruct (place_under ka b t X l out _ ts r K F J U OK V Side) as (T & _ & P).
 split;[exact T|]. rewrite !lin3d27_death.CHr_ls. exact P.
Qed.
Definition returnPoint_word n Fb b u Bs ts r :=
 lin3w_wipe.CHr
   (ls (ls (from_index (S n) Fb (b+8)) (btoks (stripe (level n) (b+6) (S (S u))))) (btoks Bs))
   [] ts r.
Theorem shift_return_word n Fb b u s m Bs ts r out :
 let ka:=level n in
 6<=ka -> 2*(2+u)+5<=b -> b+14<=12*ka -> b+16<=cntA (S n) false ->
 stripeGate ka b u -> carryData ka b u s m -> lin3w_wipe.startsPO' ts=true -> ge2 Bs ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 onStripe n Fb (returnPoint_word n Fb b u Bs ts r) b u out.
Proof.
 intros ka K I J Count (Tr & Cy & d & H & Test) C V GE Gap.
 set (j:=b+8) in *. set (e:=S (S u)) in *.
 assert (D:2*(2+u)+5<=b /\ b+6<=12*ka) by lia.
 pose proof (amount_from_child ka b u s m K D C) as A.
 rewrite (saved_exact ka b u s m K D C) in Gap.
 set (l:=from_index (S n) Fb (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_returned_word ka (b+6) e (saved_amount ka b u) L r ts Bs out K
   ltac:(unfold e;lia) ltac:(replace (b+6+2) with j by (unfold j;lia);exact Tr)
   (proj1 A) V GE Gap) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (full_cycle ka j e (lowerGap ka j e (saved_amount ka b u)) l out (upperP ka)
   K ltac:(unfold j,e;lia) ltac:(unfold j;lia) Cy Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 destruct (tested_ascent ka j (2+e) d (produced ka j e) rho a (saved_gap ka b u)
   l (stripe ka (j+6) (S (S e))) out K ltac:(clear - e;lia)
   ltac:(unfold expOK,j,e;(clear - I;lia)) ltac:(unfold j;(clear - J ka;lia)) H Test W Pay G B)
   as (_ & s' & x & C' & End).
 split;[exact (amount_from_child ka j e s' x K ltac:(unfold j,e;(clear - D J ka;lia)) C')|].
 exists s',x. split;[exact C'|].
 split;[exact (saved_balance ka b u s' x K (conj (proj1 D) J) A C')|].
 unfold returnPoint_word. rewrite (four_from n Fb b Count).
 exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run End)).
Qed.
End lin3e610_place.

Module lin3e610_shift.
Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e525_bridge lin3e526_left lin3e526_path
 lin3e527_guard lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e228_loop lin3e368_origin lin3e369_depth lin3e36_res
 lin3e525_relay lin3e96_ind lin3e610_place lin3e610_mature.
Local Open Scope nat_scope.
Theorem shift_all_word n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 resetRoom ka Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (reset_gate n Q D) as (W & Count & Gate).
 destruct D as [K H]. fold ka in K,H.
 rewrite stripe_left by (fold ka;lia).
 replace (20+8*Q+16) with (20+8*Q+8+8) by lia.
 pose proof (shift_return_word n Fb b u s m Bs ts r _ ltac:(unfold ka in K;lia)
   ltac:(unfold b,u;lia) W Count Gate C V G Gap) as Move.
 destruct Move as (A & s1 & w & Valid & Paid & Path).
 eexists. split;[exact Path|].
 unfold freeAt. fold ka.
 destruct (S Q <? first_date ka) eqn:J.
 - replace (20+8*S Q) with b by (unfold b;lia).
   replace (3+2*S Q) with u by (unfold u;lia).
   split;[exact A|exists s1,w;auto].
 - apply Nat.ltb_ge in J. apply mature_at;[exact K|exact J|fold ka;lia| |].
   all: replace (20+8*S Q) with b by (unfold b;lia);
        replace (3+2*S Q) with u by (unfold u;lia).
   + split;[exact A|exists s1,w;auto].
   + exists s,m. exact C.
Qed.
Theorem shift_room_word n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 roomAt n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (lt_dec Q (first_date ka)) as [Early|Late].
 - assert (Range:resetRoom ka Q).
   { pose proof (Nat.Div0.mul_div_le (ka-12) 8) as B.
     change (8*first_date ka<=ka-12) in B. unfold resetRoom. lia. }
   exact (shift_all_word n Fb Q s m Bs ts r Rt z Range C G V Gap).
 - assert (L:first_date ka<=Q) by lia.
   destruct D as [Count M].
   set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
   assert (H:i0K ka+4<=firstIndex false k).
   { apply correct_date in L. unfold firstIndex,origin,k,i0K.
     pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (Id:relayIndex false k i) by (unfold relayIndex,i,firstIndex,k,origin;lia).
   assert (W:window ka i t 2) by exact (conj (current_range ka Q L) (conj (le_n _) M)).
   pose proof (window_both _ _ _ _ _ _ H Id W) as F.
   pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W) as Ch.
   pose proof (proj1 (Ch 1 ltac:(lia))) as A. pose proof (proj1 (Ch 2 ltac:(lia))) as B.
   replace (i+8*1) with b in A by (unfold b;lia).
   replace (t+2*1) with u in A by (unfold u;lia).
   replace (i+8*2) with (nextEight b) in B by (unfold nextEight,b;lia).
   replace (t+2*2) with (twoExtra u) in B by (unfold twoExtra,u;lia).
   unfold freeLeft,freeAt. fold ka i t k.
   rewrite (proj2 (Nat.ltb_ge _ _) L),(proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
   unfold mature. replace (18+4*S Q) with (fourMore k) in Count |- * by (unfold fourMore,k;lia).
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   exact (lift_saved_word n false k _ b u (Lres (S n) Fb) r s m ts Bs _
     H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap).
Qed.
End lin3e610_shift.

Module lin3h07_young.
Import List lin3h05_origin lin3w_wipe lin3e610_place lin3r_rules lin3r_round lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e223_place
 lin3e227_relay lin3e369_depth lin3e369_relay lin3e368_origin lin3e92_crossz lin3e223_cycle lin3e221_loop lin3e36_res lin3e137_cnt lin3e96_ind
 lin3e506_move lin3e502_tower lin3e221_blocks lin3e223_eight lin3e224_rear lin3e360_open lin3e36_resK lin3e508_gate lin3e509_merge lin3e506_cycle
 lin3e494_front lin3e510_size lin3e514_gate lin3e221_next lin3e224_class lin3e525_young lin3e500_amount lin3e223_return lin3e224_margin lin3e228_loop
 lin3e577_tick.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
End lin3h07_young.

Module lin3h07_shift.
Import lin3e360_open lin3e137_cnt lin3e221_blocks lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e526_path
 lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e227_relay lin3e228_loop lin3e368_origin lin3e369_depth lin3e36_res lin3e96_ind lin3e610_mature
 lin3e494_front lin3h05_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition freeLeftO o n Fb Q :=
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 if Q <? first_dateO o ka then ls (from_index (S n) Fb (i+16)) (btoks (stripe ka b a))
 else ls (restAt ka o (cntA (S n) o) (pairsO o Q) (Lres (S n) Fb)) (btoks (blocks ka b a)).
Lemma left_regular n Fb Q : freeLeftO false n Fb Q=freeLeft n Fb Q.
Proof.
 unfold freeLeftO,freeLeft. cbv zeta.
 rewrite first_regular,index_regular,count_regular,pairs_regular. reflexivity.
Qed.
Theorem shift_matureO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 first_dateO o ka<=Q ->
 roomAtO o n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u L D C G V Gap.
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct D as [Count M].
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 pose proof (on_line o Q) as Ln.
 set (i:=indexO o Q) in *. set (t:=countO o Q) in *. set (k:=pairsO o Q) in *.
 assert (H:i0K ka+4<=firstIndex o k).
 { apply correct_dateO in L. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 assert (W:window ka i t 2) by exact (conj (current_rangeO o ka Q L) (conj (le_n _) M)).
 pose proof (window_both _ _ _ _ _ _ H Id W) as F.
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W) as Ch.
 pose proof (proj1 (Ch 1 ltac:(lia))) as A. pose proof (proj1 (Ch 2 ltac:(lia))) as B.
 replace (i+8*1) with b in A by (unfold b;lia).
 replace (t+2*1) with u in A by (unfold u;lia).
 replace (i+8*2) with (nextEight b) in B by (unfold nextEight,b;lia).
 replace (t+2*2) with (twoExtra u) in B by (unfold twoExtra,u;lia).
 unfold freeLeftO. fold ka i t k.
 rewrite (proj2 (Nat.ltb_ge _ _) L).
 assert (L1:first_dateO o (level n)<=S Q) by (fold ka;lia).
 replace (S (S (S (S t)))) with (twoExtra u) by (unfold u,twoExtra;lia).
 replace (i+8+6) with (b+6) by (unfold b;lia).
 rewrite Nk in Count.
 destruct (lift_saved_word n o k _ b u (Lres (S n) Fb) r s m ts Bs _
   H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap) as (dst & Run & Rel).
 exists dst. split;[exact Run|].
 rewrite (free_mature o n Fb Rt (S Q) z dst L1).
 unfold matureO. rewrite Nk,Ni,Nt. fold i t k. fold ka.
 replace (nextEight i) with b by (unfold b,nextEight;lia).
 replace (twoExtra t) with u by (unfold u,twoExtra;lia).
 exact Rel.
Qed.
End lin3h07_shift.

Module lin3h07_all.
Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e368_origin
 lin3e527_guard lin3h05_origin lin3e610_shift lin3h07_shift lin3h07_young.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma pairs_true Q : pairsO true Q=16+4*Q. Proof. reflexivity. Qed.
Lemma index_true Q : indexO true Q=17+8*Q. Proof. reflexivity. Qed.
Lemma count_true Q : countO true Q=2+2*Q. Proof. reflexivity. Qed.
Lemma mature_true n Fb Q r c : matureO true n Fb Q r c=matureT n Fb Q r c.
Proof. unfold matureO,matureT. rewrite pairs_true,index_true,count_true. reflexivity. Qed.
Lemma free_true n Fb R Q z c : freeAtO true n Fb R Q z c=freeAtT n Fb R Q z c.
Proof.
 unfold freeAtO,freeAtT,first_dateT. cbv zeta. rewrite index_true,count_true,mature_true. reflexivity.
Qed.
Lemma left_true n Fb Q : freeLeftO true n Fb Q=freeLeftT n Fb Q.
Proof.
 unfold freeLeftO,freeLeftT,first_dateT. cbv zeta. rewrite index_true,count_true,pairs_true. reflexivity.
Qed.
Definition resetRoomO o ka Q := 20<=ka /\ pairsO o Q+origin o<=2*ka /\ origin o<=Q.
Lemma reset_regular ka Q : resetRoomO false ka Q <-> resetRoom ka Q.
Proof. unfold resetRoomO,resetRoom. rewrite pairs_regular. cbn [origin]. lia. Qed.
Theorem shift_allO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 resetRoomO o ka Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 destruct o;cbv zeta.
 - rewrite index_true,count_true,left_true. intros D C G V Gap.
   assert (D2:resetRoomT (level n) Q)
     by (unfold resetRoomO in D;rewrite pairs_true in D;cbn [origin] in D;unfold resetRoomT;lia).
   destruct (shift_allT n Fb Q s m Bs ts r Rt z D2 C G V Gap) as (dst & Run & F).
   exists dst. rewrite free_true. exact (conj Run F).
 - rewrite index_regular,count_regular,left_regular. intros D C G V Gap.
   destruct (shift_all_word n Fb Q s m Bs ts r Rt z (proj1 (reset_regular _ _) D) C G V Gap)
     as (dst & Run & F).
   exists dst. rewrite free_regular. exact (conj Run F).
Qed.
Theorem shift_roomO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 (Q<first_dateO o ka -> origin o<=Q) ->
 roomAtO o n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u E D C G V Gap.
 destruct (lt_dec Q (first_dateO o ka)) as [Early|Late].
 - assert (Range:resetRoomO o ka Q).
   { specialize (E Early). unfold first_dateO in Early.
     pose proof (Nat.Div0.mul_div_le (2*origin o+(ka-12)) 8) as B.
     unfold resetRoomO,pairsO. destruct o;cbn [origin] in *;lia. }
   exact (shift_allO o n Fb Q s m Bs ts r Rt z Range C G V Gap).
 - exact (shift_matureO o n Fb Q s m Bs ts r Rt z ltac:(fold ka;lia) D C G V Gap).
Qed.
End lin3h07_all.
