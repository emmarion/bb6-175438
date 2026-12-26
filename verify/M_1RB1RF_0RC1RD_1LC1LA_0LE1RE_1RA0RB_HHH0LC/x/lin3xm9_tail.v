(* lin3xm9_tail: lin3h94_tail.tail_gen (CrossTwo: from the slot to the finished trail) with the EXACT room of the closing gap in place of the full-head price; last call lin3x75_room.finish_crossO_room. *)
From L3 Require lin3h94_tail lin3v09_head lin3x75_room.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e451_pairs lin3e478_moves lin3e705_trail lin3b1_jump lin3e0_fastphi lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_place lin3e308_test lin3e326_tokens lin3e368_origin lin3e36_res lin3e36_resK lin3e115_entry lin3e92_inv lin3e83_law lin3e35_kap lin3e477_index lin3e478_seed lin3e478_ratio lin3f01_enter lin3f01_tight lin3h05_origin lin3e227_relay lin3e221_blocks lin3e224_class lin3e223_cycle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3h94_tail.
Theorem tail_twoL o n Q w l Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka (j+2) (S d) -> lin3v09_head.exactRoom ka (i0K ka+(a-2)) (S d) (N.of_nat (6*Lp (PK ka))) ->
 lin3e368_origin.slot n o h (S d) (Placed w) l (den Rr 0inf) c ->
 exists dst,c -[tm]->* dst /\
  tailAtO o n l h a (S d) (N.of_nat (6*Lp (PK ka))) (trainRuns (PK ka) w Rr) dst.
Proof.
 intros ka k j d h a L Count F Bad Full Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\
   i0K ka+(a-2)=j /\ a<=pairBase ka o k+10).
 { apply correct_dateO in L. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (I1 & A4 & X & Ei & Ea).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 rewrite <-Ei in Bad,Lg,V.
 set (i:=i0K ka+(a-2)) in *.
 assert (V1:valOKh ka i (S d+1)).
 { replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (placed_trailO o n h (S d) w l Rr c (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 Sl) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[apply V;lia|exact Ex|exact Bad]. }
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 exact (lin3x75_room.finish_crossO_room o n l h a (S d) _ _ c A4 ltac:(lia) X N Ex Price Full Pay Start).
Qed.
