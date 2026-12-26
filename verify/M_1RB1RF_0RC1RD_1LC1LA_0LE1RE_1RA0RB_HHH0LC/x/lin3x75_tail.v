From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_class lin3e224_rear lin3e227_relay lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e703_balance lin3e703_open lin3e704_hidden lin3e704_size lin3e83_law lin3e92_crossz lin3e92_inv lin3e96_ind lin3e9_inv lin3f01_enter lin3h05_origin lin3h07_shift lin3h94_tail lin3i39_tail lin3r_round lin3r_rules lin3v09_head lin3x75_room.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3h05_origin lin3h07_shift lin3e223_cycle lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3h94_tail lin3e704_size lin3e704_hidden lin3e703_open lin3e703_balance lin3f01_enter lin3e221_blocks lin3e137_cnt lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3v09_head lin3i39_tail lin3x75_room.
Local Opaque upperP freeAtO.
Theorem tail_oneO_any o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka j d ->
 beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists s m dst,c -[tm]->* dst /\
  gates ka (indexO o Q+8) (S (S (countO o Q))) /\
  carryData ka (indexO o Q+8) (S (S (countO o Q))) s m /\
  tailAtO o n (Lres (S n) Fb) k a d (bigToken s m-2)%N Rr dst.
Proof.
 intros ka k j d a i L Count F Bad (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ a<=pairBase ka o k+10 /\ indexO o Q+8+6=i /\ 1<=d).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Ea & Eb & D1).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 set (g:=(bigToken s x-2)%N).
 set (l:=Lres (S n) Fb).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C))). }
 assert (V1:valOKh ka i (d+1)).
 { replace (d+1) with (2+(d-1)) by lia. rewrite <-Ei in V. apply V. lia. }
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct A as (_ & _ & _ & (En & _)). rewrite Eb in En.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 pose proof (hidden_trail ka _ a d g Rr
    (restAt ka o (cntA (S n) o) k l) Bs a0 R0
    K F ltac:(lia) D1) as Start.
 cbv zeta in Start. fold i in Start. specialize (Start V1 Cap G Ge Gap).
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ei;apply V;lia|exact Ex|rewrite Ei;exact Bad]. }
 assert (N:2*k+4<=cntA (S n) o) by lia.
 assert (Fits:exactRoom ka i d g).
 { apply (room_token ka i d g K D1 Ex Price).
   pose proof (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K A) C)) as Bt.
   unfold g. rewrite N2Z.inj_sub by (unfold bigToken;lia). change (Z.of_N 2) with 2%Z. lia. }
 assert (Ec:freeLeftO o n Fb Q=
   ls (restAt ka o (cntA (S n) o) k l) (btoks (blocks ka i d))).
 { unfold freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L). cbv zeta. rewrite Eb.
   replace (S (S (S (S (countO o Q))))) with d by (unfold d,twoExtra;lia). reflexivity. }
 rewrite Ec.
 destruct (finish_crossO_room o n l k a d g Rr _ A4 D1 X N Ex Price Fits Pay Start) as (dst & Run & End).
 exists s,x,dst. exact (conj Run (conj A (conj C End))).
Qed.
