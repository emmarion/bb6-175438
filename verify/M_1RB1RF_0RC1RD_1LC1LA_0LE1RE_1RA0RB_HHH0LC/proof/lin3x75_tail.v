From L3 Require Import b2_to_s3_walk e137_to_e293_walk e206_to_e618_low e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e227_to_e373_lift e235_to_x75_room e326_to_e326_convert e37_to_e127_toti e445_to_i49_final e488_to_e607_rise e494_to_h10_route e74_to_e96_ind
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3r_rules lin3r_round lin3e9_inv lin3e221_loop lin3h94_tail lin3v09_head.
Import lin3e108_l1s lin3e526_path lin3r_rules lin3r_round lin3b2_rle lin3e9_inv lin3h05_origin lin3e223_cycle lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay
 lin3h94_tail lin3e704_size lin3e326_tokens lin3f01_enter lin3e221_blocks lin3e137_cnt lin3e83_law lin3e224_class lin3e308_test
 lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3v09_head lin3i39_tail lin3x75_room.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* At any refusal the tape needs the local trail and room at its head.
   The token can come from the opening or from the return. *)
Theorem tail_slot o n nn j d h t g R l c :
 let ka:=level n in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h -> fitsK ka nn -> a<=nn -> 1<=t -> 2*h+4<=cntA (S n) o ->
 largeExp ka j d -> 4*j+8*t<=4*firstIndex o h+8*d -> ~enables ka (firstIndex o h) t ->
 (valOKh ka i (t+1) -> (L6K ka<=g)%N /\ TrL ka a t g [] R (restAt ka o (cntA (S n) o) h l) c) ->
 (expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (L6K ka<=g)%N -> lin3v09_head.tailRoom o n h i t g) ->
 exists dst,c -[tm]->* dst /\ (L6K ka<=g)%N /\ tailAtO o n l h a t g R dst.
Proof.
 intros ka a i I F A T N Lg Sum Bad Enter Rm. assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (slot_indexO ka o h I) as (A4 & X & _ & Ei). fold a in A4,X,Ei. fold i in Ei.
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V.
 assert (V1:valOKh ka i (t+1)) by (replace (t+1) with (2+(t-1)) by (clear - T;lia);apply V;clear - Sum Ei T;lia).
 assert (Ex:expOK i (2+t)) by (unfold largeExp in Lg;unfold expOK;clear - Lg Sum Ei;lia).
 rewrite <-Ei in Bad. pose proof (lin3f01_enter.cross_fail ka i t K ltac:(apply V;rewrite Ei;exact Sum) Ex Bad) as Price.
 destruct (Enter V1) as (Pay & Start).
 destruct (lin3v09_head.cross_core o n l h a t g R c A4 T X N Ex Price (Rm Ex Price Pay) Pay Start) as (dst & Run & End).
 exists dst. exact (conj Run (conj Pay End)).
Qed.

Theorem tail_oneO_any o n Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka j d ->
 beforeShiftO o n Q (den Rr 0inf) c ->
 exists s m dst,c -[tm]->* dst /\
  gates ka (indexO o Q+8) (S (S (countO o Q))) /\
  carryData ka (indexO o Q+8) (S (S (countO o Q))) s m /\
  tailAtO o n (Lres (S n)) k a d (bigToken s m-2)%N Rr dst.
Proof.
 intros ka k j d a i L Count F Bad (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ a<=pairBase ka o k+10 /\ indexO o Q+8+6=i /\ 1<=d).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K L Og ka;lia. }
 destruct Facts as (A4 & X & Ei & Ea & Eb & D1).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 set (g:=(bigToken s x-2)%N).
 set (l:=Lres (S n)).
 pose proof (carry_token _ _ _ _ _ K A C) as Bt.
 pose proof (big_gap ka _ Bt) as Pay.
 assert (Cap:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct A as (_ & _ & _ & (En & _)). rewrite Eb in En.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 pose proof (hidden_trail ka _ a d g Rr
    (restAt ka o (cntA (S n) o) k l) Bs a0 R0
    K F ltac:(lia) D1) as Start.
 cbv zeta in Start. fold i in Start.
 assert (J:firstIndex o k=j) by (unfold j,k,firstIndex,pairsO,nextEight,indexO;lia).
 assert (Room:expOK i (2+d) -> (2^pK ka<=1280*Yq ka i (2+d))%Z ->
   (L6K ka<=g)%N -> tailRoom o n k i d g).
 { intros Ex Price _. right. refine (proj1 (room_token ka i d g K D1 Ex Price _)).
   unfold g. rewrite N2Z.inj_sub by (unfold bigToken;lia). change (Z.of_N 2) with 2%Z. lia. }
 assert (Ec:freeLeftO o n Q=
   ls (restAt ka o (cntA (S n) o) k l) (btoks (blocks ka i d))).
 { unfold freeLeftO. fold ka. cbv zeta. rewrite Eb.
   replace (S (S (S (S (countO o Q))))) with d by (unfold d,twoExtra;lia). reflexivity. }
 rewrite Ec.
 destruct (tail_slot o n _ j d k d g Rr l _ ltac:(fold ka;lia) F Ea D1 ltac:(lia) Lg
   ltac:(lia) ltac:(rewrite J;exact Bad) (fun V=>conj Pay (Start V Cap G Ge Gap)) Room) as (dst & Run & _ & End).
 exists s,x,dst. exact (conj Run (conj A (conj C End))).
Qed.
