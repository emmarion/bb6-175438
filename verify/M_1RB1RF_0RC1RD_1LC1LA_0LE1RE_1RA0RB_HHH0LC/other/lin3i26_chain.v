From BusyCoq Require TM.
From L3 Require lin3e20_zone.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e92_inv lin3e213_pair lin3e223_place lin3e223_return lin3e223_eight lin3e224_cross lin3e93_sweep lin3e216_room lin3e221_place lin3e222_child lin3e222_pair lin3e223_cycle lin3e223_lower lin3e224_rear lin3e224_merge lin3e224_class lin3e225_gap lin3e486_front lin3e492_quick lin3e493_land lin3e494_front lin3e494_place lin3e494_cycle lin3e495_res lin3e496_relay lin3e497_join lin3e498_band lin3e498_cross lin3e498_merge lin3e500_up.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition openStack ka l :=
 two_in ka 7 (two_in ka 9 (two_in ka 11 (two_in ka 13 (four_pairs ka 9 l)))).
Theorem open_chain ka m l R z d1 d2 h :
 6<=ka -> S (S (sizeM ka))<=z -> upperP ka+5<=z ->
 sufficient ka m -> (2*p4 z<=Z.of_nat (gapAfter ka 9 0 m))%Z ->
 2*S (ka+d1)<=P0K ka -> next_test_at ka 9 2 d1=true ->
 2*S (ka+d2)<=P0K ka -> next_test_at ka 17 4 d2=true ->
 2*S h<=P0K ka -> highWindow ka h (ka+5) (upper_res ka 9 0 (S h)) ->
 let W:=gapAfter ka 9 0 m in
 exists s x u v rho b,
 let g:=cycleRear ka 9 0 W in let y:=upperRemainder ka s g in
 let dd:=balanced ka (remT ka 9 2) in
 carryData ka 9 0 s x /\ carryData ka 17 2 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 y<=W /\ highBand ka dd /\ highPaid ka dd rho b /\
 (forall w, 2*w<=P0K ka -> (dd mod p4 w)%Z=upper_res ka 9 0 w) /\
 returned ka 7 0 (openStack ka l) m R -[tm]->+
 highState ka l (stripe ka 23 4) (bigToken u v) y R rho b.
Proof.
 intros K Z1 Z2 Suf Wlo D1 T1 D2 T2 Hh HW W.
 assert (H3:3<=ka) by lia.
 destruct (early_placement ka 7 0 m (two_in ka 9 (two_in ka 11 (two_in ka 13 (four_pairs ka 9 l)))) R
   K ltac:(lia) ltac:(lia) Suf) as (_ & _ & Place).
 change (7+2) with 9 in Place. fold W in Place.
 destruct (early_cycle ka 9 0 W (four_pairs ka 9 l) R z K ltac:(lia) ltac:(lia) ltac:(lia) Z1 Wlo)
   as ((B & E) & (T & A) & rho & m1 & M1 & Go).
 change (9+2) with 11 in Go. change (9+4) with 13 in Go. change (9+6) with 15 in *.
 set (g:=cycleRear ka 9 0 W) in *.
 destruct (tested_ascent ka 9 2 d1 (produced ka 9 0) rho m1 g (four_pairs ka 9 l) (stripe ka 15 2) R
   K ltac:(lia) ltac:(unfold lin3e92_inv.expOK;lia) ltac:(lia) D1 T1 B M1 E T)
   as (_ & s & x & C & Up1).
 change (9+6) with 15 in *.
 destruct (through_relay ka 9 0 s x g l R z K ltac:(lia) ltac:(lia) ltac:(lia) C Z2 A)
   as (U & (G1 & G2) & (P1 & P2) & rho2 & b2 & Pay & Path).
 change (9+8) with 17 in *. change (17+6) with 23 in *. change (9+6) with 15 in *.
 set (f:=newGap ka 17 2 s x) in *.
 set (y:=upperRemainder ka s g) in *.
 destruct (tested_ascent ka 17 4 d2 (produced ka 17 2) rho2 b2 f l (stripe ka 23 4) (nextRear ka y R)
   K ltac:(lia) ltac:(unfold lin3e92_inv.expOK;lia) ltac:(lia) D2 T2 G1 Pay G2 P1)
   as (_ & u & v & V & Up2).
 change (17+6) with 23 in *.
 destruct (relay_balance ka 9 0 s x u v K ltac:(lia) C V) as (Eb & Tb).
 change (9+8) with 17 in *. change (2+0) with 2 in *. fold f in Eb,Tb.
 assert (L:4100<=y).
 { pose proof (compare_p4 8 z ltac:(unfold upperP,lin3e20_zone.Pnx in Z2;lia)) as Q.
   change (65536<=p4 z)%Z in Q. destruct U as (U & _). clear - U Q. lia. }
 pose proof (early_band ka 9 0 K ltac:(unfold lin3e92_inv.expOK;lia) ltac:(lia)) as Bd.
 pose proof (Tb (S h) Hh) as Res. rewrite p4_eq in Res.
 destruct (moving_merge ka l (stripe ka 23 4) u v f y R h (ka+5)
   (upper_res ka 9 0 (S h)) H3 (proj1 V) L (eq_ind_r (highBand ka) Bd Eb) Res HW)
   as (rho3 & b3 & Paid & Step).
 rewrite Eb in Paid.
 exists s,x,u,v,rho3,b3. cbv zeta. fold W g y.
 split;[exact C|]. split;[exact V|]. split;[exact U|]. split.
 { pose proof (shrink_upper ka s g H3 (proj1 C)) as S1. fold y in S1.
   destruct (early_data ka 11 3 K ltac:(lia) ltac:(lia)) as (_ & [A0 _] & _).
   pose proof (shrink_merge ka 11 3 W H3 ltac:(lia)) as S2.
   change (g<=W) in S2. lia. }
 split;[exact Bd|]. split;[exact Paid|]. split.
 { intros w Hw. rewrite <-Eb. exact (Tb w Hw). }
 eapply progress_trans;[exact Place|]. eapply progress_trans;[exact Go|].
 eapply progress_trans;[exact Up1|]. eapply progress_trans;[exact Path|].
 eapply progress_trans;[exact Up2|exact Step].
Qed.
