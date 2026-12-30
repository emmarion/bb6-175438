(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require Helper TM.
From L3 Require Import c4_to_r14_win c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e112_to_e216_room e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e28_to_e28_merge e28_to_xs8_can e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e38_fin e488_to_e607_rise
 e494_to_h10_route e495_to_e498_short e508_to_e510_size e89_to_e701_range e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e498_window.
Import lin3e35_kap lin3e92_inv lin3e224_class lin3e9_inv lin3e495_res lin3e498_cross
 lin3e508_dist lin3e508_size lin3e510_size lin3x03_pay lin3e93_sweep.
Local Open Scope Z_scope.
(* The opening has m=6 or 5. Its factor needs 36 digits including
   clearance, and 273537564925 needs another 19. The high coefficient
   3200 is divisible by 4^3, so seven seed digits work even at ka=4. *)
Theorem choose_high ka a : (a<=1)%nat -> (4+a<=ka)%nat ->
 let i:=(12-3*a)%nat in let t:=(1-a)%nat in
 exists h, highWindow ka h h (balanced ka (remT ka i (2+t)) mod mZ h).
Proof.
 intros A K i t. set (m:=(6-a)%nat). set (j:=(2+t)%nat).
 set (w:=273537564925*factorY m j).
 exists (ka+55-1)%nat.
 apply (lin3e38_win.upper_window ka ltac:(lia) 7 55 w);[lia|change (p4 7) with 16384;lia|..].
 - apply initial_weight. unfold m,j,t;lia.
 - intros W. apply (proj1 (lin3h16_e511_rem.price_mass ka _ _ _ ltac:(lia) W)).
   exact (upper_mass ka i t m _ ltac:(lia) W ltac:(unfold i,t,m;lia)).
Qed.
End lin3e498_window.

Module lin3i26_chain.
Import Individual62 lin3r_rules lin3e92_inv lin3e213_pair lin3e223_place lin3e223_return lin3e223_eight lin3e224_cross lin3e93_sweep lin3e216_room
 lin3e222_pair lin3e223_cycle lin3e223_lower lin3e224_rear lin3e224_merge lin3e224_class lin3e225_gap lin3e486_front lin3e221_blocks lin3e494_front
 lin3e494_cycle lin3e495_res lin3e496_relay lin3e497_balance lin3e498_band lin3e498_merge lin3e492_up lin3e498_window.
Local Open Scope nat_scope.
Definition relayStack ka i l :=
 two_in ka i (two_in ka (i+2) (two_in ka (i+4) (four_pairs ka i l))).
(* A paid stripe enters at index 12 with one pair on the regular line
   or at index 9 with no pair on the irregular line. *)
Theorem open_chain ka a W l R z :
 let i:=12-3*a in let t:=1-a in
 a<=1 -> 4+a<=ka -> upperP ka+5<=z -> (2*p4 z<=Z.of_nat W<=120*p4 z)%Z ->
 exists s x u v rho b,
 let g:=cycleRear ka i t W in let y:=upperRemainder ka s g in
 let dd:=balanced ka (remT ka i (2+t)) in
 carryData ka i t s x /\ carryData ka (i+8) (S (S t)) u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 z)%Z /\
 highBand ka dd /\ highPaid ka dd rho b /\
 placed ka i (S t) (relayStack ka i l) W R -[tm]->+
 highState ka l (stripe ka (i+8+6) (S (S (S (S t))))) (bigToken u v) y R rho b.
Proof.
 intros i t A0 K0 Z2 (Wlo & Whi).
 assert (K:4<=ka) by lia.
 assert (I:2*(2+t)+5<=i) by (unfold i,t;lia).
 assert (J:i+20<=12*ka) by (unfold i;lia).
 assert (N:2+t+4<=9) by (unfold t;lia).
 destruct (choose_high ka a A0 K0) as [h HW].
 assert (H3:3<=ka) by lia.
 assert (Z1:S (S (sizeM ka))<=z).
 { unfold upperP,lin3e20_zone.Pnx in Z2.
   unfold sizeM,lin3e20_zone.PEof. clear - Z2. lia. }
 destruct (early_cycle ka i (S t) W (four_pairs ka i l) R z K ltac:(lia) ltac:(lia) ltac:(lia) Z1 Wlo)
   as ((B & E) & (T & A) & rho & m1 & M1 & Go).
 set (g:=cycleRear ka i t W) in *.
 assert (OK:lin3e92_inv.expOK i (2+t)) by (unfold lin3e92_inv.expOK;clear - I;lia).
 destruct (tested_ascent ka i (2+t) (produced ka i t) rho m1 g (four_pairs ka i l)
   (stripe ka (i+6) (S (S t))) R K ltac:(unfold i,t;lia) ltac:(unfold i,t;lia) ltac:(lia) B M1 E T)
   as (_ & s & x & C & Up1).
 destruct (through_relay ka i t s x g l R z K I ltac:(lia) N C Z2 A)
   as ((Y & _) & (G1 & G2) & (P1 & _) & rho2 & b2 & Pay & Path).
 set (f:=newGap ka (i+8) (S (S t)) s x) in *.
 set (y:=upperRemainder ka s g) in *.
 set (xs:=stripe ka (i+8+6) (S (S (S (S t))))) in *.
 destruct (tested_ascent ka (i+8) (2+S (S t)) (produced ka (i+8) (S (S t))) rho2 b2 f l xs (nextRear ka y R)
   K ltac:(unfold i,t;lia) ltac:(unfold i,t;lia) ltac:(lia) G1 Pay G2 P1)
   as (_ & u & v & V & Up2).
 pose proof (relay_balance ka i t s x u v K ltac:(lia) C V) as Eb. fold f in Eb.
 assert (L:4100<=y).
 { pose proof (compare_p4 8 z ltac:(unfold upperP,lin3e20_zone.Pnx in Z2;clear - Z2;lia)) as Q.
   change (65536<=p4 z)%Z in Q. clear - Y Q. lia. }
 pose proof (early_band ka i t K OK J) as Bd.
 destruct (moving_merge ka l xs u v f y R h h _
   H3 (proj1 V) L (eq_ind_r (highBand ka) Bd Eb) (f_equal (fun z=>Z.modulo z (lin3e9_inv.mZ h)) Eb) HW)
   as (rho3 & b3 & Paid & Step).
 rewrite Eb in Paid.
 exists s,x,u,v,rho3,b3. cbv zeta. fold g y.
 split;[exact C|]. split;[exact V|]. split.
 { split;[exact Y|].
   pose proof (shrink_upper ka s g H3 (proj1 C)) as S1. fold y in S1.
   pose proof (rem_nonneg ka (i+2) (S (2+t)) H3 ltac:(lia) ltac:(unfold expOK;lia)) as R0.
   pose proof (shrink_merge ka (i+2) (S (2+t)) W H3 R0) as S2.
   change (g<=W) in S2. clear - S1 S2 Whi. lia. }
 split;[exact Bd|]. split;[exact Paid|].
 eapply progress_trans;[exact Go|]. eapply progress_trans;[exact Up1|].
 eapply progress_trans;[exact Path|]. eapply progress_trans;[exact Up2|exact Step].
Qed.
End lin3i26_chain.
