From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e20_zone lin3e36_resK lin3e213_pair lin3e115_entry lin3e20_asc lin3e221_blocks lin3e221_place lin3e221_full lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e224_rear lin3e227_relay lin3e227_upper lin3e227_walk lin3e230_cross lin3e235_gaps lin3e230_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem return_relay n N k i t nn l rs u x Bs a Rt :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 let st':=refresh ka (balanceAt ka i t) rs a in
 let r:=denZ (upperP ka) (zone ka st') Rt in
 i0K ka+3<=2*k -> i+16=2*k+1 ->
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 gates ka j d -> gates ka h f -> carryData ka j d u x ->
 labelsU ka (balanceAt ka i t) rs u x Bs -> ge2 Bs -> (2<=a)%N ->
 exists mid dst w,
 PairInv n N (S k) (S f) (Placed w) l r mid /\
 Walk (relayLeft ka N k i t l) Bs a Rt -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Relay n N (fourMore k) j d l r dst.
Proof.
 intros ka j d h f st' r I L J F Y A T C V0 GB AA.
 assert (I0:i0K ka+1<=2*k) by lia.
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (b:=basePair ka k) in *.
 assert (E1:i4K ka b=j+6) by (unfold b,i4K,basePair,j,nextEight;lia).
 assert (E2:i6K ka b=h) by (unfold b,i6K,basePair,h,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) f).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=f) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,basePair;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (j+6) by (unfold i6K,b,basePair,j,nextEight;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact (proj1 (proj1 T))).
 destruct (hidden_walk ka nn b f (bigToken u x) (pending ka N (S k) l) r Bs a Rt
   K F ltac:(lia) E3 M U GB AA (gaps_reset _ _ _ _ _ _ _ _ V0)) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:PairInv n N (S k) (S f) (Placed W) l r mid).
 { unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I0)).
   split;[lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 assert (Q:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 rewrite <-E2 in T.
 destruct (finish_cycle n N k nn f W l r mid (upperP ka) I0 J F Y T Q V Inv)
   as (_ & _ & s' & m' & C' & Run).
 fold ka b in C',Run. rewrite E2 in C',Run,T.
 exists mid. eexists. exists W. split;[exact Inv|]. split.
 - unfold relayLeft. rewrite (split_pending ka N k l I0 ltac:(unfold fourMore in J;lia)). exact P.
 - split;[exact Run|]. unfold Relay. cbv zeta. fold ka d h f.
   split;[unfold fourMore;lia|]. split;[exact J|]. split;[unfold fourMore,j,nextEight;lia|].
   split;[exact A|]. split;[exact T|]. exists u,x,s',m'. exact (conj C (conj C' eq_refl)).
Qed.
