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
From L3 Require Import lin3e36_res lin3e20_zone lin3e36_resK lin3e115_entry lin3e137_cnt lin3e221_blocks lin3e221_place lin3e221_full lin3e221_loop lin3e223_place lin3e223_token lin3e223_cycle lin3e224_rear lin3e227_asc lin3e227_relay lin3e368_origin lin3e369_relay lin3e334_value lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem exact_relay n irr k i t nn l z z' Rt c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 2*fourMore k<=cntA (S n) irr -> fitsK ka nn -> pairBase ka irr k+10<=nn ->
 enables ka h f -> upperStep ka i t z z' ->
 RelayAt n irr k i t l (denZ (upperP ka) z Rt) c ->
 let w:=placed_at ka j d h f in
 exists mid, c -[tm]->+ mid /\ (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 slot n irr (S k) (S f) (Placed w) l (denZ (upperP ka) z' Rt) mid.
Proof.
 intros ka j d h f J F Y T H (I & _ & L & G & A & s & m & u & x & B & C & ->) w.
 fold ka j d f in I,G,A,B,C |- *.
 unfold relayIndex in L.
 assert (I0:i0K ka+2<=firstIndex irr k) by lia.
 assert (K:3<=ka) by (unfold ka,level;lia).
 set (b:=pairBase ka irr k) in *.
 assert (E1:i4K ka b=j+6) by (unfold b,i4K,pairBase,j,nextEight;lia).
 assert (E2:i6K ka b=h) by (unfold b,i6K,pairBase,h,j,nextEight;lia).
 assert (E3:token_floor ka (i4K ka b) f).
 { apply less_floor. eapply floor_out with (nn:=nn) (b:=b-2) (t:=f) in K.
   - replace (i6K ka (b-2)) with (i4K ka b) in K by (unfold i6K,i4K,b,pairBase;lia). exact K.
   - exact F.
   - lia.
   - replace (i6K ka (b-2)) with (j+6) by (unfold i6K,b,pairBase,j,nextEight;lia).
     exact (proj1 (proj2 (proj2 (proj2 A)))). }
 pose proof (proj1 (carry_data _ _ _ _ _ K A C)) as U.
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (H u x C) as Asc.
 set (r:=denZ (upperP ka) z' Rt).
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact T).
 destruct (from_ascent ka nn b f (restAt ka irr (cntA (S n) irr) (S k) l) u x _ _ _ _ _ Rt
   K F ltac:(lia) E3 M U (proj1 C) D Asc) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:slot n irr (S k) (S f) (Placed W) l r mid).
 { unfold slot. cbv zeta. fold ka. rewrite (proj2 (index_step _ _ _ I0)).
   split;[unfold firstIndex in *;lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 unfold w. rewrite <- (place_value ka j d h f u x K A C).
 exists mid. split;[|exact (conj V Inv)].
 rewrite (split_at ka irr (cntA (S n) irr) k l I0 ltac:(unfold fourMore in J;lia)). exact P.
Qed.
