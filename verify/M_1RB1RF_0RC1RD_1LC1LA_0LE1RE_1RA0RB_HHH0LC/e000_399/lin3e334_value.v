From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e227_relay lin3e221_full lin3e221_place lin3e115_entry lin3e223_token lin3e213_pair lin3e220_choice lin3e227_asc lin3e224_rear lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e36_res lin3e36_resK lin3e224_balance lin3e92_inv.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition child_value ka j d :=
 let x:=remT ka j (2+d) in
 ((outputPsi ka x + 5*outputMass ka x)/15+6)%Z.
Definition placed_at ka j d h f :=
 lowerGap ka h f (Z.to_N (child_value ka j d)).
Lemma place_value ka j d h f u x :
 3<=ka -> gates ka j d -> carryData ka j d u x ->
 lowerGap ka h f (bigToken u x) = placed_at ka j d h f.
Proof.
 intros K G C. destruct (carry_data _ _ _ _ _ K G C) as [_ [B _]].
 unfold placed_at,child_value. cbv zeta in B. rewrite <-B,Z.mul_comm,Z.div_mul by lia.
 replace (Z.to_N (Z.of_N (bigToken u x)-6+6)) with (bigToken u x) by lia.
 reflexivity.
Qed.
Theorem relay_value n N k i t nn l z z' Rt c :
 let ka:=level n in let j:=nextEight i in let d:=twoExtra t in
 let h:=nextEight j in let f:=twoExtra d in
 2*fourMore k<=N -> fitsK ka nn -> basePair ka k+10<=nn ->
 enables ka h f -> mergeOK ka (h+2) (S f) -> upperStep ka i t z z' ->
 Relay n N k i t l (denZ (upperP ka) z Rt) c ->
 exists dst, c -[tm]->+ dst /\
 PairInv n N (S (S k)) (S f) (Returned (countM ka (h+2) (S (2+f)))) l
    (frozenM ka (h+2) (S f) (placed_at ka j d h f) (denZ (upperP ka) z' Rt)) dst.
Proof.
 intros ka j d h f J F Y T T2 H (I & _ & L & G & A & s & m & u & x & B & C & ->).
 fold ka j d f in I,G,A,B,C |- *.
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
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (H u x C) as Asc.
 set (r:=denZ (upperP ka) z' Rt).
 set (W:=lowerGap ka h f (bigToken u x)).
 assert (M:enables ka (i6K ka b) f) by (rewrite E2;exact T).
 destruct (from_ascent ka nn b f (pending ka N (S k) l) u x _ _ _ _ _ Rt
   K F ltac:(lia) E3 M U (proj1 C) D Asc) as (V & mid & P & S1).
 rewrite E1 in P. rewrite E2 in V,S1. fold W r in V,S1.
 assert (Inv:PairInv n N (S k) (S f) (Placed W) l r mid).
 { unfold PairInv. cbv zeta. fold ka. rewrite (proj1 (base_next _ _ I0)).
   split;[lia|]. split;[unfold fourMore in J;lia|exact S1]. }
 assert (Q:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 fold ka b in V. unfold fourMore in J.
 destruct (ample_guard ka _ _ _ (upperP ka) K T2 ltac:(lia) V) as (O & _).
 assert (L1:i6K ka (basePair ka (S k))=h+2)
   by (rewrite (proj1 (base_next _ _ I0));unfold i6K,b,basePair in *;lia).
 assert (Move:PairMove n (S k) (S f) (Placed W) sameR (S f)
   (Returned (countM ka (h+2) (S (2+f)))) (frozenM ka (h+2) (S f) W)).
 { rewrite <-L1. apply (FullMove n (S k) nn);fold ka;
     [exact F|rewrite (proj1 (base_next _ _ I0));unfold b in *;lia|rewrite L1;exact T2|rewrite L1;exact O]. }
 destruct (pair_step n N (S k) _ _ _ _ _ _ l r mid ltac:(lia) Move Inv) as (dst & Path & End).
 exists dst. split.
 2: { rewrite <- (place_value ka j d h f u x K A C). exact End. }
 rewrite (split_pending ka N k l I0 ltac:(lia)). exact (progress_trans _ _ _ _ P Path).
Qed.
