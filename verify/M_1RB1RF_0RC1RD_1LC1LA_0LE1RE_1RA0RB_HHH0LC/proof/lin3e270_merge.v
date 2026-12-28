From L3 Require Import c7_to_e531_head e270_land_to_land e28_to_e28_merge e39_to_w48_pow e9_to_e16_pi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3s7_blk.
Import lin3s7_blk lin3r20_jumpc lin3e28_merge lin3e38_win.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e267_law lin3e267_small lin3e269_upper lin3e270_range lin3e270_words.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma neg_dm X h : 0<X -> X<4^N.of_nat h ->
 Z.to_N ((-Z.of_N X) mod 4^Z.of_nat (S (S h))) =
  4^N.of_nat (S (S h))-X.
Proof.
 intros L U. set (M:=4^N.of_nat (S (S h))).
 assert (E:(4^Z.of_nat (S (S h)))%Z=Z.of_N M) by (symmetry;apply powN).
 assert (D:X<M) by (unfold M;rewrite !lin3s7_blk.pow4_S;lia).
 rewrite E. replace (-Z.of_N X)%Z with
   (Z.of_N M-Z.of_N X+(-1)*Z.of_N M)%Z by ring.
 rewrite Z_mod_plus_full,Z.mod_small by lia. lia.
Qed.
Lemma merge_word X P h :
 (2<=h)%nat -> (2*h+h+2<=P)%nat -> 8*N.of_nat P+11<=4^N.of_nat h ->
 0<X -> X<4^N.of_nat h -> X mod 4=0 ->
 okb (lowW X (S h))=true -> okb (lowW (4*X) (S h))=true ->
 mwin false P h h (4^N.of_nat (S (S h))-X)=true.
Proof.
 intros H L B U V M O Y.
 set (D:=4^N.of_nat (S (S h))).
 assert (DE:D=16*4^N.of_nat h) by (unfold D;rewrite !lin3s7_blk.pow4_S;lia).
 assert (A:Tv (lowW X (S h))=X) by (apply full_value;[exact M|fold D;lia]).
 assert (A4:Tv (lowW (4*X) (S h))=4*X).
 { apply full_value;[rewrite N.mul_comm;apply N.Div0.mod_mul|fold D;lia]. }
 assert (G:(D-X) mod 4=0).
 { pose proof (N.div_mod X 4 ltac:(lia)) as F. rewrite M in F.
   replace (D-X) with ((4*4^N.of_nat h-X/4)*4) by lia. apply N.Div0.mod_mul. }
 apply (mwinF_word P h h (D-X) (lowW X (S h)) (lowW (4*X) (S h)) H
    (le_n _) L ltac:(lia) G ltac:(lia)).
 - fold D. rewrite A. replace (D-(D-X)) with X by (clear - A4 B D DE G H L U V;lia). apply N.mod_small. clear - B D DE H L V;lia.
 - apply NF_lowW.
 - apply lin3r20_jumpc.lowW_length.
 - exact O.
 - fold D. rewrite A. lia.
 - rewrite A. exact V.
 - rewrite A,A4. reflexivity.
 - apply NF_lowW.
 - rewrite lin3r20_jumpc.lowW_length. lia.
 - exact Y.
Qed.
Local Opaque target sizeAt.
Theorem higher_merge ka i :
 (3<=ka)%nat -> (3<=i)%nat ->
 mwin false (sizeAt ka i) (span ka i) (span ka i) (shortDm ka (span ka i) i)=true.
Proof.
 intros K I0. pose proof (in_range ka i K) as R.
 set (X:=Z.to_N (target ka i)).
 assert (E:Z.of_N X=target ka i) by (unfold X;rewrite Z2N.id;[reflexivity|unfold room in R;lia]).
 destruct (room_nat _ _ _ _ R E) as (L & B & _ & U).
 assert (D:Z.of_N (4*X+20)=(4*target ka i+20)%Z) by lia.
 unfold shortDm. rewrite <-D,neg_dm by lia.
 apply (merge_word (4*X+20) (sizeAt ka i) (span ka i) ltac:(unfold span;lia)
    L B ltac:(lia) U).
 - replace (4*X+20) with ((X+5)*4) by lia. apply N.Div0.mod_mul.
 - exact (proj1 (upper_word ka i 4 20 _ (S (span ka i)) K I0
    (or_intror (or_intror (or_introl (conj eq_refl eq_refl)))) D ltac:(unfold span;lia))).
 - exact (proj1 (upper_word ka i 16 80 (4*(4*X+20)) (S (span ka i)) K I0
    (or_intror (or_intror (or_intror (conj eq_refl eq_refl)))) ltac:(lia) ltac:(unfold span;lia))).
Qed.
