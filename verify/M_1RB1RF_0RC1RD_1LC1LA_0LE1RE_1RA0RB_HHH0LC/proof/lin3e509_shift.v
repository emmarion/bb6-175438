From L3 Require Import d40_to_r20_jumpc e35_to_e36_word e38_to_e772_index e503_to_e537_digit.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require lin3s7_blk lin3e9_inv lin3e15_cross.
Import lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e15_cross lin3e35_mwin lin3e503_price lin3e503_base lin3e503_back.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma keep_tail u w : okW (u++w) -> okW w.
Proof.
 induction u as [|a u IH];[auto|]. intros [H _]. exact (IH H).
Qed.
Lemma retain_ok y p h : (h<=p)%nat -> okW (lowW y p) -> okW (lowW y h).
Proof.
 intros K H. replace p with (p-h+h)%nat in H by lia.
 rewrite lowW_app in H. exact (keep_tail _ _ H).
Qed.
Lemma extend_ok y k u v :
 okS u=okGS u -> okS v=okGS v -> more (okGS u) (okGS v) ->
 okW (lowW y k++u) -> okW (lowW y k++v).
Proof.
 intros U V H A.
 replace (lowW y k) with (above_base y 0 k).
 2:{ pose proof (base_split y 0 k) as L. cbn [lowW Nat.add] in L. rewrite app_nil_r in L. symmetry. exact L. }
 replace (lowW y k) with (above_base y 0 k) in A.
 2:{ pose proof (base_split y 0 k) as L. cbn [lowW Nat.add] in L. rewrite app_nil_r in L. symmetry. exact L. }
 destruct (ok_complete _ A) as (l & s & E).
 pose proof (follows y 0 k u v H) as F. rewrite <-!ordinary in F by assumption. rewrite E in F.
 destruct (okS (above_base y 0 k++v)) as [[m t]|] eqn:B;[exact (proj1 (okS_ok _ _ _ B))|contradiction].
Qed.
Theorem shifted_ok x h : (2<=h)%nat -> x mod 64=32 ->
 okW (lowW x h) ->
 okb (lowW (4*x+32) (S h))=true /\ okb (lowW (4*(4*x+28)) (h+1))=true.
Proof.
 intros H D O. set (k:=(h-2)%nat).
 replace h with (k+2)%nat in O by (unfold k;lia).
 rewrite lowW_app in O. change (4^N.of_nat 2) with 16 in O.
 rewrite (lowW_mod x 2) in O. change (4^N.of_nat 3) with 64 in O. rewrite D in O.
 pose proof (N.div_mod x 64 ltac:(lia)) as T. rewrite D in T.
 assert (Q:x/16=4*(x/64)+2) by (symmetry;apply (N.div_unique _ _ _ 0);lia).
 rewrite Q in O.
 split.
 - replace (S h) with (k+3)%nat by (unfold k;lia). rewrite lowW_app.
   change (4^N.of_nat 3) with 64. rewrite (lowW_mod _ 3).
   change (4^N.of_nat 4) with 256.
   replace ((4*x+32) mod 256) with 160 by (apply (N.mod_unique _ _ (x/64));(clear - D T;lia)).
   replace ((4*x+32)/64) with (4*(x/64)+2) by (apply (N.div_unique _ _ _ 32);(clear - D T;lia)).
   destruct (ok_complete _ (extend_ok (4*(x/64)+2) k (lowW 32 2) (lowW 160 3) eq_refl eq_refl
     ltac:(vm_compute;split;congruence) O)) as (a & b & E). exact (okS_okb _ _ _ E).
 - assert (B:okW (lowW (4*(4*x+28)) (k+4))).
   { rewrite lowW_app. change (4^N.of_nat 4) with 256.
     rewrite (lowW_mod _ 4). change (4^N.of_nat 5) with 1024.
     replace ((4*(4*x+28)) mod 1024) with 624 by (apply (N.mod_unique _ _ (x/64));(clear - D T;lia)).
     replace ((4*(4*x+28))/256) with (4*(x/64)+2) by (apply (N.div_unique _ _ _ 112);(clear - D T;lia)).
     exact (extend_ok (4*(x/64)+2) k (lowW 32 2) (lowW 624 4) eq_refl eq_refl ltac:(vm_compute;split;congruence) O). }
   destruct (ok_complete _ (retain_ok _ (k+4) (h+1) ltac:(unfold k;lia) B)) as (a & b & E).
   exact (okS_okb _ _ _ E).
Qed.
