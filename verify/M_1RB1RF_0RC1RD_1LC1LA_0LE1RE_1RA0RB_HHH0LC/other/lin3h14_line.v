From Coq Require Import Arith NArith ZArith Lia List.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e92_inv lin3e224_class lin3e227_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation massZ ka x := (vL lam2 (kap2K ka) x) (only parsing).
Theorem mass_form ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka i t)=magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)).
Proof.
 intros K E. unfold balanceAt. rewrite factor_balance.
 rewrite (vv_tok ka K i (2+t)%nat ltac:(lia) E). reflexivity.
Qed.
Lemma yq_shift ka i j :
 (2<=j)%nat -> expOK i j -> Yq ka (i+3) (S j)=16336*Yq ka i j.
Proof.
 intros J E. unfold expOK in E. unfold Yq. rewrite !p2_pow.
 replace (S j-2)%nat with (S (j-2)) by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (4*Z.of_nat (i+3)-6-8*Z.succ (Z.of_nat (j-2)))
   with (4+(4*Z.of_nat i-6-8*Z.of_nat (j-2))) by lia.
 rewrite Z.pow_add_r by lia. change (2^4) with 16. ring.
Qed.
Theorem shift_mass ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka (i+3) (S t))=16336*massZ ka (balanceAt ka i t).
Proof.
 intros K E.
 rewrite (mass_form ka (i+3) (S t) K) by (unfold expOK in *;lia).
 rewrite (mass_form ka i t K E).
 change (2+S t)%nat with (S (2+t)).
 rewrite (yq_shift ka i (2+t) ltac:(lia) E). ring.
Qed.
