From L3 Require lin3z07_g1r.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e201_law lin3e201_apply lin3e203_ret lin3e203_parent lin3e202_five lin3e202_pay.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition allowanceB t := (8*4^N.of_nat (front t)+4*N.of_nat (front t)+12)%N.
Lemma room_easy t b :
 (allowanceB t + 4^N.of_nat (sizeV t + 3)<= b)%N ->
 roomV t (N.to_nat b).
Proof.
 intro H. unfold roomV,power.
 pose proof (needed_lt t (allowanceB t) (N.le_refl _)) as K.
 assert (E:Z.of_N (4^N.of_nat (sizeV t+3)) = (4^Z.of_nat (sizeV t+3))%Z).
 { rewrite N2Z.inj_pow. f_equal. lia. }
 lia.
Qed.
Lemma room_five : roomV (t0 1) (N.to_nat rear).
Proof.
 rewrite five_t. apply room_easy.
 eapply N.le_trans;[|exact (proj1 (N.leb_le _ _) lin3z07_g1r.plenty)].
 apply N.leb_le. vm_compute. reflexivity.
Qed.
