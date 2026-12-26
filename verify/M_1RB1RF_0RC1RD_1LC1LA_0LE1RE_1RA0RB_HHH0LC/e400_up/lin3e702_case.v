From L3 Require lin3e27_geo lin3e697_pair lin3e699_pin lin3e701_bits lin3e702_bits lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
Local Open Scope Z_scope.
Local Opaque lin3e699_guard.lastTurn.
From L3 Require Import lin3e697_pair lin3e699_pin lin3e702_bits lin3e701_bits.
Local Open Scope Z_scope.
Definition lowerBand k q :=
 let x:=1021*256*1021*measured k q in 8*x<2^pK k<=10*x.
Lemma lower_multiplier k q :
 lowerBand k q -> fourthBand k q.
Proof. unfold lowerBand,fourthBand. cbv zeta. lia. Qed.
Lemma lower_ratio k q a :
 0<=a -> pK k=a+28 ->
 2^a<=lam2^Z.of_nat (q+2)*(9*Yq k 20 5) ->
 lam2^Z.of_nat (q+2)*(8*Yq k 20 5)<=2^a ->
 lowerBand k q.
Proof.
 intros A E L H. unfold lowerBand,measured.
 set (y:=Yq k 20 5) in *. set (l:=lam2^Z.of_nat (q+2)) in *.
 replace (l*(8*y)) with (8*(y*l)) in H by ring.
 replace (l*(9*y)) with (9*(y*l)) in L by ring.
 pose proof (Z.pow_pos_nonneg 2 a ltac:(lia) A).
 rewrite E,Z.pow_add_r by lia. change (2^28) with 268435456. lia.
Qed.
Lemma lower_seven : lowerBand 7 3484.
Proof.
 refine (lower_ratio 7 3484 125579 _ _ tighter_floor low_ceiling).
 - vm_compute;discriminate.
 - rewrite scale_seven. reflexivity.
Qed.
