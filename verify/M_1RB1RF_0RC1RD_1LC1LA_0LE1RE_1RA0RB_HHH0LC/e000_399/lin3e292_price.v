From L3 Require Import lin3e20_zone lin3e213_train lin3e216_room lin3e233_middle.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e292_room lin3e38_lvk lin3e292_end lin3e292_choose.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge lin3e292_return lin3e237_value lin3e276_enter lin3e257_div lin3e16_turn lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma back_large o q p I B :
 separation q p -> lin3e233_middle.middle q I ->
 p4 (p+q)+2<=backValue o q p I B.
Proof.
 intros A M. destruct (train_ready o _ _ _ A M) as (K & G & _).
 pose proof (proj2 (train_lower _ _ _ K G)) as T.
 set (z:=heightAt o q p). fold (heightAt o q p) in T. fold z in T.
 assert (J:(20<=z)%nat) by (destruct A;unfold z,heightAt,widthAt;destruct o;lia).
 pose proof (p4_lin z ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 (p+q) z ltac:(unfold z,heightAt,widthAt;destruct o;lia)).
 unfold backValue,score,sizeAt. fold z.
 pose proof (four_pos (S (extent o z))).
 unfold exitValue,extent,waitDb in *. destruct o; cbv iota;lia.
Qed.
Definition reading P x g G :=
 price3 P x g / 15 - Z.of_N G - p4 (S (S (Pnx P))) + 4*Z.of_nat (S (Pnx P))+9.
Definition weight P x g G :=
 Z.to_nat (token P x g-5-price3 P x g/15+Z.of_N G).
Definition returned P x g G p :=
 let I:=reading P x g G in backValue (parity I) (S (Pnx P)) p I (weight P x g G).
Local Opaque p4 price3 token.
Lemma read_child P x g G s m :
 let q:=S (Pnx P) in
 measured_child P x g s m ->
 reading P x g G=atOdd q s G /\
 weight P x g G=mass (FO q t1) s (N.to_nat m) (N.to_nat G).
Proof.
 intros q (_ & E & J). fold q in E.
 assert (D:price3 P x g/15=psi (FO q tE) s) by lia.
 unfold reading,weight,atOdd. fold q. rewrite D. split;[reflexivity|].
 pose proof (psi_t1 q s) as T. unfold psi in T. unfold psi,mass. lia.
Qed.
