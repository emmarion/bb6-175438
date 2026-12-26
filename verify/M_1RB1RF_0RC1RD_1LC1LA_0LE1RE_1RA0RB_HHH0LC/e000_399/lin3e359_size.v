From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e204_marker lin3e204_room lin3e38_lvk lin3e208_gaps lin3e197_turn lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stretch a b : S (S a)<=b -> (16*p4 (S a)<=p4 (S b))%Z.
Proof.
 intro H. pose proof (compare_p4 (S (S (S a))) (S b) ltac:(lia)) as E.
 rewrite (base_scale (S a)), (base_scale a) in E. lia.
Qed.
Lemma regular_exit p G : 10<=p -> permit p G ->
 (p4 (S (wide p))<=top_exit p G<=3*p4 (S (wide p)))%Z.
Proof.
 intros H M. destruct (child_path _ _ M) as (W & n & (L & V & _) & _).
 pose proof (Ew_ub W) as B. rewrite L,V,<-p4_eq in B.
 pose proof (span_limit _ _ ltac:(exact (Nat.le_trans 5 10 p ltac:(lia) H)) M).
 pose proof (wide_floor _ _ M).
 pose proof (stretch p (wide p) ltac:(unfold wide;lia)).
 unfold top_exit,wide in *. lia.
Qed.
Lemma regular_supply ka i c x y :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 let p:=P0K ka in
 (Z.of_nat (payDb p)<=Z.of_nat (beyondDb ka i x y)<=3*p4 (S (wide p)))%Z.
Proof.
 intros H J C D Y p.
 destruct (lin3e204_room.room _ _ _ _ H J C D) as (_ & _ & A & B).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 pose proof (regular_exit _ _ P (enabled ka i c H ltac:(lia) C)).
 pose proof (stretch (PbK ka) (wide (P0K ka)) ltac:(unfold wide,PbK;lia)).
 pose proof (p4_Lp (PbK ka)).
 pose proof (lin3e38_lvk.p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as L. rewrite <-p4_eq in L.
 pose proof (four_pos (P0K ka)).
 unfold beyondDb,gdead,endI,postI.
 replace (S (PbK ka)-1) with (PbK ka) by lia. rewrite base_scale.
 unfold p,payDb. unfold backI,PbK in *. lia.
Qed.
