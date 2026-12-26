From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e136_gap lin3e213_contact lin3e213_train lin3e214_end lin3e216_room lin3e38_lvk lin3e240_guard.
Import ListNotations.
From L3 Require Import lin3e242_limit lin3e242_fall lin3e249_fall lin3e249_guard lin3e249_room lin3e631_death lin3e246_mass lin3e249_pass lin3e249_end lin3e249_range lin3e190_merge lin3b1_jump lin3t_round lin3r20_round lin3e292_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition windowPay p q y := p4 (p+q)+2<=y<=8192*p4 (p+q).
Lemma B_window q p D B :
 scales4 q (S p) -> p4 q<=2*D -> 2*D<3*p4 q -> Z.of_nat B<=256*p4 q ->
 windowPay p q (credit4 q (S p) D B).
Proof.
 intros A L U M. pose proof (proj1 A). pose proof (proj2 A).
 pose proof (ending_bounds q (S p) _ A (wake_band q D ltac:(destruct A as [_ F];lia) L U)) as E.
 pose proof (frozen_cells (S p) H).
 pose proof (compare_p4 q (p+q) ltac:(lia)).
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 unfold windowPay,credit4,finalSize in *. change (2+(S p+q))%nat with (S (S (S (p+q)))) in *. rewrite ?fourS in *. lia.
Qed.
Lemma V_window q p D B :
 scales5 q (S p) -> p4 q<=2*D -> 2*D<3*p4 q -> Z.of_nat B<=256*p4 q ->
 windowPay p q (token5 q (S p) D B).
Proof.
 intros A L U M. pose proof A as [[J K] _].
 assert (W:within5 q (value q D)).
 { pose proof (scale_square q ltac:(lia)). pose proof (base_range q). unfold within5,value. nia. }
 destruct (train5_bounds _ _ _ A W) as (_ & X & Y).
 assert (G:forall f,lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { intro f. unfold lin3e190_merge.bias,normal. cbn [baseF tlen tc length]. lia. }
 pose proof (p4_Lp (S p)).
 pose proof (compare_p4 q (p+q) ltac:(lia)).
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 unfold windowPay,token5,word5,endV5,final5. rewrite G.
 change (S p+q)%nat with (S (p+q)) in *. rewrite ?fourS in *. lia.
Qed.
Lemma D_window q p D B :
 scales4 q (S (S p)) -> p4 q<=2*D -> 2*D<3*p4 q -> Z.of_nat B<=256*p4 q ->
 windowPay p q (deathPay q (S (S p)) D B).
Proof.
 intros A L U M. pose proof A as [J K].
 assert (H:p4 q<=3*value q D).
 { pose proof (scale_square q ltac:(lia)). pose proof (base_range q). unfold value. nia. }
 pose proof (proj2 (train_lower _ _ _ A H)) as X.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q (S (S p)) D ltac:(lia) ltac:(unfold value;lia)) as Y.
 pose proof (mass_formula (S (S p))).
 pose proof (compare_p4 q (p+q) ltac:(lia)).
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 unfold windowPay,deathPay,trainOut in *.
 change (S (S p)+q)%nat with (S (S (p+q))) in *. rewrite ?fourS in *. lia.
Qed.
