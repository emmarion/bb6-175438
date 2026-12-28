(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import d0_to_e18_cycle e221_to_e308_gate e306_to_e534_residue e35_to_e702_origin e481_to_e597_fixed e495_to_e498_short e508_to_e510_size.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e575_fit.
Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e20_zone lin3e223_place lin3e511_price lin3e514_deficit Znumtheory lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Definition size4 ka := (2*S (Pnx (upstairs ka))+2)%nat.
Definition frozenFit ka t r w :=
 (14<=t<=ka /\ t<=r /\ r<=100*ka)%nat /\
 240*Z.of_nat r<=p4 t /\ (15|w) /\ (p4 t|w) /\
 323285<=323285+87*w /\ 32*(323285+87*w)<=p4 r /\
 1600000<=1600000+30*w /\ 32*(1600000+30*w)<=p4 r.
Lemma amount4_fit ka t r w : (60<=ka)%nat -> frozenFit ka t r w ->
 exists y:N, 15*Z.of_N y=(323285+87*w)+p4 ka*(1600000+30*w) /\
 4*Z.of_nat (size4 ka)+7<=Z.of_N y /\ 8*Z.of_N y<p4 (ka+r).
Proof.
 intros K (_ & _ & [b E] & _ & C & D & F & G). pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 set (x:=128219+320000*Z.of_N (lK ka)+b*(87+30*p4 ka)).
 assert (A:15*x=(323285+87*w)+p4 ka*(1600000+30*w)).
 { unfold x. rewrite E. ring_simplify. lia. }
 pose proof (quad_pos ka).
 pose proof (upper_level ka ltac:(lia)) as P.
 assert (B:4*Z.of_nat (size4 ka)+7<=x) by (unfold size4,upstairs,Pnx;nia).
 exists (Z.to_N x). rewrite Z2N.id by lia. rewrite (quad_plus ka). refine (conj A (conj B _)). clear - A C D F G H. nia.
Qed.
Lemma frozen_space ka t r w : (60<=ka)%nat -> frozenFit ka t r w ->
 let h:=(ka+r-1)%nat in
 (4<=h /\ 2*S h<=P0K ka /\ 2*h+h+2<=size4 ka /\ S h<=Pnx (upstairs ka))%nat /\
 8*Z.of_nat (size4 ka)+7<=p4 h.
Proof.
 intros K [(J & U & R) _]. pose proof (lK_Z ka ltac:(lia)) as D. rewrite <-p4_eq in D.
 pose proof (scale_bound ka ltac:(lia)) as X.
 intros h. split.
 - unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia.
 - assert (A:(ka+10<=h)%nat) by (unfold h;lia).
   pose proof (quad_le _ _ A) as B. rewrite quad_plus in B. change (p4 10) with 1048576 in B.
   pose proof (upper_level ka ltac:(lia)). pose proof (quad_pos ka).
   unfold size4,upstairs,Pnx. lia.
Qed.
End lin3e575_fit.

Module lin3e575_words.
Import lin3s7_blk Znumtheory lin3e510_spans lin3e575_fit lin3e93_sweep.
Local Open Scope Z_scope.
Lemma frozen_words ka t r w y :
 frozenFit ka t r w ->
 15*Z.of_N y=(323285+87*w)+p4 ka*(1600000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 64=28)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros ((T & J & _) & V & [u Eq] & [q Q] & C & L & _) E h M a U.
 destruct (two_words 11 t ka r 323285 5 4 (323285+87*w) (1600000+30*w) y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) J V
   ltac:(exists (87*q);rewrite Q;ring) ltac:(intros [v F];rewrite Eq in F;clear - F;lia) ltac:(lia) ltac:(lia) E U) as (Low & W).
 split;[exact (proj1 (Low 3%nat 1%N ltac:(lia)))|]. split;[exact (proj2 (Low 1%nat 0%N ltac:(lia)))|exact W].
Qed.
End lin3e575_words.
