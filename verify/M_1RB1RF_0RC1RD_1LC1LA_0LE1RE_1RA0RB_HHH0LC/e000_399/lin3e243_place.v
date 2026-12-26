From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e30_carry lin3e27_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e236_fresh lin3e236_deposit lin3e238_guard lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e241_size lin3e214_end lin3e227_room lin3e42_fast lin3e221_loop lin3e213_train lin3e216_room lin3e40_lvg lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pre3 ka := InvL (front3 ka) (ka+7) (c3h ka) lam3 (kap3K ka) (lo3K ka) (M3K ka).
Definition zone3 ka st := [lvOf (front3 ka) st].
Definition post3 ka r y : lst :=
 let P:=front3 ka in let G:=N.of_nat (y-2) in
 ([r],topSix ka,Some (Z.to_N (gz G+4*r-KR P-tollL P)),None).
Lemma front_room n y :
 let ka:=level n in
 p4 (odd4 n)<=Z.of_nat y ->
 B0of (front3 ka) (M3K ka)<=Z.of_N (N.of_nat (y-2)).
Proof.
 intros ka Y. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 apply large_B0.
 - exact (regA_PL ka 2 K).
 - unfold M3K. change (PL ka 2) with (front3 ka).
   generalize (4^Z.of_nat (front3 ka)). intro. lia.
 - set (P:=front3 ka).
   assert (Q:(S (S (S (S (S (S (P+P))))))<=odd4 n)%nat).
   { pose proof (proj1 (deposit_scale n)). unfold odd4,even4,P,ka. lia. }
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H.
   pose proof (four_pos P). nia.
Qed.
Theorem initial_front n r y X :
 let ka:=level n in
 p4 (odd4 n)<=Z.of_nat y -> allows3 ka r ->
 AscV (front3 ka) (Z.of_N X) r (zone3 ka (freshL [] y)) X (zone3 ka (post3 ka r y)) /\
 pre3 ka (post3 ka r y).
Proof.
 intros ka H (F & C).
 pose proof (lvg3_K ka ltac:(unfold ka,level;lia)) as V.
 change (PL ka 2) with (front3 ka) in V.
 assert (U:pre3 ka (freshL [] y)) by (split;[apply TrGL_nil|exact (front_room n y H)]).
 destruct (lvG_place _ _ _ _ _ _ _ _ _ _ _ V (Z.of_N X) r [] (N.of_nat (y-2)) None []
   U F C) as (A & B & _).
 rewrite N2Z.id in A. exact (conj A B).
Qed.
