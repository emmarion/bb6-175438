From BusyCoq Require TM.
From L3 Require Import lin3e382_instances.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e223_place lin3e221_loop lin3e216_room lin3e213_train lin3r_round lin3r_rules lin3e368_opening lin3e42_fast lin3e9_unit lin3e245_fire lin3e380_budget lin3e9_inv lin3e251_action lin3e251_deposit lin3e253_space.
Import ListNotations.
From L3 Require Import lin3e384_deficit lin3e382_fund lin3e252_class lin3e306_gap lin3e306_descend lin3e306_contact lin3e40_w4 lin3e299_loose lin3e20_zone lin3e41_fin lin3e230_enter lin3e213_contact lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paidGap n h :=
 let P:=front4 (level n) in
 4100<=h /\ (2*Z.of_nat h<=p4 (PEof P))%Z.
Lemma gap_regular n h :
 let ka:=level n in let e:=exitHeight n in
 branch n=false -> (p4 e<=3*Z.of_nat h)%Z ->
 (Z.of_nat h<=152*p4 e)%Z -> paidGap n h.
Proof.
 intros ka e Br L H.
 pose proof (regular_deficit n Br) as E. fold ka e in E.
 pose proof (deficit_scale ka ltac:(unfold ka,level;lia)).
 pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat ka) ltac:(lia) ltac:(unfold ka,level;lia)) as A.
 change (16<=4^Z.of_nat ka)%Z in A. unfold installBound in E.
 pose proof (proj1 (regular_price n)) as B. fold ka e in B.
 assert (C:7<=e) by (unfold front4,Pnx in B;lia).
 pose proof (compare_p4 7 e C) as X. change (16384<=p4 e)%Z in X.
 assert (Y:S (S (S (S (S e))))<=PEof (front4 ka)) by (unfold PEof;lia).
 pose proof (compare_p4 _ _ Y) as M. rewrite !fourS in M.
 unfold paidGap. fold ka. lia.
Qed.
Definition hitStored ka v h l R :=
 let P:=front4 ka in
 point (PEof P) (deficit P v h) (contact_mass P v h) l (den R 0inf).
Definition hitData ka v h :=
 let P:=front4 ka in let q:=PEof P in let D:=deficit P v h in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\ ready q D (contact_mass P v h).
Theorem stored_contact n v h l s m G R :
 let ka:=level n in let P:=front4 ka in
 paidGap n h -> allows4 ka v ->
 (s<=2*LpN (fourthSize ka))%N ->
 (Z.of_N G-Z.of_N (bOf (fourthSize ka) s)=v)%Z ->
 hitData ka v h /\
 upAt P l s m G (den (stored4 ka h R) 0inf) -[tm]->+
 hitStored ka v h (ls l (btoks [bigToken s m])) R.
Proof.
 intros ka P (L & H) Ok S0a E.
 set (u:=(Z.of_nat h+tollL P)%Z).
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (F:short_gap P u) by (unfold short_gap,u;fold ka P in H;lia).
 assert (A:left_gap P u=h) by (unfold left_gap,u;rewrite Z.add_simpl_r;apply Nat2Z.id).
 assert (B:stored4 ka h R=runsZ P [loose P u] R).
 { rewrite stored_eq. unfold loose,u. replace (Z.to_N (Z.of_nat h+tollL P-tollL P)) with (N.of_nat h) by lia.
   reflexivity. }
 pose proof (loose_contact (d4K ka 0 0 0) v s m G u R l
   (regA_PL ka 3 K) (lvg4_K ka K) Ok F S0a E) as T.
 change (contact_info P v u /\
   upAt P l s m G (den (runsZ P [loose P u] R) 0inf) -[tm]->+
   contact_at P v u (ls l (btoks [bigToken s m])) (den R 0inf)) in T.
 unfold contact_info,contact_at in T. rewrite A in T. rewrite B. exact T.
Qed.
