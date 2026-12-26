From L3 Require lin3e213_train lin3e223_place lin3e257_budget lin3e257_forget lin3e257_measured lin3e259_index lin3e27_geo lin3e288_reserve lin3e38_k2 lin3e41_tow lin3e504_hist lin3e534_land lin3e540_blocks lin3e542_clock lin3e544_head lin3e549_bounds lin3e549_fee lin3e549_field lin3e549_second lin3e551_path lin3e551_read.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e288_reserve lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_fee lin3e257_budget lin3e257_forget lin3e549_field lin3e257_measured lin3e259_index lin3e504_hist lin3e534_land lin3e223_place lin3e549_bounds lin3e549_second lin3e544_head lin3e540_blocks lin3e542_clock lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e551_path.
Local Open Scope nat_scope.
Definition launch u := 4*S (S u).
Definition restoredHead ka u w :=
 exists G, visible w=(markerAt 2 (launch u),G,None,None) /\
   rich (upperP ka) G /\ Z.of_N G=normalGap ka u.
Lemma base_fields ka u z :
 rootShape ka (4*u) z -> exists G, visible z=(2*u,G,None,None).
Proof.
 intro H. destruct (root_visible _ _ _ H) as [A B].
 unfold clockAt in A. rewrite Nat.mul_comm,Nat.mod_mul in A by lia.
 rewrite (proj1 (markers_four u)) in B.
 destruct (visible z) as [[[m G] [a|]] [b|]];try discriminate.
 exists G. cbn [markers] in B. subst m. reflexivity.
Qed.
Lemma core_id d ka u :
 dlam d=lam2 -> dkap d=kap2K ka ->
 cycleCore d (due ka 0) (4*u+3) (2*u+1)=core0 ka u.
Proof. intros L U. unfold cycleCore. rewrite L,U. reflexivity. Qed.
Local Opaque core0 due fromRow.
Lemma start_sight ka u G z :
 6<=ka -> visible z=(2*S u,G,None,None) ->
 sight ka (4*S u) z=cycleInput (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G.
Proof.
 intros K Y. unfold sight,cycleInput. rewrite Y.
 replace (2*S u) with (S (2*u+1)) by lia.
 replace (4*S u) with (S (4*u+3)) by lia.
 rewrite <-(starting_at ka (S (4*u+3)) K). reflexivity.
Qed.
Lemma restored_token d x :
 rich (dP d) (paidGap d x) -> Z.of_N (paidGap d x)=(fromRow d x-2)%Z.
Proof.
 unfold paidGap,rich. generalize (fromRow d x). intro v. intro B.
 pose proof (lin3e213_train.four_pos (dP d)) as U.
 assert (0<Z.of_N (Z.to_N v-2))%Z by nia. lia.
Qed.
Lemma gap_restored ka u a p z b e w d :
 6<=ka -> schedule ka (4*S u) 4 a p z b e w ->
 rootShape ka (4*S u) z -> phaseAt ka (4*S u) a p z d ->
 restoredHead ka u w.
Proof.
 intros K T R D.
 pose proof (sight_path ka (4*S u) 4 _ _ _ _ _ _ _ K ltac:(lia) T R D) as E.
 pose proof (funded_four ka (4*S u) _ _ _ _ _ _ _ K ltac:(lia)
    ltac:(rewrite Nat.mul_comm;apply Nat.mod_mul;lia) T R D) as B.
 destruct (base_fields _ _ _ R) as [G V].
 rewrite (start_sight _ _ _ _ K V) in E.
 destruct (fields_cycle (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G
   ltac:(change (2<=lam2)%Z;unfold lam2;lia) ltac:(lia)) as (_ & _ & A & _).
 rewrite A in E. apply (f_equal (@snd Z fields)) in E.
 cbn [sight cycleInput snd] in E.
 rewrite (core_id (lowD ka 3) ka u eq_refl eq_refl) in E.
 set (v:=core0 ka u) in *.
 exists (paidGap (lowD ka 3) v). split.
 - unfold launch. rewrite (proj1 (markers_four (S (S u)))),E.
   replace (2*S (S u)) with (S (S (S (2*u+1)))) by lia. reflexivity.
 - unfold fundedHead in B. rewrite E in B. cbn [fst snd] in B.
   split;[exact B|]. exact (restored_token (lowD ka 3) v B).
Qed.
