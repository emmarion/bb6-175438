From L3 Require lin3e111_conv lin3e213_train lin3e216_room lin3e221_loop lin3e476_step lin3e584_plan lin3e597_height lin3e608_fold lin3e618_counter lin3e618_gap lin3e618_low lin3e618_range lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e584_plan lin3e597_height lin3e93_sweep lin3e213_train lin3e111_conv.
Import ListNotations.
From L3 Require Import lin3e608_fold lin3e618_gap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD.
From L3 Require Import lin3e213_train lin3e216_room lin3e618_range.
Local Open Scope nat_scope.
Local Opaque contactHeight altitude lin3e573_guard.nextHeight lin3e35_kap.P0K.
From L3 Require Import lin3e618_counter lin3e618_low.
Local Open Scope nat_scope.
Lemma change_cap bare q : (foldChange bare q<=p4 (S q))%Z.
Proof. unfold foldChange. pose proof (p4_pos (S q)). destruct bare;lia. Qed.
Lemma total_room q e total :
 q+5<=e -> (Z.of_nat total<=p4 (e-4))%Z ->
 (Z.of_nat total+3*p4 (S q)<=p4 (e-3))%Z.
Proof.
 intros H U. pose proof (compare_p4 (S q) (e-4) ltac:(lia)).
 replace (e-3) with (S (e-4)) by lia. rewrite (fourS (e-4)). lia.
Qed.
Definition lengthFits m bare q total :=
 let k:=level m in let e:=altitude k 1 in
 contactHeight k+3<=reserve_at bare q /\ q+5<=e /\ (Z.of_nat total<=p4 (e-4))%Z.
Theorem length_suffices m bare q total I src :
 foldGate m bare q total I src -> lengthFits m bare q total ->
 fitsExcursion m bare q total I.
Proof.
 intros G (H & S0 & L). split;[exact H|].
 split;[unfold sizeLimit;destruct bare;lia|].
 pose proof (gate_counter _ _ _ _ _ _ G).
 pose proof (change_cap bare q).
 pose proof (small_offset m q (contact_floor _ _ _ H)).
 pose proof (total_room _ _ _ S0 L).
 unfold priceLimit. lia.
Qed.
