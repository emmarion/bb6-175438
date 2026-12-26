From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e28_crit lin3e267_law lin3e272_gate lin3e272_suffix lin3e272_lift lin3e379_both lin3e288_higher lin3e288_lifts lin3e251_deposit lin3e41_fin lin3e40_w3 lin3e268_profile.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma width_six : N.of_nat (contactWidth 6)=8038740%N.
Proof.
 pose proof (proj2 contact_sizes) as H.
 change (Z.of_nat (S (front4 6))=4019369%Z) in H.
 unfold contactWidth. rewrite Nat2N.inj_add,Nat2N.inj_mul. lia.
Qed.
Local Open Scope Z_scope.
Lemma lifts_at_six : frozenLifts (contactWidth 6) (6+9) 0 (target 6 1).
Proof.
 intros a H. unfold frozenGate,freezeB,crB4,crB. rewrite width_six.
 assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
Local Open Scope nat_scope.
Theorem fourth_gates ka w :
 3<=ka -> frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 gates (higher ka (ka+9) (ka+10) w 0).
Proof.
 intros K L. apply upper_gates;[exact K| | |unfold width;rewrite Nat.add_0_r;exact L].
 - replace (width ka 0) with (ka+9) by (unfold width;lia). exact (Hj9 ka K).
 - replace (width ka 0) with (ka+9) by (unfold width;lia). pose proof (P3_ka ka K). lia.
Qed.
