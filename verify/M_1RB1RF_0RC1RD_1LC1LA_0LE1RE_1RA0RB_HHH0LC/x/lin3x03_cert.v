From L3 Require lin3e20_zone lin3e223_place lin3e267_law lin3e271_full lin3e272_gate lin3e272_lift lin3e272_suffix lin3e28_crit lin3e35_kap lin3e38_lvl lin3e514_deficit lin3e534_size lin3i31_cert.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e38_lvl lin3e534_size.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e267_law lin3i31_cert.
Local Open Scope Z_scope.
Lemma p0_twentyone : Z.of_nat (P0K 21)=33718356585127.
Proof. unfold P0K. rewrite N_nat_Z. reflexivity. Qed.
Theorem twentyone_cert : certW 21 29.
Proof.
 pose proof p0_twentyone as P0.
 eapply (cert_of 21 29 _ 1078987410724136 _ 2157974821448276%N).
 - lia.
 - unfold upstairs,lin3e223_place.upperP,Pnx. lia.
 - unfold PbK. lia.
 - vm_compute. reflexivity.
 - unfold upstairs,lin3e223_place.upperP,Pnx,PK. lia.
 - unfold lin3e534_size.extent,upstairs,lin3e223_place.upperP,Pnx,PK. lia.
 - vm_compute. reflexivity.
 - vm_compute. reflexivity.
Qed.
Lemma width_twentyone : N.of_nat (lin3e272_lift.contactWidth 21)=8631899285793108%N.
Proof.
 pose proof p0_twentyone as H.
 unfold lin3e272_lift.contactWidth. rewrite (lin3e271_full.front_eq 21). cbn [lin3e38_lvl.PL]. unfold Pnx,PK. lia.
Qed.
Lemma lifts_twentyone : lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth 21) (21+9) 0 (lin3e267_law.target 21 1).
Proof.
 intros a H. unfold lin3e272_gate.frozenGate,lin3e272_suffix.freezeB,lin3e28_crit.crB4,lin3e28_crit.crB. rewrite width_twentyone.
 assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
