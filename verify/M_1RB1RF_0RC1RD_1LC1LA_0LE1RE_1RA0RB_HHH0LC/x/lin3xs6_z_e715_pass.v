(* lin3xs6_z_e715_pass: lin3e715_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e715_pass. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg.
Import ListNotations.
From L3 Require Import lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e714_unit lin3e715_saved lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3e715_pass.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma rejoin r P q s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P ->
 margin r (p4 P) KV 1 q 3 s -> taggedGap P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) KE 1 q 3 d.
Proof.
 intros R L (Q & U) F ((A & B) & T).
 pose proof (big_price P L) as Y. pose proof (small_cost P q L U) as D.
 destruct (bounds _ _ _ _ _ _ _ R Y D F) as (m & M & H & C).
 destruct F as (F & _). destruct s as [[[j hd] p] I].
 pose proof F as (-> & _ & -> & E).
 assert (J:bres I=3) by (unfold bokP in E;lia).
 destruct (vmk_mgR KV hd q I g m ltac:(lia) M H
     ltac:(rewrite J;change (BQ q<=Z.of_N g)%Z;lia)) as (d & X & V & W).
 exists d. split;[exact X|]. split.
 - eapply vmk_sk;[exact X|exact F|]. rewrite T. reflexivity.
 - eexists. split;[exact V|]. rewrite J in W |- *.
   change (2*zl d=2*zl (KV,hd,q,I))%Z in W.
   change (lin3xs6_rel.dn r*zl (KV,hd,q,I)<=lin3xs6_rel.nu r*(m-256*p4 P))%Z in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*p4 P))%Z.
   lin3xs6_rel.resc.
Qed.
Lemma same_phase r P gs :
 (1<=r)%Z -> 128<=P -> Forall (taggedGap P) gs ->
 forall q s,64<=q -> q+length gs<=limit P ->
 margin r (p4 P) KE 1 q 3 s ->
 exists d,vtrain s gs=Some d /\ margin r (p4 P) KE 1 (q+length gs) 3 d.
Proof.
 intros R L G. induction G as [|g gs [X T] H IH];intros q s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (scale_marker r P KE 1 q 3 s g R L ltac:(lia) ltac:(discriminate) F X)
     as (u & E & J). rewrite T in J.
   cbn [vtrain]. rewrite E. replace (q+S (length gs)) with (S q+length gs) by lia.
   exact (IH (S q) u ltac:(lia) ltac:(lia) J).
Qed.
