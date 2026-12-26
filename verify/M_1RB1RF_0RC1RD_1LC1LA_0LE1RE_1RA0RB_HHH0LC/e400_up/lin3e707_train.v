From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_int lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e707_guard lin3e707_cost lin3e17_val lin3e707_token lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ceiling k := (4*P0K k+16)^2.
Definition snug k := safeFold (p4 (PK k)).
Lemma broad_read k j h q b s g :
 3<=k -> 64<=q<=ceiling k -> j<>KV -> snug k j h q b s ->
 broad k g -> exists d,vmk s g=Some d /\ snug k j h (S q) (rN g) d.
Proof.
 intros K (Q & U) J F (L & H).
 destruct (large_scale k K) as (A & B & C).
 apply safe_marker with (b:=b);try assumption;try lia.
 pose proof (small_cost (P0K k) q ltac:(lia) U).
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Theorem broad_train k j h gs g :
 3<=k -> j<>KV -> Forall (broad k) gs -> broad k g ->
 forall q b s,64<=q -> q+length gs+1<=ceiling k ->
 snug k j h q b s ->
 exists d,vtrain s (gs++[g])=Some d /\ snug k j h (q+length gs+1) (rN g) d.
Proof.
 intros K J L G. induction L as [|x xs X L IH];intros q b s Q U F;cbn [length] in *.
 - destruct (broad_read k j h q b s _ K ltac:(lia) J F G) as (d & E & D).
   exists d. cbn [app vtrain]. rewrite E. replace (q+0+1) with (S q) by lia. auto.
 - destruct (broad_read k j h q b s _ K ltac:(lia) J F X) as (d & E & D).
   cbn [app vtrain]. rewrite E.
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia.
   exact (IH (S q) _ _ ltac:(lia) ltac:(lia) D).
Qed.
Lemma six_bound p P : p<=P ->
 (4<=Z.of_N (6*LpF p)<=64*p4 P)%Z.
Proof.
 intro H. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L p) as E. rewrite <-p4_eq,p4S' in E.
 assert (M:(1<=p4 p<=p4 P)%Z).
 { rewrite !p4_eq. split;[change 1%Z with (4^0)%Z|];apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma six_read k j h q s p :
 3<=k -> 64<=q -> j<>KV -> snug k j h q 2 s -> p<=PK k ->
 exists d,vmk s (6*LpF p)%N=Some d /\ snug k j h (S q) 2 d.
Proof.
 intros K Q J F P.
 pose proof (large_scale k K). destruct (six_bound _ _ P) as (L & U).
 assert (G:(mkGc j 2 q<=Z.of_N (6*LpF p))%Z).
 { destruct j;[exact (N2Z.is_nonneg _)|exact L|contradiction]. }
 pose proof (safe_marker (p4 (PK k)) j h q 2 s (6*LpF p)%N ltac:(lia) Q J F G U) as V.
 rewrite six_res in V. exact V.
Qed.
Theorem units_read k j h p :
 3<=k -> j<>KV -> p<=PK k ->
 forall q s,64<=q -> snug k j h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ snug k j h (q+p) 2 d.
Proof.
 intros K J. induction p as [|p IH];intros P q s Q F.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (six_read k j h q s p K Q J F ltac:(lia)) as (u & E & U).
   cbn [dtsN vtrain]. rewrite E. replace (q+S p) with (S q+p) by lia.
   exact (IH ltac:(lia) (S q) _ ltac:(lia) U).
Qed.
