(* lin3xs6_z_e714_train: lin3e714_train WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e714_train. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_int lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_hcr lin3e707_cost lin3e17_val lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e93_sweep.
From L3 Require Import lin3e714_train.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma scale_marker r P j h q b s g :
 (1<=r)%Z -> 128<=P -> 64<=q<=limit P -> j<>KV ->
 margin r (p4 P) j h q b s -> ranged P g ->
 exists d,vmk s g=Some d /\ margin r (p4 P) j h (S q) (rN g) d.
Proof.
 intros R L (Q & C) J H (A & B). pose proof (big_price _ L).
 pose proof (small_cost P q L C).
 apply bank_marker with (b:=b);try assumption.
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Lemma scale_six r P j h p :
 (1<=r)%Z -> 128<=P -> j<>KV -> p<=P ->
 forall q s,64<=q -> q+p<=limit P -> margin r (p4 P) j h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) j h (q+p) 2 d.
Proof.
 intros R L J. induction p as [|p IH];intros A q s Q C H.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (six_bound p P ltac:(lia)) as (Y & U).
   assert (G:(mkGc j 2 q<=Z.of_N (6*LpF p))%Z).
   { destruct j;[exact (N2Z.is_nonneg _)|exact Y|contradiction]. }
   destruct (bank_marker _ _ _ _ q _ _ _ R (small_cost P q L ltac:(unfold limit in C;lia))
     (big_price _ L) Q J H G U) as (u & E & V).
   rewrite six_res in V. cbn [dtsN vtrain]. rewrite E.
   replace (q+S p) with (S q+p) by lia.
   exact (IH ltac:(lia) (S q) _ ltac:(lia) ltac:(lia) V).
Qed.
