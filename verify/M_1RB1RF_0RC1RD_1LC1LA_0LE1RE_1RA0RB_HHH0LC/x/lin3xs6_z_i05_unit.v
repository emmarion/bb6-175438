(* lin3xs6_z_i05_unit: lin3i05_unit WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i05_unit. *)
From L3 Require lin3e111_conv.
From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e92_inv lin3e51_sweepv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3f10_stage lin3xs6_z_f10_stage lin3e707_train lin3e707_token lin3f10_guard lin3xs6_z_f10_guard lin3f10_train lin3xs6_z_f10_train lin3e35_kap lin3e83_law lin3e89_tokj lin3e92_crossz lin3e134_tok lin3e477_index lin3e72_ind lin3e72_join lin3e76_gap lin3e96_ind lin3e137_cnt lin3e140_dth lin3e196_num lin3e196_train lin3e456_mar lin3e456_fit lin3e705_end lin3e706_shape lin3e707_lead lin3e707_cost lin3e108_l1s lin3e105_skel lin3e123_tg lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3f13_dead lin3xs6_z_f13_dead lin3e36_res lin3e478_seed lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3i05_unit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope nat_scope.
Lemma swept_start m b :
 Nat.odd m=true -> residue m b=1 -> snugR 5 (S m+2) KV 1 (sweep_size m) 1 (sweptC m b).
Proof. intros O R. apply lin3xs6_rel.marginF_low;[lia|]. exact (lin3i05_unit.swept_start m b O R). Qed.
Theorem first_unit r k q s gz :
 rOK r -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> snugR r k KV 1 q 1 s -> broad k gz ->
 exists d,vobj s (OA (dtsN (S (PK k))) gz)=Some d /\ snugR r k KE 1 (q+PK k+2) (rN gz) d.
Proof.
 intros R0 K Q C F (Lo & Hi).
 destruct (large_scale k K) as (P & A & B).
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V0.
 pose proof (small_cost (P0K k) (q+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V.
 destruct (last_gap k K) as ((Lo6 & Hi6) & R6).
 destruct (unwrap_r r (p4 (PK k)) 1 q s (L6K k) R0 ltac:(lia) Q F ltac:(lia) Hi6) as (a & E1 & F1).
 rewrite R6 in F1. change (4+2 mod 2) with 4 in F1. change (flipH 1) with 0 in F1.
 change (if Nat.eqb 1 1 then q else q-1) with q in F1.
 destruct (units_any r k K1 0 q 4 a (PK k) R0 K ltac:(discriminate) ltac:(unfold PK;lia) Q
   (or_intror eq_refl) F1) as (b & E2 & F2).
 cbn [vobj dtsN vtrain]. rewrite E1,E2.
 replace (q+PK k+2) with (2+(q+PK k)) by lia.
 apply (end_r r) with (k:=K1) (h:=0) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
Theorem marks_read r k i q b s :
 rOK r -> 3<=k -> expOK i 5 -> (capK k<=tokJ k i 5)%Z -> 64<=q -> q+5<=lin3e707_train.ceiling k ->
 snugR r k KE 1 q b s ->
 exists d,vtrain s (GsT k i 4 (L6K k))=Some d /\ phase_r r k true (q+5) d.
Proof.
 intros R0 K X T Q C F.
 assert (M:forall j,2<=j<=5 -> broad k (mark k i j)).
 { intros j J.
   assert (Xj:expOK i j) by (unfold expOK in *;lia).
   assert (Tj:(capK k<=tokJ k i j)%Z).
   { destruct (Nat.eq_dec j 5) as [->|Nj];[exact T|].
     pose proof (tokJ_anti k i j 5 ltac:(lia) ltac:(lia) ltac:(unfold expOK in X;lia)). lia. }
   exact (proj1 (mark_price k i j K ltac:(lia) Xj Tj)). }
 destruct (last_gap k K) as (D & R).
 assert (Y:Forall (broad k) [mark k i 2;mark k i 3;mark k i 4;mark k i 5]).
 { repeat constructor;apply M;lia. }
 destruct (broad_train_r r k KE 1 _ _ R0 K ltac:(discriminate) Y D q b s Q
   ltac:(cbn [length];lia) F) as (d & V & U).
 rewrite R in U. cbn [length] in U. replace (q+4+1) with (q+5) in U by lia.
 exists d. split;[exact V|exact U].
Qed.
