From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e107_sweep lin3e126_foldz lin3e131_foldw lin3e133_foldv.
Import ListNotations.
From L3 Require Import lin3e51_sweepv lin3e683_rank lin3e683_wake lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque vmk vtrain vend vendV vfrzW vfrzV rank.
Definition objectCount o :=
 match o with
 | ZO (OB p _) => p
 | ZO (OA hs _) | ZO (OT hs _) | ZV hs _ => S (length hs)
 end.
Definition itemCount it :=
 match it with VW (WO o)=>objectCount o | VW (WM _)=>1 | VV p _=>S p end.
Lemma debit_W s p : p<=S (pW s p) /\ pW s p<=p.
Proof.
 unfold pW,pZ,pX. destruct (isW s),(isZ s),(isV (kOf s));lia.
Qed.
Theorem object_rank s o t :
 vobjW s o=Some t ->
 rank s+objectCount o<=rank t<=rank s+2*objectCount o+5.
Proof.
 intro H. destruct o as [[hs g|p g|hs g]|hs g];cbn [objectCount vobjW vobjZ vobj] in *.
 - destruct (vtrain s hs) as [u|] eqn:B;[|discriminate].
   pose proof (train_rank _ _ _ B). pose proof (end_rank _ _ _ _ H). lia.
 - destruct (vfrzW s p g) as [u|] eqn:B;[|discriminate].
   destruct (vtrain u (dtsN (pW s p))) as [v|] eqn:C;[|discriminate].
   pose proof (train_rank _ _ _ C) as T. rewrite dtsN_length in T.
   pose proof (wake_W _ _ _ _ B). pose proof (end_rank _ _ _ _ H).
   pose proof (debit_W s p). lia.
 - destruct (vtrain s hs) as [u|] eqn:B;[|discriminate].
   pose proof (train_rank _ _ _ B). pose proof (end_rank _ _ _ _ H). lia.
 - destruct (vtrain s hs) as [u|] eqn:B;[|discriminate].
   pose proof (train_rank _ _ _ B). pose proof (v_end_rank _ _ _ H). lia.
Qed.
Theorem item_rank s it t :
 vitemV s it=Some t ->
 rank s+itemCount it<=rank t<=rank s+2*itemCount it+5.
Proof.
 destruct it as [[o|h]|p g];intro H.
 - exact (object_rank s o t H).
 - pose proof (marker_rank s h t H). cbn [itemCount]. lia.
 - change ((if 1<=?p then vwordV p s g else None)=Some t) in H.
   destruct (1<=?p);[|discriminate]. unfold vwordV in H.
   destruct (vfrzV p s) as [u|] eqn:B;[|discriminate].
   cbn [vobjZ] in H. destruct (vtrain u (dtsN p)) as [v|] eqn:C;[|discriminate].
   pose proof (train_rank _ _ _ C) as T. rewrite dtsN_length in T.
   pose proof (wake_V _ _ _ B). pose proof (v_end_rank _ _ _ H).
   cbn [itemCount]. lia.
Qed.
