From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e551_read lin3e570_row lin3f27_fold lin3i42_zone.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Fixpoint tieRows (l:list (ldat*Z*nat)) (z:list lev) : list lin3f27_fold.rowD :=
 match l with []=>[] | (d,r,u)::l'=>(d,r,u,u,lin3e551_read.visible z)::tieRows l' (List.tl z) end.
Fixpoint presentAll P (l:list (ldat*Z*nat)) (z:list lev) : Prop :=
 match l with []=>True | (d,r,u)::l'=>dP d=P /\ lin3e570_row.present d r u z /\ presentAll (Pnx P) l' (List.tl z) end.
Lemma tie_runs l : forall P z (R:list run), presentAll P l z ->
 runsZ P z R=rowsRuns (tieRows l z) (runsZ (lin3f27_fold.liftP (length l) P) (skipn (length l) z) R).
Proof.
 induction l as [|[[d r] u] l IH];intros P z R H.
 - reflexivity.
 - cbn [presentAll] in H. destruct H as (<- & Pz & Rest).
   cbn [tieRows lin3f27_fold.rowsRuns length lin3f27_fold.liftP].
   rewrite (lin3i42_zone.present_runs d r u z R Pz),(IH _ _ R Rest).
   destruct z as [|e z];[|reflexivity]. cbn [List.tl skipn]. destruct (length l);reflexivity.
Qed.
Lemma runs_app ws1 : forall ws2 (X:list run), rowsRuns (ws1++ws2) X=rowsRuns ws1 (rowsRuns ws2 X).
Proof.
 induction ws1 as [|[[[[d r] u] m] v] ws1 IH];intros ws2 X;[reflexivity|].
 cbn [app lin3f27_fold.rowsRuns]. rewrite IH. reflexivity.
Qed.
