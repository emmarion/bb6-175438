From BusyCoq Require BB62 Helper.
From L3 Require lin3s3_vdesc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3e22_val3 lin3e23_body lin3e25_body lin3e52_odd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition G0e : N := fst (fst (fst irr0_e3)).
Definition FtrO (P : nat) : side :=
  [S1;S1;S1] *> ([S0]^^0 *> [S1;S1;S1] *> retS (map N.to_nat (lin3s3_vdesc.vKN 1 (P - 2))) (rs (tl0 WdV) 0inf)).
Lemma Fin_retS K : forall v, Fin v -> Fin (retS K v).
Proof.
  induction K as [|t K IH]; intros v Hv; [exact Hv|]. cbn [retS]. apply IH.
  apply Fin_pow. apply (Fin_app [S1;S1;S1]). exact Hv.
Qed.
Lemma Fin_rs W : Fin (rs W 0inf).
Proof. rewrite rs_flat. apply Fin_app. exact (Fin_den []). Qed.
Lemma toksO_split P m0 K : 2 <= m0 ->
  retS (toksO P m0 K) (rs (tl0 WdV) 0inf) = retS (map N.to_nat K) ([S0]^^(N.to_nat (m0 - 2)) *> FtrO P).
Proof.
  intro Hm. unfold toksO, FtrO. rewrite !retS_app. cbn [retS].
  replace (N.to_nat m0 - 2)%nat with (N.to_nat (m0 - 2)) by lia. reflexivity.
Qed.
