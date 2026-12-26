From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3i25_band lin3i25_sizes.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e226_space lin3e20_zone lin3e223_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Open Scope nat_scope.
Lemma farE_up e C J k : 2<=e -> farE e C J<=farE e C (J+k).
Proof.
 intro H. induction k as [|k IH];[rewrite Nat.add_0_r;apply le_n|].
 replace (J+S k) with (S (J+k)) by lia. destruct (farE_mono e C (J+k) H). lia.
Qed.
Lemma band_first n res : 9<=level n -> irrBand n res ->
 exitSize n<=res /\ farX (exitSize n) (Pnx (upperP (level n))) 1+3<=res.
Proof.
 intros K B. unfold irrBand in B. pose proof (exit_ten n) as T.
 assert (H:2<=exitSize n) by lia.
 pose proof (farE_up (exitSize n) (Pnx (upperP (level n))) 2 (level n-6) H) as U.
 replace (2+(level n-6)) with (level n-4) in U by lia.
 destruct (farE_mono (exitSize n) (Pnx (upperP (level n))) 1 H) as (A1 & A2).
 pose proof (farE_up (exitSize n) (Pnx (upperP (level n))) 0 1 H) as U0. change (0+1) with 1 in U0.
 change (farE (exitSize n) (Pnx (upperP (level n))) 0) with (exitSize n) in U0.
 revert B U A1 A2 U0. generalize (farE (exitSize n) (Pnx (upperP (level n))) 1). generalize (farE (exitSize n) (Pnx (upperP (level n))) (level n-4)).
 generalize (farE (exitSize n) (Pnx (upperP (level n))) 2). generalize (farX (exitSize n) (Pnx (upperP (level n))) 1).
 intros. lia.
Qed.
