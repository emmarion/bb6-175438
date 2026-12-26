From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_train lin3d27_death lin3d44_partial lin3e24_end.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Lemma Kd_S K : (1 <= K)%nat -> Kd (S K) = Kturn K + Kd K.
Proof. intro H. destruct K as [|K]; [lia|reflexivity]. Qed.
Definition frB (K j : nat) : list N := map (fun i => N.of_nat (6 * Lp (K + i) + 2)) (seq 1 j).
Lemma frB_S K j : frB K (S j) = frB K j ++ [N.of_nat (6 * Lp (K + S j) + 2)].
Proof. unfold frB. rewrite seq_S, map_app. reflexivity. Qed.
Lemma fresh_block Q : (6 + 3 * freshN Q + 2)%N = N.of_nat (6 * Lp Q + 2).
Proof. unfold freshN, fresh. pose proof (Lp_pos Q). lia. Qed.
Lemma fresh_le Q : (freshN Q <= 2 * LpN Q)%N.
Proof. unfold freshN, fresh. rewrite LpN_eq. lia. Qed.
