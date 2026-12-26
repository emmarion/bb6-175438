From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_turn lin3e16_chk lin3e21_res lin3e21_chk lin3e26_step.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Section Res.
Variables (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z).
Hypothesis HB : resB P j k0 d G0 n m kc = true.
Definition chk6 (a : nat) : chunk6 :=
  (Wk P d G0 a, rk P d G0 a, nk P d G0 a, Wk P d G0 (S a), rk P d G0 (S a), nk P d G0 (S a)).
Fixpoint chks (a cnt : nat) : list chunk6 := match cnt with O => [] | S c => chk6 a :: chks (S (S a)) c end.
Lemma ResOK_res : forall cnt a, 4 <= a -> a + 2 * cnt <= m + 2 ->
  ResOK P (c1Z P d kc) (kpZ P kc) kc k0 j (Z.of_nat (rk P d G0 (a - 4))) (Z.of_nat (rk P d G0 (a - 2))) (chks a cnt).
Proof.
  induction cnt as [|cnt IH]; intros a Ha Hm; [exact I|].
  cbn [chks]. unfold chk6. cbn [ResOK].
  destruct (resB_e19 P j k0 d G0 n m kc HB a ltac:(lia)) as (Ca & Cb & Erb & Hq0 & Hq5 & HW & E2 & E4).
  split; [exact Ca|]. split; [exact Cb|]. split; [exact Erb|]. split; [exact (E2 ltac:(lia))|].
  split; [exact (E4 Ha)|]. split; [exact Hq0|]. split; [exact Hq5|]. split; [exact HW|].
  specialize (IH (S (S a)) ltac:(lia) ltac:(lia)).
  replace (S (S a) - 4) with (a - 2) in IH by lia. replace (S (S a) - 2) with a in IH by lia. exact IH.
Qed.
End Res.
Lemma U16_fast P0 : U16 P0 = U16c P0 4.
Proof. unfold U16. rewrite U16c_eq. reflexivity. Qed.
