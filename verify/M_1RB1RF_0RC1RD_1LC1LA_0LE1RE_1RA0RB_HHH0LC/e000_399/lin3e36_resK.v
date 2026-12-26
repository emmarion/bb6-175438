From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3e16_res lin3e19_cert lin3e21_res lin3e21_chk lin3e26_step lin3e30_gen lin3e35_kap lin3e35_hcr lin3e36_deb lin3e36_res.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition G0K (ka : nat) : N := GK ka (i0K ka).
Definition fitsK (ka nn : nat) : Prop := (1 <= nn)%nat /\ (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat.
Section Kappa.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Let P0 := P0K ka.
Let d := dK ka.
Let G0 := G0K ka.
Let kc := kcK ka.
Let j := (ka + 3)%nat.
Lemma resB_ok : resB P0 j j d G0 nn (nn - 1) kc = true.
Proof. destruct Hfit as [H1 H2]. exact (resB_K ka nn Hk H1 H2). Qed.
Theorem resv_loop_K l0 R :
  cfgR l0 2 (enc (phiO P0 (2 * Lp P0 - 2))) (memR P0 4 (map (fun k => N.to_nat (GK ka (i0K ka + k))) (rev (seq 0 (S nn)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P0 d G0 k, Wk P0 d G0 k)) (seq 0 (S nn)))) 2 (enc (phiO P0 (2 * Lp P0 - 2))) R.
Proof.
  pose proof (resB_loop_deb P0 j j d G0 nn (nn - 1) kc resB_ok l0 R (debB_K ka Hk)) as H.
  assert (Hd : debc P0 = 4%nat) by exact (debc_K ka Hk). rewrite Hd in H.
  replace (map (fun k => N.to_nat (GK ka (i0K ka + k))) (rev (seq 0 (S nn))))
    with (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S nn)))); [exact H|].
  apply map_ext. intro k. unfold d, G0, G0K. rewrite (gk_GK ka Hk). reflexivity.
Qed.
Theorem ResOK_K cnt a : (4 <= a)%nat -> (a + 2 * cnt <= nn + 1)%nat ->
  ResOK P0 (c1Z P0 d kc) (kpZ P0 kc) kc j j (Z.of_nat (rk P0 d G0 (a - 4))) (Z.of_nat (rk P0 d G0 (a - 2))) (chks P0 d G0 a cnt).
Proof.
  intros Ha Hm. destruct Hfit as [H1 _]. exact (ResOK_res P0 j j d G0 nn (nn - 1) kc resB_ok cnt a Ha ltac:(lia)).
Qed.
End Kappa.
