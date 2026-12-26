From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e51_vseg lin3e82_word lin3e93_sweep lin3e105_skel lin3e111_conv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e48_abse.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma six_ge j : (6 <= Z.of_N (6 * lin3e0_fastphi.LpF j))%Z.
Proof. rewrite six_LZ. assert (0 < 4 ^ Z.of_nat j)%Z by (apply Z.pow_pos_nonneg; lia). lia. Qed.
Lemma six_res j : rN (6 * lin3e0_fastphi.LpF j) = 2.
Proof. unfold rN. rewrite six_mod. reflexivity. Qed.
Lemma hv_nn Hd : (0 <= hv Hd)%Z.
Proof. destruct Hd as [|h [|h2 Hd]]; cbn [hv]; lia. Qed.
Lemma absI_res2 q0 m : forall I, bres I = 2 -> bres (absI I (dsegN q0 m)) = 2.
Proof.
  induction m as [|m IH]; intros I HI; [exact HI|]. cbn [dsegN absI]. apply IH.
  pose proof (six_mod (q0 + m)) as HM. unfold bres in *. lia.
Qed.
Lemma absI_low Hd q0 m : forall I q, (-2 <= absI I (dsegN q0 m) + hv Hd * p4 (S (q + m)))%Z -> (-2 <= I + hv Hd * p4 (S q))%Z.
Proof.
  induction m as [|m IH]; intros I q H; [rewrite Nat.add_0_r in H; exact H|].
  cbn [dsegN absI] in H. replace (q + S m) with (S q + m) in H by lia.
  apply IH in H. pose proof (six_ge (q0 + m)) as H6. rewrite (p4S' (S q)) in H. pose proof (hv_nn Hd) as HN. pose proof (p4_pos (S q)) as HP.
  nia.
Qed.
Theorem train2 q0 m : forall k Hd q I, k <> KV -> bres I = 2 -> (0 <= lval Hd (q + m) (absIseg q0 m I))%Z ->
  vtrainD (k, Hd, q, I) q0 m = Some (k, Hd, q + m, absIseg q0 m I).
Proof.
  induction m as [|m IH]; intros k Hd q I Hk HB HL.
  - rewrite absIseg_eq. cbn [vtrainD dsegN absI]. rewrite Nat.add_0_r. reflexivity.
  - rewrite absIseg_eq in *. cbn [vtrainD]. cbn [dsegN absI] in *.
    set (h := (6 * lin3e0_fastphi.LpF (q0 + m))%N) in *.
    assert (HB1 : bres (4 * I + 4 - Z.of_N h) = 2). { pose proof (six_mod (q0 + m)) as HM. fold h in HM. unfold bres in *. lia. }
    assert (HL0 : (-2 <= I + hv Hd * p4 (S q))%Z).
    { apply (absI_low Hd q0 (S m) I q). cbn [dsegN absI]. fold h. unfold lval in HL. rewrite (absI_res2 q0 m _ HB1) in HL. lia. }
    assert (EV : vmk (k, Hd, q, I) h = Some (k, Hd, S q, (4 * I + 4 - Z.of_N h)%Z)).
    { unfold vmk. cbv zeta. unfold lval. rewrite HB. pose proof (six_ge (q0 + m)) as H6. fold h in H6.
      destruct k; [| |congruence]; cbv beta iota.
      - replace (0 <=? I + Z.of_nat 2 + hv Hd * p4 (S q))%Z with true by (symmetry; apply Z.leb_le; lia). reflexivity.
      - replace (0 <=? I + Z.of_nat 2 + hv Hd * p4 (S q))%Z with true by (symmetry; apply Z.leb_le; lia).
        replace (4 <=? Z.of_N h)%Z with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
    rewrite EV. replace (q + S m) with (S q + m) in * by lia. rewrite <- absIseg_eq in *. apply IH; assumption.
Qed.
