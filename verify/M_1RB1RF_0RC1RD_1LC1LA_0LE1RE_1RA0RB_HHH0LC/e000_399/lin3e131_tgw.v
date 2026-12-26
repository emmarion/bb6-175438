From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3e51_wakef lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e107_skel lin3e111_conv lin3e111_marg lin3e123_tg.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e131_foldw.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mv3_le n z : (1 <= n -> 0 <= z -> mv3Z n z <= mvnZ n z)%Z.
Proof.
  intros Hn Hz. unfold mv3Z, mvnZ. assert (0 <= n * z)%Z by nia.
  assert (z + 6 <= 2 * (n + 1) * (2 * n * z + 4 * (n + 1)) + 4 * (n + 2) + 1)%Z by nia. nia.
Qed.
Lemma mv3_nn n z : (0 <= n -> 0 <= z -> 0 <= mv3Z n z)%Z. Proof. unfold mv3Z. nia. Qed.
Lemma frz1F_mg Hd q Iv p m : 2 <= q -> Mg (K1, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N (6 * LpN p))%Z -> bres Iv = 1 ->
  exists s', frz1F Hd q Iv p = Some s' /\ (Mg s' (2 * m - Z.of_N (6 * LpN p) - 40) /\ 2 * zl s' = 4 * zl (K1, Hd, q, Iv))%Z.
Proof.
  intros Hq HM Hm Hh HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  unfold frz1F. cbv zeta. unfold lval. generalize dependent (Z.of_N (6 * LpN p)). intros room Hh.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM]; fin_mg2.
  - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]]; [| |lia]; fin_mg2.
Qed.
Lemma frzv3F_mg Hd q Iv p m : 2 <= q -> Mg (KV, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N (6 * LpN p))%Z -> 2 <= bres Iv <= 3 ->
  exists s', frzv3F Hd q Iv p = Some s' /\ (Mg s' (m / 2 - Z.of_N (6 * LpN p) - 16) /\ 2 * zl s' = 1 * zl (KV, Hd, q, Iv))%Z.
Proof.
  intros Hq HM Hm Hh HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (mv3_le (2 * Z.of_nat q) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V1. pose proof (mv3_le (2 * Z.of_nat q - 1) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V2.
  pose proof (mv3_nn (2 * Z.of_nat q) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V3. pose proof (mv3_nn (2 * Z.of_nat q - 1) (Z.of_nat q) ltac:(lia) ltac:(lia)) as V4.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  unfold frzv3F. cbv zeta. unfold lval. generalize dependent (Z.of_N (6 * LpN p)). intros room Hh.
  generalize dependent (mv3Z (2 * Z.of_nat q) (Z.of_nat q)). generalize dependent (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q)). intros v2 V2 V4 v1 V1 V3.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM]; fin_mg2.
  - destruct HM as [Hhd HM]. cbn [hv]. destruct hd as [|[|hd]]; [| |lia]; fin_mg2.
Qed.
Lemma frz1F_sk Hd q Iv p s' : frz1F Hd q Iv p = Some s' -> bres Iv = 1 ->
  fits s' (K1, flipH (length Hd), (if Nat.eqb (length Hd) 1 then S q else q), 0).
Proof.
  intros HV CO. unfold frz1F in HV. cbv zeta in HV. pose proof (LpN_m4 p) as LM.
  destruct Hd as [|hd [|hd2 Hd]]; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [lia|]);
    unfold bres in *; generalize dependent (p4 q); generalize dependent (LpN p); intros; lia.
Qed.
Lemma frzv3F_sk Hd q Iv p s' : frzv3F Hd q Iv p = Some s' -> 2 <= bres Iv <= 3 ->
  fits s' (KE, flipH (length Hd), (if Nat.eqb (length Hd) 1 then q else q - 1), 4).
Proof.
  intros HV CO. unfold frzv3F in HV. cbv zeta in HV. pose proof (LpN_m4 p) as LM.
  destruct Hd as [|hd [|hd2 Hd]]; ifs HV; bools;
    (assert (HQ : 1 <= q) by lia); destruct (p4_m4 q HQ) as [e Ee];
    apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); right; left; (split; [reflexivity|]);
    unfold bres in *; rewrite Ee; generalize dependent (LpN p); intros; lia.
Qed.
Lemma bchk_fz p g2 : fzOK p -> 1 <= p -> (bneed p <= g2)%N -> bchk p g2 = true.
Proof. intros HO Hp Hg. unfold fzOK in HO. unfold bchk. rewrite HO, Nat.eqb_refl. apply andb_true_iff; split; [apply andb_true_iff; split; [apply Nat.leb_le; lia|reflexivity]|apply N.leb_le; lia]. Qed.
