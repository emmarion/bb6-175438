From L3 Require lin3e0_fastphi lin3e51_blife lin3e52_even lin3e52_odd lin3e53_q3d lin3e57_d3 lin3e57_e3 lin3e84_i3 lin3s3_fdesc perf04_lp.
From L3 Require Import lin3b1_jump lin3d24_leftend lin3e72_ind lin3e56_k5 lin3e53_e3.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e84_seq lin3e91_sweep lin3e96_ind.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma freeE_form st Kp q sp np K P nf mp0 g : lin3e52_even.freeE st Kp q sp np K = Some (P, nf, mp0, g) ->
  exists (s c : N) (U : list nat),
    st = (FVE P, s, c) /\ mp0 = (aE (N.to_nat sp) (N.to_nat np) + 2)%N /\
    swForm (SwE P (N.to_nat s) (N.to_nat c) Kp q (N.to_nat sp) (N.to_nat np) U (N.to_nat g)).
Proof.
  destruct st as [[Fm s] n]. destruct Fm as [P0 T|P0 T|P0|P0]; unfold lin3e52_even.freeE; try discriminate.
  set (Dp := lin3s3_fdesc.phiOF q sp). set (nd := lin3e52_even.needP q sp (lin3b1_jump.rl (enc Dp))).
  destruct (Nat.leb 1 P0 && (s <? lin3e0_fastphi.LpF P0)%N && forallb (Nat.leb 2) Kp && Nat.leb 2 q && (1 <=? sp)%N &&
        (sp <=? 2 * lin3e0_fastphi.LpF q)%N && lin3e52_even.lastOK Dp (lin3e52_even.fwK Kp) && (nd + 2 <=? lin3e52_even.nfr s n)%N && forallb (N.leb 2) K)%bool eqn:EC;
    [|discriminate].
  apply andb_prop in EC as [EC C9]. apply andb_prop in EC as [EC C8]. apply andb_prop in EC as [EC C7].
  apply andb_prop in EC as [EC C6]. apply andb_prop in EC as [EC C5]. apply andb_prop in EC as [EC C4].
  apply andb_prop in EC as [EC C3]. apply andb_prop in EC as [C1 C2].
  apply Nat.leb_le in C1. apply N.ltb_lt in C2. apply lin3e52_even.forallb_le2n in C3. apply Nat.leb_le in C4. apply N.leb_le in C5, C6, C8.
  destruct (lin3e52_even.lastOK_ok _ _ C7) as (U & HU & ED & EW).
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq in C2, C6.
  intro H. injection H as <- <- <- <-.
  assert (EDp : Dp = phiO q (N.to_nat sp)).
  { unfold Dp. rewrite <- (N2Nat.id sp) at 1. apply lin3s3_fdesc.phiOF_eq. }
  pose proof (lin3e51_blife.clO_le q (N.to_nat sp)) as BD. pose proof (lin3e51_blife.Lp_ge (q - 1)) as HGp.
  assert (Ecl : lin3b1_jump.rl (enc Dp) = lin3e51_blife.clO q (N.to_nat sp)) by (rewrite EDp; reflexivity).
  unfold nd, lin3e52_even.needP in *. rewrite Ecl in *. rewrite lin3e0_fastphi.LpF_eq, LpN_eq in *.
  exists s, n, U. split; [reflexivity|]. split; [unfold lin3e52_odd.tok, aE; lia|].
  cbn [swForm]. unfold lin3e52_even.nfr in *.
  split; [exact C1|]. split; [lia|]. split; [exact C3|]. split; [exact C4|]. split; [lia|]. split; [exact HU|]. split; [exact EW|].
  split; [rewrite <- EDp; exact ED|]. lia.
Qed.
Lemma Lpin1 : Lpin 1 = ls 0inf (map N.to_nat lin3e53_e3.e3_K ++ lin3d24_leftend.KA).
Proof. unfold Lpin. rewrite lin3e84_i3.K3_eq. reflexivity. Qed.
Lemma lp2_lv5 : lp (seqL 2) = lp lv5.
Proof. rewrite perf04_lp.lp3_eq. reflexivity. Qed.
Lemma e3_Fb0 : Fb0of 1 (lin3e53_e3.e3_mp0 - 2) = lin3e53_q3d.q3_Fb.
Proof.
  pose proof lin3e57_e3.e3_gap57 as Hg. rewrite Fb0of_eq. rewrite lin3e84_i3.cF3_eq.
  replace (Z.to_N (Z.of_N (lin3e53_e3.e3_mp0 - 2) - Z.of_N lin3e57_d3.h3_cF)) with (lin3e53_e3.e3_mp0 - 2 - lin3e57_d3.h3_cF)%N by lia.
  exact lin3e57_e3.e3_fb57.
Qed.
Lemma le4_3924 : (4 <= 3924)%nat.
Proof. apply Nat.leb_le. reflexivity. Qed.
Lemma e3_cF : cFS 1 <= Z.of_N (lin3e53_e3.e3_mp0 - 2).
Proof. pose proof lin3e57_e3.e3_gap57 as Hg. rewrite lin3e84_i3.cF3_eq. lia. Qed.
