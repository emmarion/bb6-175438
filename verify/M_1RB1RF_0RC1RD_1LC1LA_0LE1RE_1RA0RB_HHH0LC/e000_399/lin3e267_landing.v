From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb lin3e35_kap lin3e35_hcr lin3e35_wok lin3e37_winc lin3e38_sz lin3e38_lvl lin3e15_ucls lin3e15_cross lin3e39_inst lin3e40_w3 lin3e40_x lin3e40_w4 lin3e41_fin.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_words lin3e267_law.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Fifth.
Variable ka:nat.
Hypothesis Hk : (3<=ka)%nat.
Let P5:=PL ka 4.
Let k:=(ka-3)%nat.
Let v:=p4 k.
Let h:=(ka+11)%nat.
Let HR5 : RegSz P5. Proof. exact (regPL ka 4 Hk). Qed.
Let scale5 : 4^Z.of_nat ka=64*Z.of_N v.
Proof.
 unfold v. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
 replace (Z.of_nat ka) with (3+Z.of_nat k) by (unfold k;lia).
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Let v5_ge : 1<=Z.of_N v. Proof. unfold v. pose proof (p4_pos k). lia. Qed.
Definition c5h := residue ka h 2.
Lemma P5_u : 3*Z.of_nat P5=11776*4^Z.of_nat ka-2056.
Proof.
 pose proof (P4_u ka Hk).
 unfold P5. rewrite (PL_S ka 3). unfold Pnx. lia.
Qed.
Lemma P5_ka : (1024*ka+(4*2088+8)<=P5)%nat.
Proof. pose proof (P4_ka ka Hk). unfold P5. rewrite (PL_S ka 3). unfold Pnx. lia. Qed.
Lemma bound5 : (2*S h<=PbK ka)%nat.
Proof. unfold h,PbK,P0K,lK. pose proof (LpN_lin (ka-1)). lia. Qed.
Lemma c5h_m4 : c5h mod 4=3.
Proof. unfold c5h,residue. rewrite mod_mZ_4. exact (cT_mod4 ka Hk 3). Qed.
Local Opaque PL AP residue.
Lemma land5 : exists w, AP P5 + 16 - (c5h-3) =
  Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB]))+w*mZ h.
Proof.
 destruct (small_residue ka h 2 Hk bound5 ltac:(unfold h;pose proof (P3_ka ka Hk);lia))
   as [w E]. exists w.
 pose proof (u5_Tv k) as A. fold v in A.
 pose proof (lK_Z ka ltac:(lia)) as D. rewrite scale5 in D.
 assert (B:target ka 2+16=Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB]))).
 { cbn [target]. lia. }
 rewrite <-B. unfold c5h,P5. clear - E. lia.
Qed.
Theorem wokG5_K : WokG (AP P5) ucf3A P5 h c5h = true.
Proof.
  pose proof P5_ka as HP5. pose proof P5_u as EP. pose proof scale5 as Eu. pose proof v5_ge as Hv.
  assert (Ek : h = (k + 14)%nat) by (unfold h, k; lia).
  destruct (u5_ok3 k) as (l1 & s1 & E1 & Hs1). destruct (u5_ok4 k) as (l2 & s2 & E2 & Hs2).
  assert (H3L : (3 * LpN (k + 13) + 1 = 268435456 * v)%N).
  { rewrite <- pow4_Lp. rewrite (pw k 13). change (p4 13) with 67108864%N. fold v. lia. }
  apply (WokG_word ucf3A P5 h c5h (u5 k) l1 s1 l2 s2); cbn [ucf3A uvi uvo ub map unfz]; try lia.
  - exact c5h_m4.
  - rewrite c5h_m4. change (uD ucf3A) with 16.
    destruct land5 as [W EW]. pose proof (Tv_ub (u5 k ++ [lin3k_phi.pA;pD;pB])) as HU. rewrite u5_len, <- Ek in HU.
    replace (AP P5 + 16 - (c5h - 3)) with (Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB])) + W * mZ h) by (revert EW; generalize (W * mZ h), (AP P5), c5h, (Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB]))); clear; intros; lia).
    rewrite Z_mod_plus_full, Z.mod_small; [apply N2Z.id|].
    assert (HU' : Z.of_N (Tv (u5 k ++ [lin3k_phi.pA;pD;pB])) + 4 <= Z.of_N (p4 (S h))) by lia.
    rewrite N2Z.inj_pow, nat_N_Z in HU'. change (Z.of_N 4) with 4 in HU'. unfold mZ. lia.
  - apply u5_NF.
  - rewrite u5_len. lia.
  - exact E1.
  - exact E2.
Qed.
End Fifth.
