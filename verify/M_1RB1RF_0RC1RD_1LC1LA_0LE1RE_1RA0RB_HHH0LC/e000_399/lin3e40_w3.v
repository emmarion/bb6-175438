From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e35_mwin lin3e36_word lin3e37_winc lin3e38_sz lin3e38_k2 lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_inst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma okGS_len w l s : okGS w = Some (l, s) -> l = LpN (length w).
Proof. intro H. exact (proj1 (proj2 (proj2 (okGS_ok w l s H)))). Qed.
Lemma okGS_repC t l s : okGS t = Some (l, s) -> forall m, exists s', okGS (rep pC t m) = Some (LpN (length (rep pC t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [rep]. rewrite Ht, (okGS_len t l s Ht). split; [reflexivity|lia].
  - cbn [rep okGS length]. rewrite E. cbn [okG1]. eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma okGS_D v l s : okGS v = Some (l, s) -> okGS (pD :: v) = Some (4 * l + 1, s + 3 * l).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
Lemma okGS_B v l s : okGS v = Some (l, s) -> okGS (pB :: v) = Some (4 * l + 1, s + l - 1).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
Lemma pseq_refl a : pseq a a = true.
Proof. induction a as [|x a IH]; [reflexivity|]. cbn [pseq]. rewrite IH. destruct x; reflexivity. Qed.
Lemma WokG_word cl P h c u l1 s1 l2 s2 : (h <= P)%nat -> (c mod 4 = Z.of_N (ub cl))%Z ->
  Z.to_N ((AP P + uD cl - (c - c mod 4)) mod mZ h) = Tv (u ++ map unfz (uvi cl)) -> NF (u ++ map unfz (uvi cl)) ->
  length (u ++ map unfz (uvi cl)) = h ->
  okGS (u ++ uvi cl) = Some (l1, s1) -> okGS (u ++ uvo cl) = Some (l2, s2) -> N.of_nat (P - h) <= s1 -> N.of_nat (P - h) <= s2 ->
  WokG (AP P) cl P h c = true.
Proof.
  intros H2 Hc HY Hn Hl E1 E2 Hs1 Hs2. unfold WokG. cbv zeta. rewrite HY, <- Hl, (lowW_Tv _ Hn), Tv_mod4.
  assert (Ek : (length (u ++ map unfz (uvi cl)) - length (uvi cl))%nat = length u).
  { rewrite length_app, length_map. lia. }
  rewrite Ek, firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r.
  rewrite skipn_app, Nat.sub_diag, skipn_all, skipn_O. cbn [app]. rewrite pseq_refl, E1, E2, Hl.
  rewrite (proj2 (Nat.leb_le _ _) H2), (proj2 (Z.eqb_eq _ _) Hc).
  rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hs2). reflexivity.
Qed.
Definition uL3 (k : nat) : list ps := pD :: pD :: pB :: pD :: rep pC [] k.
Definition wxL3 (k : nat) : list ps := pD :: pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pC; pC] k.
Definition w4L3 (k : nat) : list ps := pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pC; pC; pD] k.
Section Words3.
Variable k : nat.
Let v := p4 k.
Lemma uvi3 : uL3 k ++ [lin3k_phi.pA; pD; pD; pD] = pD :: pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pD] k.
Proof. unfold uL3. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvo3 : uL3 k ++ [lin3k_phi.pA; pD; pD; pD; pC] = pD :: pD :: pB :: pD :: rep pC [lin3k_phi.pA; pD; pD; pD; pC] k.
Proof. unfold uL3. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvi3_len : length (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]) = (k + 8)%nat.
Proof. rewrite uvi3. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma uvi3_NF : NF (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]).
Proof. rewrite uvi3. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma uvi3_Tv : 3 * Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]) = 25600 * v + 1280.
Proof.
  rewrite uvi3. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [lin3k_phi.pA; pD; pD; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 4) in T.
  replace (S (S (k + 4))) with (S (k + 5)) by lia. rewrite (pw k 5). fold v in T |- *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in T. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma uvi3_ok : exists l s, okGS (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]) = Some (l, s) /\ 3 * LpN (k + 7) <= s.
Proof.
  destruct (okGS_repC [lin3k_phi.pA; pD; pD; pD] 341 80 eq_refl k) as (s & E & Hs). rewrite uvi3.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_B _ _ _ (okGS_D _ _ _ E)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 7)%nat with (S (S (S (k + 4)))) by lia. rewrite !LpN_S. lia.
Qed.
Lemma uvo3_ok : exists l s, okGS (uL3 k ++ [lin3k_phi.pA; pD; pD; pD; pC]) = Some (l, s) /\ 3 * LpN (k + 7) <= s.
Proof.
  destruct (okGS_repC [lin3k_phi.pA; pD; pD; pD; pC] 1365 334 eq_refl k) as (s & E & Hs). rewrite uvo3.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_B _ _ _ (okGS_D _ _ _ E)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 7)%nat with (S (S (S (k + 4)))) by lia. rewrite !LpN_S.
  replace (k + 5)%nat with (S (k + 4)) by lia. rewrite LpN_S. pose proof (LpN_pos (k + 4)). lia.
Qed.
Lemma wx3_len : length (wxL3 k) = (k + 9)%nat.
Proof. unfold wxL3. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma w43_len : length (w4L3 k) = (k + 9)%nat.
Proof. unfold w4L3. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wx3_NF : NF (wxL3 k). Proof. unfold wxL3. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma w43_NF : NF (w4L3 k). Proof. unfold w4L3. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wx3_Tv : 3 * Tv (wxL3 k) = 102400 * v + 5180.
Proof.
  unfold wxL3. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [lin3k_phi.pA; pD; pD; pC; pC] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 5) in T.
  replace (S (S (k + 5))) with (S (k + 6)) by lia. rewrite (pw k 6). fold v in T |- *.
  change (p4 6) with 4096 in *. change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in T. change (p4 2) with 16 in T.
  change (p4 1) with 4 in T. lia.
Qed.
Lemma w43_Tv : 3 * Tv (w4L3 k) = 409600 * v + 20720.
Proof.
  unfold w4L3. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [lin3k_phi.pA; pD; pD; pC; pC; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 6) in T.
  replace (S (S (k + 6))) with (S (k + 7)) by lia. rewrite (pw k 7). fold v in T |- *.
  change (p4 7) with 16384 in *. change (p4 6) with 4096 in *. change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in T.
  change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma wx3_ok : okb (wxL3 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA; pD; pD; pC; pC] _ _ eq_refl k) as (s & E & Hs). unfold wxL3.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_B _ _ _ (okS_D _ _ _ E))))).
Qed.
Lemma w43_ok : okb (w4L3 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA; pD; pD; pC; pC; pD] _ _ eq_refl k) as (s & E & Hs). unfold w4L3.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_B _ _ _ (okS_D _ _ _ E)))).
Qed.
End Words3.
Section K3w.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P3 := PL ka 2.
Let k := (ka - 1)%nat.
Let HR3 : RegSz P3. Proof. exact (regPL ka 2 Hk). Qed.
Let v := p4 k.
Let h := (ka + 7)%nat.
Local Open Scope Z_scope.
Let u_v : 4 ^ Z.of_nat ka = 4 * Z.of_N v. Proof. exact (lin3e38_win.u_v ka Hk). Qed.
Let v_ge : 16 <= Z.of_N v. Proof. exact (lin3e38_win.v_ge ka Hk). Qed.
Lemma P3_u : 3 * Z.of_nat P3 = 736 * 4 ^ Z.of_nat ka - 136.
Proof. pose proof (lin3e38_k2.P_u ka Hk) as E. unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
Lemma P3_ka : (64 * ka + 520 <= P3)%nat.
Proof. pose proof (P_ka ka Hk). unfold P3. cbn [PL]. unfold Pnx. lia. Qed.
Lemma c3z3 : 3 * c3z ka = - 8608 * 4 ^ Z.of_nat ka - 899.
Proof. pose proof (lK_Z ka ltac:(lia)) as E. unfold c3z. lia. Qed.
Lemma c3K_m4 : c3K ka h mod 4 = 3.
Proof.
  unfold c3K. rewrite mod_mZ_4. pose proof c3z3 as E. pose proof u_v as Eu.
  assert (E4 : c3z ka = 3 + (- 2869 * Z.of_N v - Z.of_N (lK ka) / 4 - 76) * 4).
  { pose proof (lK_Z ka ltac:(lia)) as EL. unfold c3z. rewrite Eu in *.
    assert (EL4 : Z.of_N (lK ka) = 4 * (Z.of_N (lK ka) / 4) + 1).
    { pose proof (Z.div_mod (Z.of_N (lK ka)) 4 ltac:(lia)) as DM.
      assert (Hm : Z.of_N (lK ka) mod 4 = 1).
      { unfold lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S, N2Z.inj_add, N2Z.inj_mul.
        change (Z.of_N 4) with 4. change (Z.of_N 1) with 1. rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. reflexivity. }
      lia. }
    lia. }
  rewrite E4, Z.mod_add by lia. reflexivity.
Qed.
Lemma pow_m3 t : (ka + 8 <= t)%nat -> exists q, 4 ^ Z.of_nat t = q * mZ h.
Proof.
  intro H. unfold mZ, h. destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 7))) (Z.of_nat t) ltac:(lia)) as [q E]. exists q. exact E.
Qed.
Theorem wokG3_K : WokG (AP P3) (ucz3 lin3k_phi.pA) P3 h (c3K ka h) = true.
Proof.
  pose proof P3_ka as HP3. pose proof P3_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv.
  assert (Ek : h = (k + 8)%nat) by (unfold h, k; lia).
  destruct (uvi3_ok k) as (l1 & s1 & E1 & Hs1). destruct (uvo3_ok k) as (l2 & s2 & E2 & Hs2).
  assert (H3L : (3 * LpN (k + 7) + 1 = 65536 * v)%N).
  { rewrite <- pow4_Lp. rewrite (pw k 7). change (p4 7) with 16384%N. fold v. lia. }
  apply (WokG_word (ucz3 lin3k_phi.pA) P3 h (c3K ka h) (uL3 k) l1 s1 l2 s2); cbn [ucz3 uvi uvo ub map unfz]; try lia.
  - exact c3K_m4.
  - rewrite c3K_m4. change (uD (ucz3 lin3k_phi.pA)) with 0.
    assert (EX : (AP P3 + 0 - (c3K ka h - 3)) mod mZ h = Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]))).
    { destruct (pow_m3 (S P3) ltac:(lia)) as [q Eq].
      pose proof (Z.div_mod (c3z ka) (mZ h) ltac:(pose proof (mZ_pos h); lia)) as DM. fold (c3K ka h) in DM.
      pose proof (uvi3_Tv k) as ET. fold v in ET. pose proof (Tv_ub (uL3 k ++ [lin3k_phi.pA; pD; pD; pD])) as HU. rewrite uvi3_len, <- Ek in HU.
      pose proof (land3_c3z ka Hk) as EL. fold P3 in EL. rewrite Eq in EL. pose proof (lK_Z ka ltac:(lia)) as ElK. rewrite Eu in ElK.
      apply (mod3 (Z.of_nat (S h)) _ _ (6 * q + 3 * (c3z ka / mZ h))); [lia| |].
      - fold (mZ h).
        revert DM EL. generalize (mZ h), (c3z ka / mZ h), (c3K ka h), (AP P3), (c3z ka). intros mm d c A cz DM EL.
        assert (ET' : 3 * Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD])) = 25600 * Z.of_N v + 1280) by lia.
        revert ET'. generalize (Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD]))). intros T ET'. lia.
      - assert (HU' : Z.of_N (Tv (uL3 k ++ [lin3k_phi.pA; pD; pD; pD])) + 4 <= Z.of_N (p4 (S h))) by lia.
        rewrite N2Z.inj_pow, nat_N_Z in HU'. change (Z.of_N 4) with 4 in HU'. lia. }
    rewrite EX. apply N2Z.id.
  - apply uvi3_NF.
  - rewrite uvi3_len. lia.
  - exact E1.
  - exact E2.
Qed.
Theorem mwin3_K : mwin false P3 h h (Z.to_N ((12 * Z.of_nat P3 + 16 + 4 * c3K ka h) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof.
  pose proof P3_ka as HP3. pose proof P3_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv. pose proof c3z3 as Ec.
  assert (Ek : h = S (k + 7)) by (unfold h, k; lia).
  pose proof (wx3_Tv k) as ETx. pose proof (w43_Tv k) as ET4. fold v in ETx, ET4.
  assert (EMn : p4 (S (S h)) = (1048576 * v)%N).
  { rewrite Ek, (pw3 k 7). change (p4 7) with 16384%N. fold v. lia. }
  assert (Ejw : p4 h = (65536 * v)%N).
  { rewrite Ek, (pw k 7). change (p4 7) with 16384%N. fold v. lia. }
  assert (EMz : 4 ^ Z.of_nat (S (S h)) = 1048576 * Z.of_N v).
  { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow, nat_N_Z in EMn. change (Z.of_N 4) with 4 in EMn. lia. }
  set (xm := Tv (wxL3 k)) in *.
  assert (Hxm : (3 * xm = 102400 * v + 5180)%N) by exact ETx.
  assert (Edm : (12 * Z.of_nat P3 + 16 + 4 * c3K ka h) mod 4 ^ Z.of_nat (S (S h)) = 1048576 * Z.of_N v - Z.of_N xm).
  { pose proof (Z.div_mod (c3z ka) (mZ h) ltac:(pose proof (mZ_pos h); lia)) as DM. fold (c3K ka h) in DM.
    assert (Em : 4 * mZ h = 1048576 * Z.of_N v).
    { rewrite <- EMz. unfold mZ. rewrite (Nat2Z.inj_succ (S h)), Z.pow_succ_r by lia. reflexivity. }
    apply (mod3 (Z.of_nat (S (S h))) _ _ (- 3 * (c3z ka / mZ h) - 3)); [lia| |].
    - rewrite EMz. revert DM Em. generalize (mZ h), (c3z ka / mZ h), (c3K ka h). intros mm d c DM Em.
      assert (Hx : 3 * Z.of_N xm = 102400 * Z.of_N v + 5180) by lia.
      revert Hx. generalize (Z.of_N xm). intros x Hx. nia.
    - rewrite EMz. lia. }
  rewrite Edm.
  assert (Edn : Z.to_N (1048576 * Z.of_N v - Z.of_N xm) = (1048576 * v - xm)%N) by lia.
  rewrite Edn.
  assert (HPv : Z.of_nat P3 <= 982 * Z.of_N v) by lia.
  assert (G4 : (4 * N.of_nat (2 * P3 + 1) + 7 <= p4 h)%N) by (rewrite Ejw; lia).
  assert (Gd4 : ((1048576 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (wxL3 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(lia)) as DM. rewrite Hm4 in DM.
    replace (1048576 * v - xm)%N with ((262144 * v - xm / 4) * 4)%N by (clear - DM Hxm Hv; lia). apply N.Div0.mod_mul. }
  assert (Gd0 : (1048576 * v - xm)%N <> 0%N) by (clear - Hxm Hv; lia).
  assert (Gx : ((p4 (S (S h)) - (1048576 * v - xm)) mod p4 (S (S h)) = xm)%N).
  { rewrite EMn. replace (1048576 * v - (1048576 * v - xm))%N with xm by (clear - Hxm Hv; lia). apply N.mod_small. clear - Hxm Hv. lia. }
  assert (Gl : length (wxL3 k) = S h) by (rewrite wx3_len; unfold h, k; clear - Hk; lia).
  assert (Gs : (xm + 4 * N.of_nat (S P3) + 7 <= p4 (S (S h)))%N) by (rewrite EMn; clear - Hxm HPv Hv; lia).
  assert (Glt : (xm < p4 h)%N) by (rewrite Ejw; clear - Hxm Hv; lia).
  assert (G44 : (4 * xm = Tv (w4L3 k))%N) by (clear - Hxm ET4; lia).
  assert (Gl4 : length (w4L3 k) = (h + 1)%nat) by (rewrite w43_len; unfold h, k; clear - Hk; lia).
  exact (mwinF_word P3 h h _ (wxL3 k) (w4L3 k) ltac:(unfold h; clear; lia) ltac:(clear; lia) ltac:(unfold h; clear - HP3; lia) G4 Gd4 Gd0 Gx (wx3_NF k) Gl (wx3_ok k) Gs Glt G44
           (w43_NF k) Gl4 (w43_ok k)).
Qed.
End K3w.
