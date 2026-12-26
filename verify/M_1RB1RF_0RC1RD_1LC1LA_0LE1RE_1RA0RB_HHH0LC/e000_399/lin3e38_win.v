From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e12_unit2 lin3e12_inv2 lin3e19_can lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_sz lin3e38_k2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma okS_repC t l s : okS t = Some (l, s) -> forall m, exists s', okS (rep pC t m) = Some (LpN (length (rep pC t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [rep]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [rep okS length]. rewrite E. eexists. split; [rewrite !LpN_S; reflexivity|]. lia.
Qed.
Lemma tail3_wNF u : lin3e12_inv2.tail3 (wNF u) = Some u.
Proof. unfold lin3e12_inv2.tail3, wNF. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.
Lemma Wok2_word P h c u l1 s1 l2 s2 : (3 <= h)%nat -> (h <= P)%nat -> (c mod 4 = 3)%Z ->
  Z.to_N ((AP P + 4 - (c - c mod 4)) mod mZ h) = Tv (wNF u) -> NF (wNF u) -> length (wNF u) = h ->
  okS (wIn u) = Some (l1, s1) -> okS (wOut u) = Some (l2, s2) -> N.of_nat (P - h) <= s1 -> N.of_nat (P - h) <= s2 ->
  Wok2 P h c = true.
Proof.
  intros H1 H2 Hc HY Hn Hl E1 E2 Hs1 Hs2. unfold Wok2. cbv zeta. rewrite HY, <- Hl, (lowW_Tv _ Hn), tail3_wNF, E1, E2, Tv_mod4, Hl.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Z.eqb_eq _ _) Hc).
  rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hs2). reflexivity.
Qed.
Lemma mwinF_word p k0 jw dm wx w4 : (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw + 2 <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  dm mod 4 = 0 -> dm <> 0 -> (p4 (S (S jw)) - dm) mod p4 (S (S jw)) = Tv wx ->
  NF wx -> length wx = S jw -> okb wx = true -> Tv wx + 4 * N.of_nat (S p) + 7 <= p4 (S (S jw)) ->
  Tv wx < p4 jw -> 4 * Tv wx = Tv w4 -> NF w4 -> length w4 = (jw + 1)%nat -> okb w4 = true ->
  mwin false p k0 jw dm = true.
Proof.
  intros H1 H2 H3 H4 Hd4 Hd0 Ex Nx Lx Ox Sx Hlt E4 N4 L4 O4. unfold mwin. cbv zeta. rewrite Ex.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Nat.leb_le _ _) H3), (proj2 (N.leb_le _ _) H4).
  rewrite (proj2 (N.eqb_eq _ _) Hd4), (proj2 (N.eqb_neq _ _) Hd0).
  rewrite (crB4_word (S p) (S jw) wx Nx Lx Ox Sx).
  rewrite (N.div_small _ _ Hlt). rewrite E4, <- L4, (lowW_Tv w4 N4), O4. reflexivity.
Qed.
Definition uL2 (k : nat) : list ps := pD :: pD :: lin3k_phi.pA :: rep pC [] k.
Definition wxL2 (k : nat) : list ps := pD :: pD :: lin3k_phi.pA :: rep pC [pB; pD; pD; pC] k.
Definition w4L2 (k : nat) : list ps := pD :: lin3k_phi.pA :: rep pC [pB; pD; pD; pC; pD] k.
Section Words.
Variable k : nat.
Let v := p4 k.
Lemma wNF_u : wNF (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [pB; pD; pD] k.
Proof. unfold wNF, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wIn_u : wIn (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [pB; pD; pDp] k.
Proof. unfold wIn, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wOut_u : wOut (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [pC; pB; pB; pDp] k.
Proof. unfold wOut, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wNF_len : length (wNF (uL2 k)) = (k + 6)%nat.
Proof. rewrite wNF_u. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wNF_NFu : NF (wNF (uL2 k)).
Proof. rewrite wNF_u. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wNF_Tv : 3 * Tv (wNF (uL2 k)) = 2560 * v + 128.
Proof.
  rewrite wNF_u. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pD; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 3) in *. fold v in T |- *.
  change (p4 4) with 256 in T. change (p4 3) with 64 in *. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma wIn_ok : exists l s, okS (wIn (uL2 k)) = Some (l, s) /\ 3 * LpN (k + 5) <= s.
Proof.
  destruct (okS_repC [pB; pD; pDp] 85 39 eq_refl k) as (s & E & Hs). rewrite wIn_u.
  pose proof (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 5)%nat with (S (S (k + 3))) by lia. rewrite !LpN_S. lia.
Qed.
Lemma wOut_ok : exists l s, okS (wOut (uL2 k)) = Some (l, s) /\ 3 * LpN (k + 5) <= s.
Proof.
  destruct (okS_repC [pC; pB; pB; pDp] 341 198 eq_refl k) as (s & E & Hs). rewrite wOut_u.
  pose proof (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 5)%nat with (S (S (k + 3))) by lia. rewrite !LpN_S.
  replace (k + 4)%nat with (S (k + 3)) by lia. rewrite LpN_S. pose proof (LpN_pos (k + 3)). lia.
Qed.
Lemma wx_len : length (wxL2 k) = (k + 7)%nat.
Proof. unfold wxL2. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma w4_len : length (w4L2 k) = (k + 7)%nat.
Proof. unfold w4L2. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wx_NF : NF (wxL2 k). Proof. unfold wxL2. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma w4_NF : NF (w4L2 k). Proof. unfold w4L2. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wx_Tv : 3 * Tv (wxL2 k) = 10240 * v + 524.
Proof.
  unfold wxL2. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pD; pD; pC] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 4) in *. fold v in T |- *.
  change (p4 5) with 1024 in T. change (p4 4) with 256 in *. change (p4 3) with 64 in T. change (p4 2) with 16 in T. change (p4 1) with 4 in T. lia.
Qed.
Lemma w4_Tv : 3 * Tv (w4L2 k) = 40960 * v + 2096.
Proof.
  unfold w4L2. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pD; pD; pC; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 5) in *. fold v in T |- *.
  change (p4 6) with 4096 in T. change (p4 5) with 1024 in *. change (p4 4) with 256 in T. change (p4 3) with 64 in T. change (p4 2) with 16 in T.
  change (p4 1) with 4 in T. lia.
Qed.
Lemma wx_ok : okb (wxL2 k) = true.
Proof.
  destruct (okS_repC [pB; pD; pD; pC] 341 164 eq_refl k) as (s & E & Hs). unfold wxL2.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia))))).
Qed.
Lemma w4_ok : okb (w4L2 k) = true.
Proof.
  destruct (okS_repC [pB; pD; pD; pC; pD] 1365 671 eq_refl k) as (s & E & Hs). unfold w4L2.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))).
Qed.
End Words.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P2 := Pnx (PK ka).
Let k := (ka - 1)%nat.
Let HR2 : RegSz P2. Proof. exact (regP2 ka Hk). Qed.
Let v := p4 k.
Local Open Scope Z_scope.
Lemma u_v : 4 ^ Z.of_nat ka = 4 * Z.of_N v.
Proof.
  unfold v. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4. replace (Z.of_nat ka) with (Z.succ (Z.of_nat k)) by (unfold k; lia).
  rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma v_ge : 16 <= Z.of_N v.
Proof.
  unfold v. replace k with (2 + (k - 2))%nat by (unfold k; lia). rewrite p4_add. pose proof (p4_pos (k - 2)). change (p4 2) with 16%N. lia.
Qed.
Lemma P2_u : 3 * Z.of_nat P2 = 184 * 4 ^ Z.of_nat ka - 40.
Proof. pose proof (P_u ka Hk) as E. unfold P2, Pnx. lia. Qed.
Lemma P2_ka : (4 * ka + 30 <= P2)%nat.
Proof. pose proof (P_ka ka Hk). unfold P2, Pnx. lia. Qed.
Lemma c2z3 : 3 * c2z ka = - 1192 * 4 ^ Z.of_nat ka - 23.
Proof. pose proof (lK_Z ka ltac:(lia)) as E. unfold c2z. lia. Qed.
Lemma c2K_m4 : c2K ka mod 4 = 3.
Proof.
  unfold c2K. rewrite mod_mZ_4. pose proof c2z3 as E. pose proof u_v as Eu. pose proof v_ge as Hv.
  assert (E4 : exists w, c2z ka = 3 + w * 4).
  { exists ((c2z ka - 3) / 4). assert (D : (c2z ka - 3) mod 4 = 0).
    { assert (H3 : 3 * (c2z ka - 3) = (- 1192 * Z.of_N v - 8) * 4) by lia.
      assert (D3 : (4 | 3 * (c2z ka - 3))) by (exists (- 1192 * Z.of_N v - 8); exact H3).
      apply Znumtheory.Gauss in D3; [apply Znumtheory.Zdivide_mod; exact D3|].
      apply Znumtheory.Zgcd_1_rel_prime. reflexivity. }
    pose proof (Z.div_mod (c2z ka - 3) 4 ltac:(lia)) as DM. lia. }
  destruct E4 as [w Ew]. rewrite Ew. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma pow_m t : (ka + 6 <= t)%nat -> exists q, 4 ^ Z.of_nat t = q * mZ (ka + 5).
Proof.
  intro H. unfold mZ. destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 5))) (Z.of_nat t) ltac:(lia)) as [q E]. exists q. exact E.
Qed.
Theorem wok2_K : Wok2 P2 (ka + 5) (c2K ka) = true.
Proof.
  pose proof P2_ka as HP2. pose proof P2_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv. pose proof c2z3 as Ec.
  assert (Ek : (ka + 5)%nat = (k + 6)%nat) by (unfold k; lia).
  destruct (wIn_ok k) as (l1 & s1 & E1 & Hs1). destruct (wOut_ok k) as (l2 & s2 & E2 & Hs2).
  assert (H3L : (3 * LpN (k + 5) + 1 = 4096 * v)%N).
  { rewrite <- pow4_Lp. rewrite (pw k 5). change (p4 5) with 1024%N. fold v. lia. }
  apply (Wok2_word P2 (ka + 5) (c2K ka) (uL2 k) l1 s1 l2 s2); try lia.
  - exact c2K_m4.
  - rewrite c2K_m4.
    assert (EX : (AP P2 + 4 - (c2K ka - 3)) mod mZ (ka + 5) = Z.of_N (Tv (wNF (uL2 k)))).
    { destruct (pow_m (S P2) ltac:(lia)) as [q Eq].
      pose proof (Z.div_mod (c2z ka) (mZ (ka + 5)) ltac:(pose proof (mZ_pos (ka + 5)); lia)) as DM. fold (c2K ka) in DM.
      pose proof (wNF_Tv k) as ET. fold v in ET. pose proof (Tv_ub (wNF (uL2 k))) as HU. rewrite wNF_len, <- Ek in HU.
      apply (mod3 (Z.of_nat (S (ka + 5))) _ _ (6 * q + 3 * (c2z ka / mZ (ka + 5)))); [lia| |].
      - rewrite (AP_R P2 HR2). pose proof (pow4_L P2) as EL. rewrite Eq in EL. fold (mZ (ka + 5)).
        revert DM EL. generalize (mZ (ka + 5)), (c2z ka / mZ (ka + 5)), (c2K ka), (Z.of_N (LpN P2)). intros mm d c L DM EL.
        assert (ET' : 3 * Z.of_N (Tv (wNF (uL2 k))) = 2560 * Z.of_N v + 128) by lia.
        revert ET'. generalize (Z.of_N (Tv (wNF (uL2 k)))). intros T ET'. lia.
      - assert (HU' : Z.of_N (Tv (wNF (uL2 k))) + 4 <= Z.of_N (p4 (S (ka + 5)))) by lia.
        rewrite N2Z.inj_pow, nat_N_Z in HU'. change (Z.of_N 4) with 4 in HU'. lia. }
    rewrite EX. apply N2Z.id.
  - apply wNF_NFu.
  - rewrite wNF_len. lia.
  - exact E1.
  - exact E2.
Qed.
Theorem mwin2_K : mwin false P2 (ka + 5) (ka + 5) (Z.to_N ((12 * Z.of_nat P2 + 16 + 4 * c2K ka) mod 4 ^ Z.of_nat (S (S (ka + 5))))) = true.
Proof.
  pose proof P2_ka as HP2. pose proof P2_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv. pose proof c2z3 as Ec.
  assert (Ek : (ka + 5)%nat = S (k + 5)) by (unfold k; lia).
  pose proof (wx_Tv k) as ETx. pose proof (w4_Tv k) as ET4. fold v in ETx, ET4.
  assert (EMn : p4 (S (S (ka + 5))) = (65536 * v)%N).
  { rewrite Ek, (pw3 k 5). change (p4 5) with 1024%N. fold v. lia. }
  assert (Ejw : p4 (ka + 5) = (4096 * v)%N).
  { rewrite Ek, (pw k 5). change (p4 5) with 1024%N. fold v. lia. }
  assert (EMz : 4 ^ Z.of_nat (S (S (ka + 5))) = 65536 * Z.of_N v).
  { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow, nat_N_Z in EMn. change (Z.of_N 4) with 4 in EMn. lia. }
  set (xm := Tv (wxL2 k)) in *.
  assert (Hxm : (3 * xm = 10240 * v + 524)%N) by exact ETx.
  assert (Edm : (12 * Z.of_nat P2 + 16 + 4 * c2K ka) mod 4 ^ Z.of_nat (S (S (ka + 5))) = 65536 * Z.of_N v - Z.of_N xm).
  { pose proof (Z.div_mod (c2z ka) (mZ (ka + 5)) ltac:(pose proof (mZ_pos (ka + 5)); lia)) as DM. fold (c2K ka) in DM.
    assert (Em : 4 * mZ (ka + 5) = 65536 * Z.of_N v).
    { rewrite <- EMz. unfold mZ. rewrite (Nat2Z.inj_succ (S (ka + 5))), Z.pow_succ_r by lia. reflexivity. }
    apply (mod3 (Z.of_nat (S (S (ka + 5)))) _ _ (- 3 * (c2z ka / mZ (ka + 5)) - 3)); [lia| |].
    - rewrite EMz. revert DM Em. generalize (mZ (ka + 5)), (c2z ka / mZ (ka + 5)), (c2K ka). intros mm d c DM Em.
      assert (Hx : 3 * Z.of_N xm = 10240 * Z.of_N v + 524) by lia.
      revert Hx. generalize (Z.of_N xm). intros x Hx. nia.
    - rewrite EMz. lia. }
  rewrite Edm.
  assert (Edn : Z.to_N (65536 * Z.of_N v - Z.of_N xm) = (65536 * v - xm)%N) by lia.
  rewrite Edn.
  assert (HPv : Z.of_nat P2 <= 248 * Z.of_N v) by lia.
  assert (G4 : (4 * N.of_nat (2 * P2 + 1) + 7 <= p4 (ka + 5))%N) by (rewrite Ejw; lia).
  assert (Gd4 : ((65536 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (wxL2 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(lia)) as DM. rewrite Hm4 in DM.
    replace (65536 * v - xm)%N with ((16384 * v - xm / 4) * 4)%N by (clear - DM Hxm Hv; lia). apply N.Div0.mod_mul. }
  assert (Gd0 : (65536 * v - xm)%N <> 0%N) by (clear - Hxm Hv; lia).
  assert (Gx : ((p4 (S (S (ka + 5))) - (65536 * v - xm)) mod p4 (S (S (ka + 5))) = xm)%N).
  { rewrite EMn. replace (65536 * v - (65536 * v - xm))%N with xm by (clear - Hxm Hv; lia). apply N.mod_small. clear - Hxm Hv. lia. }
  assert (Gl : length (wxL2 k) = S (ka + 5)) by (rewrite wx_len; unfold k; clear - Hk; lia).
  assert (Gs : (xm + 4 * N.of_nat (S P2) + 7 <= p4 (S (S (ka + 5))))%N) by (rewrite EMn; clear - Hxm HPv Hv; lia).
  assert (Glt : (xm < p4 (ka + 5))%N) by (rewrite Ejw; clear - Hxm Hv; lia).
  assert (G44 : (4 * xm = Tv (w4L2 k))%N) by (clear - Hxm ET4; lia).
  assert (Gl4 : length (w4L2 k) = (ka + 5 + 1)%nat) by (rewrite w4_len; unfold k; clear - Hk; lia).
  exact (mwinF_word P2 (ka + 5) (ka + 5) _ (wxL2 k) (w4L2 k) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - HP2; lia) G4 Gd4 Gd0 Gx (wx_NF k) Gl (wx_ok k) Gs Glt G44
           (w4_NF k) Gl4 (w4_ok k)).
Qed.
End K.
