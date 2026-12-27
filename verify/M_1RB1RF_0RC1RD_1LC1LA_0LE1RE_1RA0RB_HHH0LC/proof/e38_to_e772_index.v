(* 18 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c5_to_d20_phase c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc
 e12_to_e40_clsx e17_to_e19_step e17_to_f74_low e19_chain_to_chain e22_aend_to_aend e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall
 e28_to_e272_landing e30_to_e40_chk e35_to_e36_word e35_to_e702_cancel e503_to_e537_digit e92_to_e509_factor s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e38_win.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e12_unit2 lin3e12_inv2 lin3e19_can lin3e20_zone lin3e22_climb
 lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_sz lin3e38_k2.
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
  { rewrite Ek, (pw3 k 5). change (p4 5) with 1024%N. fold v. clear - v;lia. }
  assert (Ejw : p4 (ka + 5) = (4096 * v)%N).
  { rewrite Ek, (pw k 5). change (p4 5) with 1024%N. fold v. lia. }
  assert (EMz : 4 ^ Z.of_nat (S (S (ka + 5))) = 65536 * Z.of_N v).
  { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow, nat_N_Z in EMn. change (Z.of_N 4) with 4 in EMn. lia. }
  set (xm := Tv (wxL2 k)) in *.
  assert (Hxm : (3 * xm = 10240 * v + 524)%N) by exact ETx.
  assert (Edm : (12 * Z.of_nat P2 + 16 + 4 * c2K ka) mod 4 ^ Z.of_nat (S (S (ka + 5))) = 65536 * Z.of_N v - Z.of_N xm).
  { pose proof (Z.div_mod (c2z ka) (mZ (ka + 5)) ltac:(pose proof (mZ_pos (ka + 5)); (clear - H;lia))) as DM. fold (c2K ka) in DM.
    assert (Em : 4 * mZ (ka + 5) = 65536 * Z.of_N v).
    { rewrite <- EMz. unfold mZ. rewrite (Nat2Z.inj_succ (S (ka + 5))), Z.pow_succ_r by lia. reflexivity. }
    apply (mod3 (Z.of_nat (S (S (ka + 5)))) _ _ (- 3 * (c2z ka / mZ (ka + 5)) - 3)); [(clear - Hk;lia)| |].
    - rewrite EMz. revert DM Em. generalize (mZ (ka + 5)), (c2z ka / mZ (ka + 5)), (c2K ka). intros mm d c DM Em.
      assert (Hx : 3 * Z.of_N xm = 10240 * Z.of_N v + 524) by lia.
      revert Hx. generalize (Z.of_N xm). intros x Hx. clear - DM EP ETx Ec Em Eu Hk Hx Hxm P2 v xm;nia.
    - rewrite EMz. clear - DM EP ET4 ETx Ec Em Eu HP2 Hk Hv Hxm P2 k v xm;lia. }
  rewrite Edm.
  assert (Edn : Z.to_N (65536 * Z.of_N v - Z.of_N xm) = (65536 * v - xm)%N) by lia.
  rewrite Edn.
  assert (HPv : Z.of_nat P2 <= 248 * Z.of_N v) by (clear - EP ET4 Ec Eu Hk Hv P2 k v;lia).
  assert (G4 : (4 * N.of_nat (2 * P2 + 1) + 7 <= p4 (ka + 5))%N) by (rewrite Ejw; (clear - EMn EP ET4 ETx Ec Edm Eu Hk Hv Hxm P2 k v xm;lia)).
  assert (Gd4 : ((65536 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (wxL2 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(clear;lia)) as DM. rewrite Hm4 in DM.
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
End lin3e38_win.

Module lin3e39_ncfz.
Import lin3k_phi.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition ucb3 : lin3e15_ucls.ucl := lin3e15_ucls.mkU 3 [pB] [pB; pB] 9 8.
End lin3e39_ncfz.

Module lin3zg_tail.
(* The child word that ends in any two digits a pA and becomes b pDp.  lin3e272_gate (pC -> pB), lin3e424_gate (pB -> pA) and lin3e580_gate (pD -> pC) are the instances.
   cert_tail : the certificate for one such word;  tail_low : the test on the low digits is enough;  sound_of : from a certificate for numbers Y of N to the form with Z and a legal child. *)
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c5_res lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells
 lin3r20_jumpc lin3e15_psi lin3r14_win lin3e19_land lin3e19_head lin3e19_step lin3e19_chain lin3e19_can lin3e19_cert lin3e28_crit lin3e12_unit2
 lin3e36_deb.
Definition okTail (t t' : list ps) (w : list ps) := exists v, w=v++t /\ okW (v++t').
Theorem cert_tail (a b : ps) (l : list nat) (r : nat) : NF [b] -> Tv [b;pDp] = Tv [a;pA] + 4 -> Forall (le 2) l ->
  (forall v, NF v -> lin3s_frame.psweep [3%nat] (enc (dg (v++[b;pDp]) ++ [0])%nat) = Some (2::2::l++stk (dg v)++[3])%nat) ->
  (forall v, NF v -> iterC r (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ l++stk (dg v)++[3])%nat [Tp]) tE = Some (enc (2::dg (v++[a;pA])++[0;1])%nat,tE,0%nat)) ->
  forall P rho gbc c Yd (kr ur : nat) w h0 W0,
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 2 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF w -> okTail [a;pA] [b;pDp] w -> length w=S P ->
  (Z.of_N (Tv w)-(4*Z.of_nat (S P)+8) = psi (FE (S P) tE) rho - Z.of_N (gbc-1))%Z ->
  (iterC kr (enc (2::dg w++[0;1])%nat) tE =
     Some (enc ((2 :: [N.to_nat h0]) ++ dg W0 ++ [0])%nat, tE, ur)) ->
  (h0 = 0 \/ h0 = 1) -> okW W0 -> fzl W0 = true -> length W0 = S P -> 1 <= valW W0 ->
  N.of_nat ur <= 6 * LpN P ->
  (exists cs fin sf, chainb (S P) (valW W0 + offO (S P) h0) (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6]) cs fin =
                       Some ((2 * P + 3)%nat, sf, 4%nat) /\ sf <= 2 * LpN (2 * P + 3)) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros Hb HT Hl2 Hsw Htn P rho gbc c Yd kr ur w h0 W0 HP Hr Hg Ed EY Hn (v & -> & Hok) Hl Eq Hhead Hh0 Hok0 Hf0 Hl0 Hv0 Hur HC.
  assert (V:NF v) by exact (proj1 (proj1 (NF_app _ _) Hn)).
  assert (Len:length (v++[b;pDp])=S P) by (rewrite length_app in *;exact Hl).
  assert (HE : ESt (S P) (v++[b;pDp]) (valW (v++[b;pDp])))
    by (unfold ESt; repeat split; [exact Hok|exact (fzl_fz v [b] V Hb)|exact Len|lia]).
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Val).
  apply (cert_exA _ P rho gbc c Yd 1 (r+kr) ur (v++[b;pDp]) h0 W0 2 (l++stk (dg v)++[3])%nat); try assumption.
  - lia.
  - exact (fzl_fz v [b] V Hb).
  - rewrite Val, nfrz_app, (nfrz_NF v V), Tv_app, HT. rewrite Tv_app in Eq. change (N.of_nat 1) with 1.
    assert (E1:nfrz [b;pDp]=1) by exact (nfrz_fz [] [b] ltac:(constructor) Hb). rewrite E1. cbn [length] in Eq |- *. lia.
  - exact (Hsw v V).
  - constructor;[lia|]. apply Forall_app. split;[exact Hl2|]. apply Forall_app. split;[apply stk_ge2|repeat constructor].
  - exact (iterC_add r kr _ _ _ _ _ _ _ _ (Htn v V) Hhead).
  - unfold OSt. repeat split; try assumption. lia.
Qed.
Lemma tail_low (a b : ps) n j e : let w:=lowW e j in let v:=firstn (j-2) w in sD [b;pDp] <= sD [a;pA] -> (j<=n)%nat -> skipn (j-2) w=[a;pA] ->
 (Tv (v++[b;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[b;pDp]) = true -> okTail [a;pA] [b;pDp] (lowW e n).
Proof.
 intros w v D H S F. apply andb_prop in F as [C O]. apply N.leb_le in C.
 assert (L:lowW e j=v++[a;pA]) by (rewrite <- S;symmetry;apply firstn_skipn).
 destruct (lowW_hi (n-j) j e) as [u U]. replace (n-j+j)%nat with n in U by lia.
 pose proof (NF_lowW e n) as T. rewrite U in T.
 exists (u++v). rewrite <- !app_assoc. split;[rewrite <-L;exact U|].
 apply okW_crit2;[exact (proj1 (proj1 (NF_app _ _) T))|exact (okb_ok _ O)|].
 pose proof (sD_NF_bnd _ (NF_lowW e n)) as B.
 rewrite lowW_length,U,L,!sD_app in B. rewrite !sD_app,length_app.
 pose proof (lowW_length e j) as J. rewrite L,length_app in J.
 cbn [length] in J |- *. replace (length v+2)%nat with j by lia. lia.
Qed.
Local Open Scope Z_scope.
Theorem sound_of (G : nat -> N -> Prop) :
 (forall P rho gbc c Yd Y, (2 <= P)%nat -> (rho <= LpN (S P) - 1)%N -> (4 <= gbc)%N ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) ->
  (15 * Y < 44 * p4 (S P))%N -> G (S P) Y ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ (sf <= 2 * LpN (2 * P + 3))%N) ->
 forall P n rho g Y, n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y -> 0<=Y -> 15*Y<44*4^Z.of_nat n -> G n (Z.to_N Y) ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\ (sf<=2*LpN (2*P+3))%N.
Proof.
 intros C P n rho g Y -> L R G4 E B T W. destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & A).
 apply (C P rho g _ y (Z.to_N Y) L ltac:(lia) G4 D A); [rewrite Z2N.id by exact B;symmetry;exact E| |exact W].
 apply N2Z.inj_lt. rewrite !N2Z.inj_mul,Z2N.id by exact B. rewrite N2Z.inj_pow,nat_N_Z. exact T.
Qed.
End lin3zg_tail.

Module lin3e272_suffix.
Import lin3k_phi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e19_can lin3e28_crit.
Definition freezeB (n j:nat) e :=
 let w:=lowW e j in let v:=firstn (j-2) w in
 (Tv (v++[pB;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[pB;pDp]) &&
 match skipn (j-2) w with [pC;pA] => true | _ => false end.
Lemma frozen_low n j e : (j<=n)%nat -> freezeB n j e=true ->
 exists u, lowW e n=u++[pC;pA] /\ okW (u++[pB;pDp]).
Proof.
 intros H F. unfold freezeB in F. cbv zeta in F. apply andb_prop in F as [F V]. refine (lin3zg_tail.tail_low pC pB n j e _ H _ F);[discriminate|].
 destruct (skipn (j-2) (lowW e j)) as [|[| | | | | ] [|[| | | | | ] [|t q]]]; try discriminate;reflexivity.
Qed.
End lin3e272_suffix.

Module lin3e503_land.
Import lin3k_phi lin3s7_blk lin3e9_unit lin3e12_unit2 Znumtheory lin3e12_inv2 lin3e503_price lin3e503_base lin3e38_win.
Local Open Scope N_scope.
Definition full_land P r :=
 let Y:=(Y1 P r+4)%Z in let y:=Z.to_N Y in
 r mod 4=3 /\ 9*N.of_nat P+111<=r /\
 (0<=Y<2*4^Z.of_nat (S P))%Z /\ y mod 256=128 /\
 solvent y 3 39 (P-3).
Theorem land_exact P r :
 (3<=P)%nat -> (LandB2 P r=true <-> full_land P r).
Proof.
 intro H. unfold LandB2,full_land,RloN2. cbv zeta.
 set (Y:=(Y1 P r+4)%Z). set (y:=Z.to_N Y).
 rewrite !andb_true_iff,!N.eqb_eq,N.leb_le,!Z.leb_le.
 replace (lowW y P) with (lowW y (3+(P-3))) by (f_equal;lia).
 split.
 - intros (((((A & B) & C) & D) & E) & F).
   destruct (tail3 _) as [u|] eqn:R in F;[|discriminate].
   destruct (three_tail _ _ _ R) as (T & ->).
   split;[exact A|]. split;[exact B|]. split;[lia|].
   exact (conj (proj1 (base_three _ E) T) (proj1 (one_test _ _) F)).
 - intros (A & B & (C & D) & T & F).
   assert (E:y mod 4=0) by (pose proof (N.div_mod y 256 ltac:(lia));lia).
   split;[repeat split;lia|]. rewrite base_split,(proj2 (base_three _ E) T).
   change (above_base y 3 (P-3)++[pB;pD;pD]) with (wNF (above_base y 3 (P-3))).
   rewrite tail3_wNF. exact (proj2 (one_test _ _) F).
Qed.
Theorem full_land_sound P r : (3<=P)%nat -> full_land P r -> LandP2 P r.
Proof. intros K H. exact (LandB2_ok _ _ (proj2 (land_exact P r K) H)). Qed.
End lin3e503_land.

Module lin3e503_back.
Import lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e12_unit2 Znumtheory lin3e12_inv2 lin3e38_win lin3e503_land.
Local Open Scope N_scope.
Lemma ok_complete w : okW w -> exists l s, okS w=Some (l,s).
Proof.
 induction w as [|x w IH].
 - intro. eexists. eexists. reflexivity.
 - intros (H & V). destruct (IH H) as (l & s & E).
   pose proof (okS_ok _ _ _ E) as (_ & B & C).
   cbn [okS]. rewrite E. destruct x;try (eexists; eexists;reflexivity);
     try (subst w;eexists;eexists;reflexivity).
   rewrite (proj2 (N.leb_le 1 s) ltac:(lia)). eexists. eexists. reflexivity.
Qed.
Theorem land_iff P r : (3<=P)%nat -> (LandP2 P r <-> full_land P r).
Proof.
 intro H. split;[|exact (full_land_sound _ _ H)].
 intros (A & B & C & D & E & u & W & I & O).
 apply (proj1 (land_exact _ _ H)). unfold LandB2. cbv zeta.
 rewrite !andb_true_iff,!N.eqb_eq,N.leb_le,!Z.leb_le,W,tail3_wNF.
 destruct (ok_complete _ I) as (l & s & F). destruct (ok_complete _ O) as (m & v & J).
 rewrite F,J. assert (T:((Y1 P r+4) mod 4=0)%Z) by lia.
 rewrite <-(Z2N.id _ C) in T. change (Z.of_N (Z.to_N (Y1 P r+4)) mod Z.of_N 4=0)%Z in T.
 rewrite <-N2Z.inj_mod in T. repeat split;try reflexivity;(clear - A B C D H T;lia).
Qed.
End lin3e503_back.

Module lin3e498_words.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e12_unit2 lin3e22_climb lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_win.
Definition uL2 (k : nat) : list ps := pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC] k.
Definition wxL2 (k : nat) : list ps := pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] k.
Definition w4L2 (k : nat) : list ps := pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] k.
Section Words.
Variable k : nat.
Let v := p4 k.
Lemma wNF_u : wNF (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD] k.
Proof. unfold wNF, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wIn_u : wIn (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pDp] k.
Proof. unfold wIn, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wOut_u : wOut (uL2 k) = pD :: pD :: lin3k_phi.pA :: rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC; pB; pB; pDp] k.
Proof. unfold wOut, uL2. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma wNF_len : length (wNF (uL2 k)) = (k + 50)%nat.
Proof. rewrite wNF_u. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wNF_NFu : NF (wNF (uL2 k)).
Proof. rewrite wNF_u. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wNF_Tv : 3 * Tv (wNF (uL2 k)) = 792281625142643375935439503360*v + 123475272527927852662700114048.
Proof.
 rewrite wNF_u. cbn [Tv length tdg]. rewrite rep_len.
 pose proof (rep_Tv pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD] k) as T.
 change (3*Tv (rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD] k)+79228162514264337593543950336=202703435042192190256244064384+p4 (S (k+47))) in T.
 change (length [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD]) with 47%nat.
 rewrite (pw k 47) in *. change (p4 47) with 19807040628566084398385987584 in *. fold v in T |- *. lia.
Qed.
Lemma wIn_ok : exists l s, okS (wIn (uL2 k)) = Some (l, s) /\ 3 * LpN (k + 49) <= s.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pDp] 26409387504754779197847983445 3886783611177869169376420692 eq_refl k) as (s & E & Hs). rewrite wIn_u.
  pose proof (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 49)%nat with (S (S (k + 47))) by lia. rewrite !LpN_S. lia.
Qed.
Lemma wOut_ok : exists l s, okS (wOut (uL2 k)) = Some (l, s) /\ 3 * LpN (k + 49) <= s.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC; pB; pB; pDp] 105637550019019116791391933781 15547134444711476677505682931 eq_refl k) as (s & E & Hs). rewrite wOut_u.
  pose proof (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))) as E3. eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length]. replace (k + 49)%nat with (S (S (k + 47))) by lia. rewrite !LpN_S.
  replace (k + 48)%nat with (S (k + 47)) by lia. rewrite LpN_S. pose proof (LpN_pos (k + 47)). lia.
Qed.
Lemma wx_len : length (wxL2 k) = (k + 51)%nat.
Proof. unfold wxL2. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma w4_len : length (w4L2 k) = (k + 51)%nat.
Proof. unfold w4L2. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wx_NF : NF (wxL2 k). Proof. unfold wxL2. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma w4_NF : NF (w4L2 k). Proof. unfold w4L2. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wx_Tv : 3 * Tv (wxL2 k) = 3169126500570573503741758013440*v + 493901090111711410650800456204.
Proof.
 unfold wxL2. cbn [Tv length tdg]. rewrite rep_len.
 pose proof (rep_Tv pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] k) as T.
 change (3*Tv (rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] k)+316912650057057350374175801344=810813740168768761024976257548+p4 (S (k+48))) in T.
 change (length [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC]) with 48%nat.
 rewrite (pw k 48) in *. change (p4 48) with 79228162514264337593543950336 in *. fold v in T |- *. lia.
Qed.
Lemma w4_Tv : 3 * Tv (w4L2 k) = 12676506002282294014967032053760*v + 1975604360446845642603201824816.
Proof.
 unfold w4L2. cbn [Tv length tdg]. rewrite rep_len.
 pose proof (rep_Tv pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] k) as T.
 change (3*Tv (rep pC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] k)+1267650600228229401496703205376=3243254960675075044099905030192+p4 (S (k+49))) in T.
 change (length [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD]) with 49%nat.
 rewrite (pw k 49) in *. change (p4 49) with 316912650057057350374175801344 in *. fold v in T |- *. lia.
Qed.
Lemma wx_ok : okb (wxL2 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC] 105637550019019116791391933781 15547134444711476677505682897 eq_refl k) as (s & E & Hs). unfold wxL2.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia))))).
Qed.
Lemma w4_ok : okb (w4L2 k) = true.
Proof.
  destruct (okS_repC [lin3k_phi.pA;pC;pB;pB;pC;pC;pD;pB;lin3k_phi.pA;pD;pB;pD;pB;pB;pB;pB;pB;lin3k_phi.pA;pC;lin3k_phi.pA;pB;pD;lin3k_phi.pA;pD;pC;pC;pC;pD;pC;lin3k_phi.pA;pD;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pC;pB; pD; pD; pC; pD] 422550200076076467165567735125 62188537778845906710022731724 eq_refl k) as (s & E & Hs). unfold w4L2.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))).
Qed.
End Words.
End lin3e498_words.

Module lin3e508_bound.
Import lin3e503_price lin3e93_sweep lin3e508_dist.
Local Open Scope Z_scope.
Definition residue15 y e x := exists z, 15*Z.of_N y=x+p4 e*z.
Lemma shrink15 y e f x a : (e<=f)%nat ->
 residue15 y f (x+p4 e*a) -> residue15 y e x.
Proof.
 intros E [z H]. exists (a+p4 (f-e)*z).
 replace (p4 f) with (p4 e*p4 (f-e)) in H
   by (rewrite <-quad_plus;f_equal;lia).
 rewrite H. ring.
Qed.
Lemma keep15 y e f x : (e<=f)%nat -> residue15 y f x -> residue15 y e x.
Proof.
 intros E H. apply (shrink15 y e f x 0 E). rewrite Z.mul_0_r,Z.add_0_r. exact H.
Qed.
Lemma dist_mod y e x : residue15 y e x ->
 0<distance y e /\ exists v,15*distance y e+x=p4 e*v.
Proof.
 intros [z H]. unfold distance. pose proof (quad_pos e).
 split;[pose proof (Z.mod_pos_bound (Z.of_N y) (p4 e) ltac:(lia));lia|].
 exists (15+15*(Z.of_N y/p4 e)-z). rewrite Z.mod_eq by lia.
 ring_simplify. lia.
Qed.
Lemma dist_big y e x : (2<=e)%nat -> residue15 y e x ->
 (x= -32 \/ 0<=x) -> 2*x<=p4 e -> p4 e<=30*distance y e.
Proof.
 intros E H B C. destruct (dist_mod _ _ _ H) as [D [v V]].
 assert (P:0<15*distance y e+x).
 { destruct B as [->|B];[|lia].
   destruct e as [|[|e]];try lia. rewrite !quad_step in V.
   set (z:=p4 e*v). replace (4*(4*p4 e)*v) with (16*z) in V by (unfold z;ring).
   lia. }
 pose proof (quad_pos e). assert (1<=v) by nia. nia.
Qed.
Lemma short_credit y i : (i<=2)%nat -> residue15 y 4 (-32) ->
 0<=funds y 1 3 i.
Proof.
 intros I H. apply (dist_lower y i (2+i) (le_n _)).
 destruct (dist_mod _ _ _ (keep15 y (2+i) 4 _ ltac:(lia) H)) as (D & v & V).
 destruct i as [|[|[|i]]];try lia.
 all: cbn [Nat.add] in *.
 all: first [change (p4 2) with 16 in V|idtac].
 all: try change (p4 3) with 64 in V.
 all: try change (p4 4) with 256 in V.
 all: lia.
Qed.
End lin3e508_bound.

Module lin3e510_credit.
Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e503_back lin3e508_bound lin3e93_sweep.
Local Open Scope Z_scope.
Lemma credit_ok y h :
 okW (lowW y h) <-> solvent y 0 0 h.
Proof.
 replace (lowW y h) with (above_base y 0 h++nil) by (symmetry;apply (base_split y 0 h)).
 change 0 with (Z.of_N 0).
 rewrite <-(enough_iff _ 0 0 h nil eq_refl),<-(ordinary y 0 h nil eq_refl).
 split.
 - intro A. destruct (ok_complete _ A) as (l & s & E). rewrite E. reflexivity.
 - destruct (okS _) as [[l s]|] eqn:E;[intro;exact (proj1 (okS_ok _ _ _ E))|discriminate].
Qed.
Lemma initial_ok y c : residue15 y 6 c -> (c=320 \/ c= -580) ->
 solvent y 0 0 5.
Proof.
 intros [z E] C. change (p4 6) with 4096 in E.
 apply credit_ok. rewrite lowW_mod.
 assert (V:(y mod 4096=2752 \/ y mod 4096=2692)%N).
 { pose proof (Z.mod_pos_bound (Z.of_N y) 4096 ltac:(lia)).
   destruct C as [->| ->];[left|right];apply N2Z.inj;rewrite N2Z.inj_mod;
   change (Z.of_N 4096) with 4096;rewrite Z.mod_eq in * by lia;
   first [change (Z.of_N 2752) with 2752;lia|change (Z.of_N 2692) with 2692;lia]. }
 change (4^N.of_nat 6)%N with 4096%N. destruct V as [->| ->];apply okb_ok;reflexivity.
Qed.
Lemma sign_dist y e x : residue15 y e x ->
 ~ (15|x) -> -p4 e<=x -> 2*x<=p4 e -> p4 e<=30*distance y e.
Proof.
 intros H B A C. destruct (dist_mod _ _ _ H) as [D [v V]].
 assert (P:0<15*distance y e+x).
 { destruct (Z_lt_ge_dec 0 (15*distance y e+x));[assumption|].
   exfalso. apply B.
   pose proof (quad_pos e). assert (R:0<=v) by nia. assert (0<=p4 e*v) by nia.
   exists (-distance y e). lia. }
 pose proof (quad_pos e). assert (1<=v) by nia. nia.
Qed.
End lin3e510_credit.

Module lin3e510_spans.
Import lin3e503_price lin3e508_dist lin3s7_blk lin3e508_bound lin3e93_sweep lin3e510_credit.
Local Open Scope Z_scope.
Lemma large_step y i e c : (6<=e<=S i)%nat ->
 120*Z.of_nat (S i)<=p4 e ->
 residue15 y e c -> ~ (15|c) -> -p4 e<=c -> 2*c<=p4 e ->
 0<=funds y 0 0 i.
Proof.
 intros [L U] P H B A C. pose proof (sign_dist y e c H B A C).
 pose proof (dist_le y e (S i) U). pose proof (credit_dist y 0 0 i).
 assert (distance y 1<=4).
 { unfold distance. change (p4 1) with 4. pose proof (Z.mod_pos_bound (Z.of_N y) 4 ltac:(lia));lia. }
 cbn [Nat.add] in *. lia.
Qed.
Lemma scale_bound e : (6<=e)%nat -> 240*Z.of_nat e<=p4 e.
Proof. intro H. induction H;[change (p4 6) with 4096;lia|rewrite quad_step;lia]. Qed.
Theorem sparse_ok y t ka r c a :
 (6<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 (c=320 \/ c= -580) -> residue15 y t c ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 intros K T B C X A L U Y. apply credit_ok. intros i I.
 destruct (le_dec i 5) as [D|D].
 { exact (initial_ok y c (keep15 _ 6 t _ ltac:(lia) X) C i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(6<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 6 e ltac:(lia)) as R. change (p4 6) with 4096 in R.
   apply (large_step y i e c);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v V]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
End lin3e510_spans.

Module lin3e511_top.
Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e510_credit lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Lemma headroom y : residue15 y 6 640 ->
 (y mod 256=128)%N /\ solvent y 0 0 5.
Proof.
 intros [z E]. change (p4 6) with 4096 in E.
 assert (D:(y mod 4096=1408)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 4096) with 4096.
   change (Z.of_N 1408) with 1408. pose proof (Z.mod_pos_bound (Z.of_N y) 4096 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia. }
 split.
 - pose proof (N.div_mod y 4096 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (16*(y/4096)+5));lia.
 - apply credit_ok. rewrite lowW_mod. change (4^N.of_nat 6)%N with 4096%N.
   rewrite D. apply okb_ok;reflexivity.
Qed.
Theorem upper_credit y t ka r a :
 (6<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 residue15 y t 640 ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 (y mod 256=128)%N /\ okW (lowW y (ka+r-1)).
Proof.
 intros K T B X A L U Y. destruct (headroom y (keep15 _ 6 t _ ltac:(lia) X)) as [R0 V]. split;[exact R0|]. apply credit_ok. intros i I.
 destruct (le_dec i 5) as [D|D].
 { exact (V i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(6<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 6 e ltac:(lia)) as R. change (p4 6) with 4096 in R.
   apply (large_step y i e 640);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(clear - D;lia));(clear - D H R0;lia).
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v Eq]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
End lin3e511_top.

Module lin3e508_sparse.
Import lin3e503_price lin3e93_sweep lin3e508_dist lin3e508_bound.
Local Open Scope Z_scope.
Lemma quad_growth e : (5<=e)%nat -> 120*Z.of_nat e<=p4 e.
Proof.
 intro H. induction H;[change (p4 5) with 1024;lia|rewrite quad_step;lia].
Qed.
Lemma pay_at y i e x : (2<=e<=2+i)%nat ->
 residue15 y e x -> (x= -32 \/ 0<=x) -> 2*x<=p4 e ->
 120*Z.of_nat (2+i)<=p4 e -> 0<=funds y 1 3 i.
Proof.
 intros [L U] A B C F. apply (dist_lower _ _ _ U).
 pose proof (dist_big _ _ _ L A B C). lia.
Qed.
Theorem sparse_credit y t k r a b P :
 (6<=t<=k)%nat -> (t<=r)%nat ->
 240*Z.of_nat r<=p4 t -> 120*Z.of_nat (2+P)<=p4 (k+r) ->
 0<=a -> 2*a<=p4 r ->
 0<=a+p4 k*b -> 2*(a+p4 k*b)<=p4 (k+r) ->
 residue15 y t (-32) -> residue15 y (k+r) (a+p4 k*b) ->
 solvent y 1 3 P.
Proof.
 intros T J R U A B C D X Z i I. set (w:=(2+i)%nat).
 destruct (le_dec w 4) as [E|E].
 { apply short_credit;[unfold w in E;lia|exact (keep15 y 4 t _ ltac:(lia) X)]. }
 destruct (le_dec w t) as [F|F].
 { apply (pay_at y i w (-32));try (unfold w in *;lia).
   + exact (keep15 _ _ _ _ F X).
   + pose proof (quad_pos w);lia.
   + apply quad_growth. lia. }
 destruct (le_dec w (2*r)) as [G|G].
 { apply (pay_at y i t (-32));try assumption;try (unfold w in *;lia).
 }
 destruct (le_dec w (k+r)) as [H|H].
 { assert (V:residue15 y k a) by (apply (shrink15 y k (k+r) a b);[lia|exact Z]).
   set (e:=Nat.min w k).
   assert (W:(r<=e /\ e<=w /\ e<=k /\ w<=2*e)%nat) by (unfold e;lia).
   apply (pay_at y i e a);try (unfold w in *;lia).
   + apply (keep15 _ _ _ _ (proj1 (proj2 (proj2 W))) V).
   + pose proof (quad_le r e ltac:(lia));lia.
   + destruct (le_dec w k).
     * unfold e. rewrite Nat.min_l by lia. apply quad_growth;lia.
     * unfold e in *. rewrite Nat.min_r by lia.
       assert (S:240*Z.of_nat k<=p4 k).
       { assert (L:forall x, (6<=x)%nat -> 240*Z.of_nat x<=p4 x).
         { intros x L. induction L;[change (p4 6) with 4096;lia|rewrite quad_step;lia]. }
         apply L;lia. }
       unfold w in *. lia. }
  apply (pay_at y i (k+r) (a+p4 k*b));try assumption;unfold w in *;lia.
Qed.
End lin3e508_sparse.

Module lin3e514_wide.
Import lin3e508_dist lin3s7_blk lin3e508_bound lin3e510_size lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Lemma min_room t : (18<=t)%nat -> 240*Z.of_nat (widthR (2*t))<=p4 t.
Proof.
 intro H. unfold widthR. induction H;[change (p4 18) with 68719476736;lia|rewrite quad_step;lia].
Qed.
Lemma min_a m j t : (t<=m)%nat -> exists z,smallA m j=275+p4 t*z.
Proof.
 intro H. destruct (early_a m j) as [z E]. exists (p4 (m-t)*z).
 rewrite Z.mul_assoc,<-quad_plus. replace (t+(m-t))%nat with m by lia. exact E.
Qed.
Lemma short_low ka m j y t :
 (18<=t<=ka /\ t<=m)%nat -> 15*Z.of_N y=smallA m j+p4 ka*smallB m j ->
 residue15 y t 275 /\ (y mod 256=189)%N.
Proof.
 intros K E. destruct (min_a m j t ltac:(lia)) as [z G].
 assert (H:residue15 y t 275).
 { apply (shrink15 y t ka 275 z ltac:(lia)). exists (smallB m j). rewrite <-G. exact E. }
 split;[exact H|].
 destruct (keep15 _ 4 t _ ltac:(lia) H) as [a D]. change (p4 4) with 256 in D.
 apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 256) with 256. change (Z.of_N 189) with 189.
 pose proof (Z.mod_pos_bound (Z.of_N y) 256 ltac:(lia)). rewrite Z.mod_eq in * by lia. clear - D H0. lia.
Qed.
Theorem wide_words ka m j y :
 (18<=ka /\ 18<=m<=2*ka)%nat -> (2<=j<=m)%nat ->
 15*Z.of_N y=smallA m j+p4 ka*smallB m j ->
 let h:=(ka+widthR m-1)%nat in let M:=(4^N.of_nat (S h))%N in
 (8*y<M)%N ->
 (y mod 256=189)%N /\ okW (lowW (y+3) h) /\ okW (lowW (M-(2*y+2)) h).
Proof.
 intros K J E h M V. set (t:=Nat.min m ka).
 assert (D0:(18<=t<=ka /\ t<=m /\ m<=2*t)%nat) by (unfold t;lia).
 destruct (short_low ka m j y t ltac:(lia) E) as [[z G] R].
 assert (B:240*Z.of_nat (widthR m)<=p4 t) by (pose proof (min_room t ltac:(lia));unfold widthR in *;lia).
 assert (T:(m<=widthR m)%nat) by (unfold widthR;lia).
 destruct (room_a m j J) as (A & L & _).
 assert (C:~(15|smallA m j+45)).
 { intros [v X]. unfold smallA in X. clear - X. lia. }
 assert (D:~(15| -2*smallA m j-30)).
 { intros [v X]. unfold smallA in X. clear - X. lia. }
 split;[exact R|]. split.
 - apply (sparse_ok _ t ka (widthR m) 320 (smallA m j+45));try assumption;try lia.
   + exists z. rewrite N2Z.inj_add. lia.
   + exists (smallB m j). rewrite N2Z.inj_add. lia.
 - assert (M0:Z.of_N M=p4 ka*p4 (widthR m)).
   { unfold M. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
     rewrite <-p4_eq,<-quad_plus. f_equal. unfold h;lia. }
   assert (U:Z.of_N (M-(2*y+2))=Z.of_N M-(2*Z.of_N y+2)).
   { rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
   assert (X:residue15 (M-(2*y+2)) ka (-2*smallA m j-30)).
   { exists (15*p4 (widthR m)-2*smallB m j). rewrite U,M0. ring_simplify. clear - E K R T h;lia. }
   apply (sparse_ok _ t ka (widthR m) (-580) (-2*smallA m j-30));try assumption;try lia.
   destruct (min_a m j t ltac:(clear - D0 t;lia)) as [w W]. apply (shrink15 _ t ka _ (-2*w) ltac:(lia)).
   replace (-580+p4 t*(-2*w)) with (-2*smallA m j-30) by (rewrite W;ring).
   exact X.
Qed.
End lin3e514_wide.

Module lin3e531_head.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e19_head lin3e22_climb lin3e28_cert lin3e28_head.
Lemma fresh_head y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 -> okW (lowW (a-4) h) -> a+c+7<=M -> 8<=c ->
 head1B 0 (lowW (y+1) h) c=true.
Proof.
 intros H R B M a A O V J. destruct h as [|h];[lia|].
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y+1) (S h)) with (pairOf (((y+1)/4^N.of_nat (S h)) mod 4)::lowW (y+1) h).
 rewrite N.div_small by lia. change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y+1) h). assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y+1).
 { pose proof (Tv_lowW (y+1) h) as D. rewrite R,N.add_0_r,N.mod_small in D by (clear - B;lia). exact D. }
 set (w:=rpf f0 1 v).
 assert (G:NF w).
 { unfold w. rewrite rpf_split. apply NF_app. split;[apply NF_rpu|].
   constructor;[destruct (lastb 1 v);reflexivity|constructor]. }
 pose proof (Tv_rp v 1%nat F ltac:(lia)) as U. fold w in U. rewrite L,T in U.
 change (2*N.of_nat 1+2) with 4 in U.
 assert (W:Tv w=a-4) by (unfold a;lia).
 assert (I:lowW (a-4) (S h)=w).
 { pose proof (lowW_Tv w G) as P. unfold w at 2 in P. rewrite rpf_length,L,W in P. exact P. }
 assert (Q:rndK 0 w=Some (lowW (a-4) (S h),0%nat)) by (rewrite I;reflexivity).
 set (b:=lowW (a-4) (S h)) in *.
 assert (Z:length b=S h) by apply lowW_length.
 assert (Y:forallb nfz b=true).
 { apply forallb_forall. pose proof (NF_lowW (a-4) (S h)) as N. unfold NF in N. rewrite Forall_forall in N. exact N. }
 assert (P:Tv b=a-4) by (rewrite I;exact W).
 destruct (ok_complete _ O) as (l & s & X).
 unfold head1B. change (plo pD) with 1%nat. fold w. rewrite Q.
 destruct b as [|b r];[discriminate|]. rewrite (okS_okb _ _ _ X),Y,P,W,L.
 cbn [length] in Z. replace (length r) with h by (clear - A B E H J M U V W Z a w;lia). fold M.
 rewrite !andb_true_iff,!N.leb_le,N.eqb_eq. change (N.of_nat 0) with 0. repeat split;try apply Nat.eqb_refl;(clear - E H J M U V W a w;lia).
Qed.
End lin3e531_head.

Module lin3e575_pair.
Import Arith List Lia NArith ZArith Bool Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e17_abs ListNotations.
Local Open Scope N_scope.
Lemma improve v :
 valW (v++[pDp])<=valW (v++[pD]) /\ Tv (v++[pDp])=Tv (v++[pD]).
Proof.
 induction v as [|x v [H E]];[split;reflexivity || discriminate|].
 cbn [app valW Tv]. rewrite !app_length,E. split;[apply N.add_le_mono_l;exact H|reflexivity].
Qed.
Lemma improved_ok v :
 okW (v++[pD]) -> okW (v++[pDp]).
Proof.
 induction v as [|x v IH];[intros;split;[exact I|reflexivity]|].
 intros [V W]. split;[apply IH;exact V|].
 destruct x;try exact I;try solve [apply app_eq_nil in W;destruct W as [_ F];discriminate].
 pose proof (proj1 (improve v)). rewrite app_length in W |- *. cbn [length] in W |- *. lia.
Qed.
Lemma count_suffix z h : (2<=h)%nat -> z mod 64=28 ->
 exists v, length v=(h-2)%nat /\
   lowW z h=v++[pC;pA] /\ lowW (z+4) h=v++[pB;pD].
Proof.
 intros H Z0. set (a:=(h-2)%nat).
 exists (lowW (z/16) a). split;[apply lowW_length|].
 replace h with (a+2)%nat by (unfold a;lia).
 rewrite !lowW_app. change (4^N.of_nat 2) with 16.
 rewrite (lowW_mod z 2),(lowW_mod (z+4) 2).
 change (4^N.of_nat 3) with 64. rewrite Z0.
 pose proof (N.div_mod z 64 ltac:(lia)).
 assert (R:(z+4) mod 64=32) by (symmetry;apply (N.mod_unique _ _ (z/64));lia).
 rewrite R. split;[reflexivity|].
 rewrite (lowW_div4 a ((z+4)/16)),(lowW_div4 a (z/16)).
 rewrite !N.Div0.div_div. change (16*4) with 64.
 replace ((z+4)/64) with (z/64) by (apply (N.div_unique _ _ _ 32);lia). reflexivity.
Qed.
End lin3e575_pair.

Module lin3e575_freeze.
Import Individual62 lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e272_suffix lin3e575_pair.
Lemma frozen_test n h y :
 (2<=h)%nat -> (y+1) mod 64=28 -> okW (lowW (y+5) h) ->
 y+5+4*N.of_nat n+7<=4^N.of_nat (S h) ->
 freezeB n h (y+1)=true.
Proof.
 intros H R V B. destruct (count_suffix _ h H R) as (v & L & E & D).
 replace (y+1+4) with (y+5) in D by lia.
 pose proof (Tv_lowW (y+5) h) as T. rewrite D in T,V.
 rewrite (N.mod_small (y+5) (4^N.of_nat (S h))) in T by (clear - B H R;lia).
 pose proof (improved_ok (v++[pB])) as F.
 rewrite <-!app_assoc in F. specialize (F V).
 destruct (ok_complete _ F) as (l & s & G).
 pose proof (proj2 (improve (v++[pB]))) as J. rewrite <-!app_assoc in J.
 unfold freezeB. rewrite E,<-L,firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
 cbn [firstn skipn app]. cbn [app] in G,J. rewrite app_nil_r,(okS_okb _ _ _ G),J.
 rewrite !andb_true_iff,N.leb_le.
 repeat split;try reflexivity;lia.
Qed.
End lin3e575_freeze.

Module lin3e592_credit.
Import lin3e508_dist lin3e510_spans lin3e508_bound lin3e510_credit lin3s7_blk lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4.
Lemma seeded_credit y b t k r c a :
 (6<=b<=t)%nat -> (t<=k)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 okW (lowW y b) -> residue15 y t c ->
 ~ (15|c) -> -p4 b<=c -> 2*c<=p4 b ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y k a ->
 okW (lowW y (k+r-1)).
Proof.
 intros H K T B O X D V W A L U Y. apply credit_ok. intros i I.
 destruct (le_dec i b) as [J0|J0];[exact (proj1 (credit_ok _ _) O i J0)|].
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(b<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le b e ltac:(lia)) as R.
   apply (large_step y i e c);try assumption;try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
 }
 set (e:=Nat.min (S i) k).
 assert (E:(r<=e /\ e<=S i /\ e<=k /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e k _ ltac:(lia) Y).
Qed.
End lin3e592_credit.

Module lin3e772_index.
Import lin3t_round lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e16_turn lin3e35_hcr lin3e35_size lin3e38_sz
 lin3e702_origin lin3e772_res.
Local Open Scope Z_scope.
Definition chargeAt P x := 12*Z.of_nat P+16+4*x.
Definition edgeAt P (e:N) := 16*4^Z.of_nat P+3*Z.of_nat P-Z.of_N e.
Definition budgetAt P (hb:bool) x :=
 chargeAt P x - (if hb then 0 else 16*4^Z.of_nat P).
Lemma bank_offset P hb x : RegSz P -> offset P hb (KR P) x=budgetAt P hb x.
Proof.
 intro R. unfold offset,budgetAt,chargeAt.
 destruct hb;[rewrite D0_R by exact R;ring|].
 pose proof (D0_R _ R). rewrite origin_shift.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in H by lia. lia.
Qed.
Lemma between P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 psi (FO (S P) tE) s-psi (FO (S P) tE) (LpN (S P)+1)=edgeAt P e-chargeAt P x.
Proof.
 intros K S0 B. unfold edgeAt,chargeAt.
 pose proof (bOf_psi _ _ S0) as E. rewrite B in E.
 pose proof (psiO_L1_gen P) as W.
 rewrite (psiO_R P K),uE_zero,(cQ_R P K),(KR_R P K) in E.
 rewrite (proj1 (proj2 (proj2 (proj2 K)))) in W.
 pose proof (pow4_L P) as R. rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
 pose proof (LpN_S P) as LL.
 lia.
Qed.
Lemma bank_comparison P s x e :
 RegSz P -> (s<=2*LpN (S P))%N ->
 Z.of_N (bOf (S P) s)=KR P-4*x+4-Z.of_N e ->
 ((s<=LpN (S P)+1)%N -> edgeAt P e<=chargeAt P x) /\
 ((LpN (S P)+1<=s)%N -> chargeAt P x<=edgeAt P e).
Proof.
 intros R S0 B. pose proof (between _ _ _ _ R S0 B) as E.
 pose proof (LpN_pos (S P)). split;intro Hs.
 - pose proof (psi_mono (FO (S P) tE) (LpN (S P)+1) (LpN (S P)+1-s)
   (or_introl eq_refl) ltac:(change (LpN (S P)+1<=2*LpN (S P))%N;lia) ltac:(lia)) as M.
   replace (LpN (S P)+1-(LpN (S P)+1-s))%N with s in M by lia. lia.
 - pose proof (psi_mono (FO (S P) tE) s (s-(LpN (S P)+1)) (or_introl eq_refl) S0 ltac:(lia)) as M.
   replace (s-(s-(LpN (S P)+1)))%N with (LpN (S P)+1)%N in M by lia. lia.
Qed.
End lin3e772_index.
