From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e19_can lin3e20_zone lin3e22_climb lin3e28_merge lin3e35_kap lin3e35_hcr lin3e35_wok lin3e35_mwin lin3e37_winc lin3e38_sz lin3e27_geo lin3e38_lvl lin3e38_win lin3e15_ucls lin3e15_cross lin3e39_inst lin3e39_ncfz lin3e40_lvg lin3e40_reg lin3e40_w3 lin3e40_x.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma okGS_A v l s : okGS v = Some (l, s) -> 1 <= s -> okGS (lin3k_phi.pA :: v) = Some (4 * l + 1, s - 1).
Proof. intros H Hs. cbn [okGS]. rewrite H. cbn [okG1]. destruct (N.leb_spec 1 s); [reflexivity|lia]. Qed.
Lemma okGS_C v l s : okGS v = Some (l, s) -> okGS (pC :: v) = Some (4 * l + 1, s + 2 * l).
Proof. intro H. cbn [okGS]. rewrite H. reflexivity. Qed.
Definition tL4 : list ps := [pB; pC; pB; pD; pB].
Definition uL4 (k : nat) : list ps := pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC tL4 k.
Definition txL4 : list ps := [pB; pC; pB; pD; pB; lin3k_phi.pA; pC].
Definition wxL4 (k : nat) : list ps := pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC txL4 k.
Definition w4L4 (k : nat) : list ps := pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC (txL4 ++ [pD]) k.
Section Words4.
Variable k : nat.
Let v := p4 k.
Lemma uvi4 : uL4 k ++ [pB] = pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC (tL4 ++ [pB]) k.
Proof. unfold uL4. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvo4 : uL4 k ++ [pB; pB] = pD :: pD :: pC :: pC :: pD :: lin3k_phi.pA :: rep pC (tL4 ++ [pB; pB]) k.
Proof. unfold uL4. cbn [app]. rewrite rep_app. reflexivity. Qed.
Lemma uvi4_len : length (uL4 k ++ [pB]) = (k + 12)%nat.
Proof. rewrite uvi4. cbn [length tL4 app]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma uvi4_NF : NF (uL4 k ++ [pB]).
Proof. rewrite uvi4. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma uvi4_Tv : 3 * Tv (uL4 k ++ [pB]) = 4096000 * v + 12920.
Proof.
  rewrite uvi4. cbn [tL4 app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pC; pB; pD; pB; pB] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 6) in T.
  replace (S (S (S (S (k + 6))))) with (S (k + 9)) by lia. replace (S (S (S (k + 6)))) with (S (k + 8)) by lia.
  rewrite (pw k 6), (pw k 8), (pw k 9). fold v in T |- *.
  change (p4 9) with 262144 in *. change (p4 8) with 65536 in *. change (p4 7) with 16384 in *. change (p4 6) with 4096 in *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in *. change (p4 2) with 16 in *. change (p4 1) with 4 in *.
  lia.
Qed.
Lemma uvi4_ok : exists l s, okGS (uL4 k ++ [pB]) = Some (l, s) /\ 3 * LpN (k + 11) <= s.
Proof.
  destruct (okGS_repC (tL4 ++ [pB]) 5461 2197 eq_refl k) as (s & E & Hs). rewrite uvi4.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_C _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ E ltac:(lia))))))) as E3.
  eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length tL4 app]. replace (k + 11)%nat with (S (S (S (S (S (k + 6)))))) by lia. rewrite !LpN_S. lia.
Qed.
Lemma uvo4_ok : exists l s, okGS (uL4 k ++ [pB; pB]) = Some (l, s) /\ 3 * LpN (k + 11) <= s.
Proof.
  destruct (okGS_repC (tL4 ++ [pB; pB]) 21845 8809 eq_refl k) as (s & E & Hs). rewrite uvo4.
  pose proof (okGS_D _ _ _ (okGS_D _ _ _ (okGS_C _ _ _ (okGS_C _ _ _ (okGS_D _ _ _ (okGS_A _ _ _ E ltac:(lia))))))) as E3.
  eexists _, _. split; [exact E3|].
  rewrite rep_len. cbn [length tL4 app]. replace (k + 11)%nat with (S (S (S (S (k + 7))))) by lia. rewrite !LpN_S.
  pose proof (LpN_pos (k + 7)). lia.
Qed.
Lemma wx4_len : length (wxL4 k) = (k + 13)%nat.
Proof. unfold wxL4, txL4. cbn [length]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma w44_len : length (w4L4 k) = (k + 13)%nat.
Proof. unfold w4L4, txL4. cbn [length app]. rewrite rep_len. cbn [length]. lia. Qed.
Lemma wx4_NF : NF (wxL4 k). Proof. unfold wxL4. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma w44_NF : NF (w4L4 k). Proof. unfold w4L4. repeat constructor. apply rep_NF; repeat constructor. Qed.
Lemma wx4_Tv : 3 * Tv (wxL4 k) = 16384000 * v + 51740.
Proof.
  unfold wxL4, txL4. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pC; pB; pD; pB; lin3k_phi.pA; pC] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 7) in T.
  replace (S (S (S (S (k + 7))))) with (S (k + 10)) by lia. replace (S (S (S (k + 7)))) with (S (k + 9)) by lia.
  rewrite (pw k 7), (pw k 9), (pw k 10). fold v in T |- *.
  change (p4 10) with 1048576 in *. change (p4 9) with 262144 in *. change (p4 8) with 65536 in *. change (p4 7) with 16384 in *. change (p4 6) with 4096 in *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in *. change (p4 2) with 16 in *. change (p4 1) with 4 in *.
  lia.
Qed.
Lemma w44_Tv : 3 * Tv (w4L4 k) = 65536000 * v + 206960.
Proof.
  unfold w4L4, txL4. cbn [app]. cbn [Tv length tdg]. rewrite rep_len. cbn [length].
  pose proof (rep_Tv pC [pB; pC; pB; pD; pB; lin3k_phi.pA; pC; pD] k) as T. cbn [Tv tdg length] in T. rewrite (pw k 8) in T.
  replace (S (S (S (S (k + 8))))) with (S (k + 11)) by lia. replace (S (S (S (k + 8)))) with (S (k + 10)) by lia.
  rewrite (pw k 8), (pw k 10), (pw k 11). fold v in T |- *.
  change (p4 11) with 4194304 in *. change (p4 10) with 1048576 in *. change (p4 9) with 262144 in *. change (p4 8) with 65536 in *. change (p4 7) with 16384 in *. change (p4 6) with 4096 in *.
  change (p4 5) with 1024 in *. change (p4 4) with 256 in *. change (p4 3) with 64 in *. change (p4 2) with 16 in *. change (p4 1) with 4 in *.
  lia.
Qed.
Lemma wx4_ok : okb (wxL4 k) = true.
Proof.
  destruct (okS_repC txL4 21845 8806 eq_refl k) as (s & E & Hs). unfold wxL4.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_D _ _ _ (okS_C _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia)))))))).
Qed.
Lemma w44_ok : okb (w4L4 k) = true.
Proof.
  destruct (okS_repC (txL4 ++ [pD]) 87381 35249 eq_refl k) as (s & E & Hs). unfold w4L4.
  exact (okS_okb _ _ _ (okS_D _ _ _ (okS_C _ _ _ (okS_C _ _ _ (okS_D _ _ _ (okS_A _ _ _ E ltac:(lia))))))).
Qed.
End Words4.
Section K4w.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P3 := PL ka 2.
Let P4 := PL ka 3.
Let k := (ka - 3)%nat.
Let HR4 : RegSz P4. Proof. exact (regPL ka 3 Hk). Qed.
Let v := p4 k.
Let h := (ka + 9)%nat.
Local Open Scope Z_scope.
Definition c4h : Z := cT ka 2 mod mZ (ka + 9).
Let u_v : 4 ^ Z.of_nat ka = 64 * Z.of_N v.
Proof.
  unfold v. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4. replace (Z.of_nat ka) with (3 + Z.of_nat k) by (unfold k; lia).
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Let v_ge : 1 <= Z.of_N v. Proof. unfold v. pose proof (p4_pos k). lia. Qed.
Lemma P4_u : 3 * Z.of_nat P4 = 2944 * 4 ^ Z.of_nat ka - 520.
Proof. pose proof (P3_u ka Hk) as E. unfold P4. change (PL ka 3) with (Pnx (PL ka 2)). unfold Pnx. lia. Qed.
Lemma P4_ka : (256 * ka + 2088 <= P4)%nat.
Proof. pose proof (P3_ka ka Hk). unfold P4. change (PL ka 3) with (Pnx (PL ka 2)). unfold Pnx. lia. Qed.
Let Hj : (2 * S h <= PbK ka)%nat. Proof. unfold h, PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma pow_m4 t : (ka + 10 <= t)%nat -> exists q, 4 ^ Z.of_nat t = q * mZ h.
Proof.
  intro H. unfold mZ, h. destruct (pow_divide ka Hk 4 (Z.of_nat (S (ka + 9))) (Z.of_nat t) ltac:(lia)) as [q E]. exists q. exact E.
Qed.
Lemma land4 : exists W, AP P4 - (c4h - 3) = Z.of_N (Tv (uL4 k ++ [pB])) + W * mZ h.
Proof.
  destruct (yT_next ka Hk 1) as [t Ey]. unfold yT in Ey. change (PL ka (S (S 1))) with P4 in Ey. change (PL ka (S 1)) with P3 in Ey.
  destruct (c3_form ka h Hk Hj) as [t' Ec]. pose proof (land3_c3z ka Hk) as EL. fold P3 in EL.
  destruct (pow_m4 (S P3) ltac:(pose proof (P3_ka ka Hk); unfold P3; lia)) as [q Eq].
  assert (DM : cT ka 2 = mZ h * (cT ka 2 / mZ h) + c4h).
  { unfold c4h, h. apply Z.div_mod. pose proof (mZ_pos (ka + 9)). lia. }
  pose proof (uvi4_Tv k) as ET. fold v in ET. pose proof (lK_Z ka ltac:(lia)) as ElK. rewrite u_v in ElK.
  assert (ET' : 3 * Z.of_N (Tv (uL4 k ++ [pB])) = 4096000 * Z.of_N v + 12920) by lia.
  exists (- 10 * t' + cT ka 2 / mZ h + q * (20 + t)).
  rewrite Eq in Ey, EL. rewrite Ec in Ey.
  revert Ey EL DM ET' ElK.
  generalize (cT ka 2 / mZ h). generalize (mZ h).
  generalize (AP P4), (AP P3), (cT ka 2), (c3z ka), c4h, (Z.of_N (Tv (uL4 k ++ [pB]))), (Z.of_N (lK ka)), (Z.of_N v).
  clear. intros A4 A3 c2 c3 c T l vv mm d Ey EL DM ET' ElK.
  replace (T + (- 10 * t' + d + q * (20 + t)) * mm) with (T - 10 * (mm * t') + mm * d + 20 * (q * mm) + q * mm * t) by ring.
  revert Ey EL DM. generalize (q * mm * t), (q * mm), (mm * d), (mm * t'). intros f e b a Ey EL DM. lia.
Qed.
Lemma c4h_m4 : c4h mod 4 = 3.
Proof. unfold c4h. rewrite mod_mZ_4. exact (cT_mod4 ka Hk 2). Qed.
Theorem wokG4_K : WokG (AP P4) ucb3 P4 h c4h = true.
Proof.
  pose proof P4_ka as HP4. pose proof P4_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv.
  assert (Ek : h = (k + 12)%nat) by (unfold h, k; lia).
  destruct (uvi4_ok k) as (l1 & s1 & E1 & Hs1). destruct (uvo4_ok k) as (l2 & s2 & E2 & Hs2).
  assert (H3L : (3 * LpN (k + 11) + 1 = 16777216 * v)%N).
  { rewrite <- pow4_Lp. rewrite (pw k 11). change (p4 11) with 4194304%N. fold v. lia. }
  apply (WokG_word ucb3 P4 h c4h (uL4 k) l1 s1 l2 s2); cbn [ucb3 uvi uvo ub map unfz]; try lia.
  - exact c4h_m4.
  - rewrite c4h_m4. change (uD ucb3) with 0.
    destruct land4 as [W EW]. pose proof (Tv_ub (uL4 k ++ [pB])) as HU. rewrite uvi4_len, <- Ek in HU.
    replace (AP P4 + 0 - (c4h - 3)) with (Z.of_N (Tv (uL4 k ++ [pB])) + W * mZ h) by (revert EW; generalize (W * mZ h), (AP P4), c4h, (Z.of_N (Tv (uL4 k ++ [pB]))); clear; intros; lia).
    rewrite Z_mod_plus_full, Z.mod_small; [apply N2Z.id|].
    assert (HU' : Z.of_N (Tv (uL4 k ++ [pB])) + 4 <= Z.of_N (p4 (S h))) by lia.
    rewrite N2Z.inj_pow, nat_N_Z in HU'. change (Z.of_N 4) with 4 in HU'. unfold mZ. lia.
  - apply uvi4_NF.
  - rewrite uvi4_len. lia.
  - exact E1.
  - exact E2.
Qed.
Theorem mwin4_K : mwin false P4 h h (Z.to_N ((12 * Z.of_nat P4 + 16 + 4 * c4h) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof.
  pose proof P4_ka as HP4. pose proof P4_u as EP. pose proof u_v as Eu. pose proof v_ge as Hv.
  assert (Ek : h = S (k + 11)) by (unfold h, k; lia).
  pose proof (wx4_Tv k) as ETx. pose proof (w44_Tv k) as ET4. pose proof (uvi4_Tv k) as ETu. fold v in ETx, ET4, ETu.
  assert (EMn : p4 (S (S h)) = (268435456 * v)%N).
  { rewrite Ek, (pw3 k 11). change (p4 11) with 4194304%N. fold v. lia. }
  assert (Ejw : p4 h = (16777216 * v)%N).
  { rewrite Ek, (pw k 11). change (p4 11) with 4194304%N. fold v. lia. }
  assert (EMz : 4 ^ Z.of_nat (S (S h)) = 268435456 * Z.of_N v).
  { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow, nat_N_Z in EMn. change (Z.of_N 4) with 4 in EMn. lia. }
  set (xm := Tv (wxL4 k)) in *.
  assert (Hxm : (3 * xm = 16384000 * v + 51740)%N) by exact ETx.
  assert (Edm : (12 * Z.of_nat P4 + 16 + 4 * c4h) mod 4 ^ Z.of_nat (S (S h)) = 268435456 * Z.of_N v - Z.of_N xm).
  { destruct land4 as [W EW]. rewrite (AP_R P4 HR4) in EW. pose proof (pow4_L P4) as EL4.
    destruct (pow_m4 (S P4) ltac:(unfold P4 in *; lia)) as [q Eq]. rewrite Eq in EL4.
    assert (Em : 4 * mZ h = 268435456 * Z.of_N v).
    { rewrite <- EMz. unfold mZ. rewrite (Nat2Z.inj_succ (S h)), Z.pow_succ_r by lia. reflexivity. }
    rewrite EMz.
    assert (E : 12 * Z.of_nat P4 + 16 + 4 * c4h = 268435456 * Z.of_N v - Z.of_N xm + (2 * q - W - 1) * (268435456 * Z.of_N v)).
    { assert (Hx : 3 * Z.of_N xm = 16384000 * Z.of_N v + 51740) by lia.
      assert (Hu : 3 * Z.of_N (Tv (uL4 k ++ [pB])) = 4096000 * Z.of_N v + 12920) by lia.
      revert EW EL4 Em Hx Hu. generalize (mZ h), (Z.of_N (LpN P4)), (Z.of_N xm), (Z.of_N (Tv (uL4 k ++ [pB]))), c4h, (Z.of_nat P4), (Z.of_N v).
      clear. intros mm L x T c P vv EW EL4 Em Hx Hu.
      replace ((2 * q - W - 1) * (268435456 * vv)) with (2 * (q * (268435456 * vv)) - W * (268435456 * vv) - 268435456 * vv) by ring.
      rewrite <- Em. replace (q * (4 * mm)) with (4 * (q * mm)) by ring. replace (W * (4 * mm)) with (4 * (W * mm)) by ring.
      revert EW EL4. generalize (q * mm), (W * mm). intros e w EW EL4. lia. }
    rewrite E, Z_mod_plus_full. apply Z.mod_small. lia. }
  rewrite Edm.
  assert (Edn : Z.to_N (268435456 * Z.of_N v - Z.of_N xm) = (268435456 * v - xm)%N) by lia.
  rewrite Edn.
  assert (HPv : Z.of_nat P4 <= 62806 * Z.of_N v) by lia.
  assert (G4 : (4 * N.of_nat (2 * P4 + 1) + 7 <= p4 h)%N) by (rewrite Ejw; lia).
  assert (Gd4 : ((268435456 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (wxL4 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(lia)) as DM. rewrite Hm4 in DM.
    replace (268435456 * v - xm)%N with ((67108864 * v - xm / 4) * 4)%N by (clear - DM Hxm Hv; lia). apply N.Div0.mod_mul. }
  assert (Gd0 : (268435456 * v - xm)%N <> 0%N) by (clear - Hxm Hv; lia).
  assert (Gx : ((p4 (S (S h)) - (268435456 * v - xm)) mod p4 (S (S h)) = xm)%N).
  { rewrite EMn. replace (268435456 * v - (268435456 * v - xm))%N with xm by (clear - Hxm Hv; lia). apply N.mod_small. clear - Hxm Hv. lia. }
  assert (Gl : length (wxL4 k) = S h) by (rewrite wx4_len; unfold h, k; clear - Hk; lia).
  assert (Gs : (xm + 4 * N.of_nat (S P4) + 7 <= p4 (S (S h)))%N) by (rewrite EMn; clear - Hxm HPv Hv; lia).
  assert (Glt : (xm < p4 h)%N) by (rewrite Ejw; clear - Hxm Hv; lia).
  assert (G44 : (4 * xm = Tv (w4L4 k))%N) by (clear - Hxm ET4; lia).
  assert (Gl4 : length (w4L4 k) = (h + 1)%nat) by (rewrite w44_len; unfold h, k; clear - Hk; lia).
  exact (mwinF_word P4 h h _ (wxL4 k) (w4L4 k) ltac:(unfold h; clear; lia) ltac:(clear; lia) ltac:(unfold h; clear - HP4; lia) G4 Gd4 Gd0 Gx (wx4_NF k) Gl (wx4_ok k) Gs Glt G44
           (w44_NF k) Gl4 (w44_ok k)).
Qed.
End K4w.
Local Open Scope Z_scope.
Lemma lamT_ge : forall i, 2 <= lamT i.
Proof. induction i as [|i IH]; [unfold lamT, lam2; lia|]. change (lamT (S i)) with (lamNext (lamT i)). apply lamNext_ge. exact IH. Qed.
Definition D04K (ka : nat) : Z := 12 * Z.of_nat (PL ka 3) + 16.
Definition M4K (ka : nat) : Z := (4 ^ Z.of_nat (PL ka 3) - (12 * Z.of_nat (PL ka 3) + 16)) / 4.
Definition lo4K (ka : nat) : Z := Z.of_N (RloG ucb3 (PL ka 3)).
Theorem lvg4_K ka : (3 <= ka)%nat ->
  LvG ucb3 (PL ka 3) (ka + 9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka) false (ka + 9) (D04K ka).
Proof.
  intro Hk. destruct (clsX_D ucb3 (or_introl eq_refl)) as [HC HD].
  exact (lvg_PL ucb3 ka 3 (ka + 9) (c4h ka) (lamT 2) (kapT ka 2) false (ka + 9) Hk (lamT_ge 2) HC HD (wokG4_K ka Hk) (mwin4_K ka Hk)).
Qed.
