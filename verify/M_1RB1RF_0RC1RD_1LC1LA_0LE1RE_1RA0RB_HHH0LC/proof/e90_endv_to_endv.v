(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d25_to_s5_absorb e17_to_e54_endl e54_to_e90_res r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e90_vfin.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure
 lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair.
Lemma walk_Tp K : walk (stkL K) [Tp] = Some (enc (2 :: rev K)).
Proof. rewrite (walk_stkL K [Tp] eq_refl). cbn [tl0]. rewrite app_nil_r. reflexivity. Qed.
Lemma vround_sound B lo D' c : lo <= 2 -> dround (B ++ [lo; 0]) = Some (D', c) ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ roundT (enc (2 :: B)) (tailOf lo) = Some (enc (2 :: B'), tailOf lo', c).
Proof.
  intros Hl H. unfold dround in H. change (B ++ [lo; 0]) with (B ++ [lo] ++ [0]) in H. rewrite app_assoc, dsc_app in H.
  destruct (dsc [] (B ++ [lo])) as [Dv|Kv|] eqn:EV; [| |discriminate].
  - injection H as <- <-. destruct (vturn B lo Dv Hl EV) as (B' & lo' & -> & [Hl' _] & HR).
    exists B', lo'. split; [rewrite <- app_assoc; reflexivity|]. split; [exact Hl'|exact HR].
  - cbn [dsc Nat.leb] in H. rewrite dsc_app in EV. destruct (dsc [] B) as [Dt|Kb|] eqn:EB; try discriminate.
    pose proof (sweep_end B Kb EB) as HS. change (enc (2 :: B)) with (Tp :: T1 :: enc B). cbn [roundT]. rewrite HS.
    destruct lo as [|[|[|lo]]]; [| | |lia].
    + cbn in EV. injection EV as <-. injection H as <- <-. exists (rev Kb), 1. split; [cbn [rev]; rewrite <- !app_assoc; reflexivity|]. split; [lia|].
      cbn [tailOf endT]. rewrite walk_Tp. reflexivity.
    + cbn in EV. injection EV as <-. injection H as <- <-. exists (rev Kb), 2. split; [cbn [rev]; rewrite <- !app_assoc; reflexivity|]. split; [lia|].
      cbn [tailOf endT]. rewrite walk_Tp. reflexivity.
    + cbn [dsc Nat.leb] in EV. destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
      cbn in EV. injection EV as <-. injection H as <- <-. exists (rev (1 :: S pp :: K'')), 1. split; [cbn [rev]; rewrite <- !app_assoc; reflexivity|]. split; [lia|].
      change (stkL (0 :: pp :: K'')) with (2 :: S (S pp) :: stkL K''). cbn [tailOf endT Nat.leb Nat.eqb].
      change (3 :: S (S (S pp)) :: stkL K'') with (stkL (1 :: S pp :: K'')). rewrite walk_Tp. reflexivity.
Qed.
Theorem gnormV D0 : Forall (fun x => x <= 1) D0 -> forall m B lo, lo <= 2 -> potD 1 (B ++ [lo; 0]) <= m -> Inv (B ++ [lo; 0]) ->
  (2 * (Z.of_nat m + 1) <= fs (B ++ [lo; 0]%nat))%Z ->
  exists k c B' lo', 1 <= k <= m + 1 /\ c <= 4 * k /\ lo' <= 2 /\ PF (B' ++ [lo'; 0]) /\ Inv (B' ++ [lo'; 0]) /\ length B' = length B /\
    (2 * fs (B' ++ [lo'; 0]%nat) = 2 * fs (B ++ [lo; 0]%nat) - Z.of_nat c)%Z /\
    forall l n r, cfgR l n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> [S0]^^c *> r) -[tm]->+
                  cfgR l (3 * k + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0.
  assert (ST : forall B lo, lo <= 2 -> Inv (B ++ [lo; 0]) -> (2 <= fs (B ++ [lo; 0]%nat))%Z ->
    exists B1 lo1 c1, lo1 <= 2 /\ Inv (B1 ++ [lo1; 0]) /\ (2 * fs (B1 ++ [lo1; 0]%nat) = 2 * fs (B ++ [lo; 0]%nat) - Z.of_nat c1)%Z /\
      length B1 = length B /\ (potD 1 (B1 ++ [lo1; 0]) + 1 <= potD 1 (B ++ [lo; 0]) \/ PF (B1 ++ [lo1; 0])) /\ c1 <= 4 /\
      forall l n r, cfgR l n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> [S0]^^c1 *> r) -[tm]->+
                    cfgR l (3 + n) (enc (2 :: D0 ++ B1)) (tc (tailOf lo1) *> r)).
  { intros B lo Hl HI HF. destruct (round_safe D0 (B ++ [lo; 0]) H0 HI HF) as (D1 & c1 & E1 & E2 & E3 & _ & E4 & E5 & E6).
    rewrite app_assoc in E1. destruct (vround_sound (D0 ++ B) lo _ c1 Hl E1) as (Bv & lo1 & EB & Hl1 & HR).
    destruct (app_split_tail D0 Bv D1 [lo1; 0] EB ltac:(rewrite E4, length_app; cbn [length]; lia)) as (B1 & F1 & F2). subst D1 Bv.
    exists B1, lo1, c1. split; [exact Hl1|]. split; [exact E2|]. split; [exact E3|].
    split; [rewrite !length_app in E4; cbn [length] in E4; lia|]. split; [exact E5|]. split; [exact E6|].
    intros l n r. exact (roundT_sound _ _ _ _ _ l n r HR). }
  induction m as [|m IH]; intros B lo Hl Hm HI HF;
    destruct (ST B lo Hl HI ltac:(lia)) as (B1 & lo1 & c1 & Hl1 & E2 & E3 & E4 & E5 & E6 & HR).
  - destruct E5 as [E5|E5]; [lia|]. exists 1, c1, B1, lo1. repeat split; try assumption; try lia.
  - destruct E5 as [E5|E5].
    + destruct (IH B1 lo1 Hl1 ltac:(lia) E2 ltac:(lia)) as (k & c & B' & lo' & Hk & Hc & Hl' & P1 & P2 & P3 & P4 & R).
      exists (S k), (c1 + c), B', lo'. repeat split; try assumption; try lia.
      intros l n r. rewrite zsplit. eapply progress_trans; [apply HR|].
      replace (3 * S k + n) with (3 * k + (3 + n)) by lia. apply R.
    + exists 1, c1, B1, lo1. repeat split; try assumption; try lia.
Qed.
Theorem finishV Hd B lo m q : hok Hd = true -> lo <= 2 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m -> length B + 1 = 2 * q -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 12 * Z.of_nat q <= 2 * fs (B ++ [lo; 0]%nat))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = 2 * fs (B ++ [lo; 0]%nat) - Z.of_nat c)%Z /\ c <= 4 * (m + 1) + 12 * q /\
    forall l n r, cfgR l n (enc (2 :: Hd ++ B)) (tc (tailOf lo) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH Hl HI Hm HL Hq HF.
  destruct (gnormV Hd (hok_le Hd HH) m B lo Hl Hm HI ltac:(lia)) as (k1 & c1 & B' & lo' & Hk & Hc & Hl' & P1 & P2 & P3 & P4 & R).
  destruct (PF_form _ P1) as (Hd2 & W & EW & L1 & L2). rewrite length_app in L2. cbn [length] in L2.
  assert (Hd2 = []) by (destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [reflexivity|lia|lia]). subst Hd2. cbn [app length] in *.
  assert (LW : length W = q) by lia.
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  destruct (snoc_ex W HWne) as (u & y & EU).
  assert (EB : B' = dg u ++ [phi_ y] /\ lo' = plo y).
  { rewrite EU, dg_snoc in EW. change (B' ++ [lo'; 0]) with (B' ++ [lo'] ++ [0]) in EW. rewrite !app_assoc in EW.
    apply app_inj_tail in EW. destruct EW as [EW _]. change (dg u ++ [phi_ y; plo y]) with (dg u ++ [phi_ y] ++ [plo y]) in EW.
    rewrite app_assoc in EW. apply app_inj_tail in EW. exact EW. }
  destruct EB as [-> ->].
  assert (ED : (dg u ++ [phi_ y]) ++ [plo y; 0] = dg W ++ [0]) by (rewrite EU, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in P4. destruct (fin_dg0 W) as [A _]. fold (fs (dg W ++ [0])) in A.
  destruct (norm_run true tE Hd W) with (l := const s0) (n := 0) (r := const s0) as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _);
    [exact HH|exact HWne|exact HWne|lia|].
  set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *.
  exists Z, (k1 + k), (c1 + ckW W Z). split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R|].
  destruct (norm_run true tE Hd W l (3 * k1 + n) r HH HWne HWne ltac:(lia)) as (R2 & _). cbn [rin tin] in R2.
  fold k in R2. fold Z in R2. replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia.
  replace (enc (2 :: Hd ++ dg u ++ [phi_ y])) with (regV Hd W); [replace (tailOf (plo y)) with (vtail W); [exact R2|]|].
  - rewrite EU. unfold vtail. rewrite last_snoc. reflexivity.
  - rewrite EU. unfold regV, vbody. rewrite removelast_snoc, last_snoc. reflexivity.
Qed.
End lin3e90_vfin.

Module lin3e90_endv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj
 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_endw lin3e90_vfin.
Lemma walk_pushT Dg Kc : walk (map (fun x => 2 + x) Dg ++ stkL Kc) [Tp] = Some (enc (2 :: rev Kc ++ rev Dg)).
Proof.
  replace (map (fun x => 2 + x) Dg ++ stkL Kc) with (stkL (Dg ++ Kc)) by (unfold stkL; rewrite map_app, app_assoc; reflexivity).
  rewrite walk_Tp, rev_app_distr. reflexivity.
Qed.
Ltac wpT Dg Kc := let H := fresh in pose proof (walk_pushT Dg Kc) as H; cbn [map Nat.add app] in H; cbn [app]; rewrite H; clear H.
Lemma Eh_k Hd X Z a : length Z = a + length X -> (Eh Hd Z - 4 ^ Z.of_nat a * Eh Hd X = Ew Z - 4 ^ Z.of_nat a * Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L, !Nat2Z.inj_succ, Nat2Z.inj_add, !Z.pow_succ_r, Z.pow_add_r by lia. ring. Qed.
Lemma dn_t1Db0 K2 : AK (0 :: K2) -> (0 <= fst (st (0%nat :: K2)))%Z -> (1 <= snd (st (0%nat :: K2)))%Z ->
  Inv ((rev K2 ++ [0; 0; 2; 0; 0]) ++ [0; 0]) /\ fs ((rev K2 ++ [0; 0; 2; 0; 0]) ++ [0; 0]%nat) = (64 * fst (st (0%nat :: K2)) + 74)%Z /\
  potD 1 ((rev K2 ++ [0; 0; 2; 0; 0]) ++ [0; 0]) <= potD 1 (rev (0 :: K2)) + 2 * (length K2 + 3).
Proof. intros. digp K2 K2 [0; 0; 2; 0; 0; 0; 0]. Qed.
Theorem endword_t1_Db_g0_law Hd X : hok Hd = true -> (Z.of_nat (length X) <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh Hd Z + Z.of_nat c = 64 * Eh Hd X + 152)%Z /\ c <= 32 * length X + 68 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_t1Db0 K2 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finishV Hd (rev K2 ++ [0; 0; 2; 0; 0]) 0 (5 * length X + 6) (3 + length X) HH ltac:(lia) I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_k Hd X Z 3 A3) as HK; change (4 ^ Z.of_nat 3)%Z with 64%Z in HK; lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : ocontact (enc (2 :: Hd ++ D')) t1 0 ODb = Some (enc (2 :: Hd ++ rev K2 ++ [0; 0; 2; 0; 0]), t11, 4, 0, None)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [ocontact]. rewrite B6. cbn [oend o1 o1z d1z option_map pushK].
    wp [0] (0 :: K2 ++ rev Hd) 2 [T0; T0] [0; 0]. change (0 :: K2 ++ rev Hd) with ((0 :: K2) ++ rev Hd).
    rewrite rev_app_distr, rev_involutive. cbn [rev]. rewrite <- !app_assoc. reflexivity. }
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Lemma dn_t1Db2 b K3 : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  Inv ((rev (S b :: K3) ++ [1; 0; 2; 0; 0]) ++ [0; 0]) /\
  fs ((rev (S b :: K3) ++ [1; 0; 2; 0; 0]) ++ [0; 0]%nat) = (64 * fst (st (0%nat :: b :: K3)) + 10)%Z /\
  potD 1 ((rev (S b :: K3) ++ [1; 0; 2; 0; 0]) ++ [0; 0]) <= potD 1 (rev (0 :: b :: K3)) + 1 + 2 * (length K3 + 4).
Proof. intros. pose proof (hf_spec b). pose proof (hf_spec (S b)). digp K3 (S b :: K3) [1; 0; 2; 0; 0; 0; 0]. Qed.
Theorem endword_t1_Db_g2_law Hd X : hok Hd = true -> (Z.of_nat (length X) + 8 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh Hd Z + Z.of_nat c = 64 * (Eh Hd X - 2) + 152)%Z /\ c <= 32 * length X + 72 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^2 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [cbn in HE; lia|cbn; lia]).
  destruct K2 as [|b K3]; [cbn [length] in B4; lia|]. cbn [length] in B4.
  destruct (dn_t1Db2 b K3 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finishV Hd (rev (S b :: K3) ++ [1; 0; 2; 0; 0]) 0 (5 * length X + 7) (3 + length X) HH ltac:(lia) I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_k Hd X Z 3 A3) as HK; change (4 ^ Z.of_nat 3)%Z with 64%Z in HK; lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : ocontact (enc (2 :: Hd ++ D')) t1 2 ODb = Some (enc (2 :: Hd ++ rev (S b :: K3) ++ [1; 0; 2; 0; 0]), t11, 4, 0, None)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [ocontact]. rewrite B6.
    change (stkL (0 :: (b :: K3) ++ rev Hd)) with (2 :: S (S b) :: stkL (K3 ++ rev Hd)). cbn [oend o1 o1z d1z option_map pushK].
    change (3 :: S (S (S b)) :: stkL (K3 ++ rev Hd)) with (stkL (1 :: S b :: K3 ++ rev Hd)).
    wp [0] (1 :: S b :: K3 ++ rev Hd) 2 [T0; T0] [0; 0]. change (1 :: S b :: K3 ++ rev Hd) with ((1 :: S b :: K3) ++ rev Hd).
    rewrite rev_app_distr, rev_involutive. cbn [rev]. rewrite <- !app_assoc. reflexivity. }
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Lemma dn_VDd23 l K1c e : l <= 1 -> 4 <= e <= 5 -> AK (0 :: l :: K1c) -> (14 <= fst (st (0%nat :: l :: K1c)))%Z -> (1 <= snd (st (0%nat :: l :: K1c)))%Z ->
  Inv ((rev K1c ++ [l + e; 0; 0; 0]) ++ [2; 0]) /\
  fs ((rev K1c ++ [l + e; 0; 0; 0]) ++ [2; 0]%nat) = (16 * fst (st (0%nat :: l :: K1c)) - 32 * Z.of_nat e + 6)%Z /\
  potD 1 ((rev K1c ++ [l + e; 0; 0; 0]) ++ [2; 0]) <= potD 1 (rev (0 :: l :: K1c)) + e + 1.
Proof. intros. pose proof (hf_spec (l + e)). digp K1c K1c [l + e; 0; 0; 0; 2; 0]. Qed.
Lemma endword_V_Dd_g23 Hd X g : hok Hd = true -> X <> [] -> 2 <= g <= 3 -> (Z.of_nat (length X) + 4 * Z.of_nat g + 20 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh Hd Z + Z.of_nat c = 16 * Eh Hd X - 64 * Z.of_nat g - 112)%Z /\ c <= 16 * length X + 4 * g + 44 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^g *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HX Hg HE.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & HS & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (dn_VDd23 l K1c (g + 2) Hl ltac:(lia) B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finishV Hd (rev K1c ++ [l + (g + 2); 0; 0; 0]) 2 (length X + (g + 2) + 1) (2 + length X) HH ltac:(clear;lia) I1 ltac:(clear - B5 I3;lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; (clear - B4;lia)) ltac:(clear - LX;lia) ltac:(clear - B2 HE Hg I2;lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_k Hd X Z 2 A3) as HK; change (4 ^ Z.of_nat 2)%Z with 16%Z in HK; lia|]. split; [lia|].
  intros l0 n r.
  assert (EM : ocontact (enc (2 :: Hd ++ B')) (tailOf lo') g ODd = Some (enc (2 :: Hd ++ rev K1c ++ [l + (g + 2); 0; 0; 0]), t0011, 4, 0, None)).
  { change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [ocontact]. rewrite HS, HO.
    destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; cbn [d11 d011 option_map pushK Nat.add].
    - wpT [0; 0; 0; 4] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wpT [0; 0; 0; 5] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wpT [0; 0; 0; 5] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wpT [0; 0; 0; 6] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l0 (3 + (3 * j + n)) r).
Qed.
Theorem endword_V_Dd_g2_law Hd X : hok Hd = true -> X <> [] -> (Z.of_nat (length X) + 28 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh Hd Z + Z.of_nat c = 16 * (Eh Hd X - 2) - 208)%Z /\ c <= 16 * length X + 52 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^2 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Dd_g23 Hd X 2 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
Theorem endword_V_Dd_g3_law Hd X : hok Hd = true -> X <> [] -> (Z.of_nat (length X) + 32 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh Hd Z + Z.of_nat c = 16 * (Eh Hd X - 3) - 256)%Z /\ c <= 16 * length X + 56 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^3 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Dd_g23 Hd X 3 HH HX ltac:(clear;lia) ltac:(clear - HE;lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
End lin3e90_endv.
