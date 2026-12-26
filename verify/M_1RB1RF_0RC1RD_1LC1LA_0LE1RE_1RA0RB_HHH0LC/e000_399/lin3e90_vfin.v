From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma walk_Tp K : walk (stkL K) [Tp] = Some (enc (2 :: rev K)).
Proof. rewrite (walk_stkL K [Tp] eq_refl). cbn [tl0]. rewrite app_nil_r. reflexivity. Qed.
Lemma vround_sound B lo D' c : lo <= 2 -> dround (B ++ [lo; 0]) = Some (D', c) ->
  exists B' lo', D' = B' ++ [lo'; 0] /\ lo' <= 2 /\ roundT (enc (2 :: B)) (tailOf lo) = Some (enc (2 :: B'), tailOf lo', c).
Proof.
  intros Hl H. unfold dround in H. change (B ++ [lo; 0]) with (B ++ [lo] ++ [0]) in H. rewrite app_assoc, dsc_app in H.
  destruct (dsc [] (B ++ [lo])) as [Dv|Kv|] eqn:EV; [| |discriminate].
  - injection H as <- <-. destruct (vturn B lo Dv Hl EV) as (B' & lo' & -> & Hl' & HR).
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
