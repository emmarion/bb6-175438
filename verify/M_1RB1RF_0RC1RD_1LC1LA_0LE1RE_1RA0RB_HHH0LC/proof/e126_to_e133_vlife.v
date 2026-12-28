(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c1_to_s8_bor c2_to_c9_glue d18_to_d26_hand e17_to_e54_endl e50_to_e87_run e51_to_e107_sweep e54_to_e90_res
 m3_to_s6_dd r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e126_dv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_pair
 lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3zg_core.
Definition Dv : list sym := [S1;S1;S1;S0;S1;S1;S1;S1;S1;S1].
Lemma c_k12dv : forall l r, l {{B}}> [S1; S1;S1;S1;S0;S1;S1;S1;S1;S1;S1; S0;S0;S0;S0] *> r -[tm]->*
                            l {{C}}> [S1;S0; S0;S0;S0;S1;S1;S1; S1;S1;S1; S1;S1;S1; S1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma k12dv_contact l K r : CBr l K [] ([S1] *> Dv *> [S0]^^4 *> r) -[tm]->* CHr l K [Tp; Tp; T1; T0; T0] ([S1] *> r).
Proof. unfold CBr, CHr, Dv. cbn [ls rs rc lpow Str_app app]. exact (c_k12dv (ls l K) r). Qed.
Definition mdv (q : nat) : nat := 2 * (2 * q + 1) * (q + 1) + 2 * (2 * q + 3).
Definition aftV (K : list nat) : list nat := match K with [] => [] | b :: K3 => rev (S b :: K3) ++ [1; 2; 0; 0] end.
Lemma down_V : Down 1 aftV 4 1 18 mdv.
Proof.
  intros [|b K] P NE LK; [congruence|]. intros (_ & HB & HA) H1 H2 HP. cbn [st aftV length] in *. pose proof (hf_spec b). pose proof (hf_spec (S b)).
  grows K (S b :: K) [1; 2; 0; 0] HA HP (2 * P + 1) (P + 1). unfold mdv. lia.
Qed.
Lemma touch_V N : Touches t1 t1 aftV (fun r => [S0]^^2 *> Dv *> [S0]^^(4 + N) *> r) (fun r => r) N.
Proof.
  intros D [|b K] l n r NE HS; [congruence|]. rewrite zsplit. apply (touch_walk _ _ _ _ _ _ HS).
  change (tc t1 *> [S0]^^2 *> Dv *> [S0]^^4 *> [S0]^^N *> r) with ([S1;S0;S0] *> Dv *> [S0]^^4 *> [S0]^^N *> r).
  eapply evstep_trans; [apply st_merge1|].
  eapply evstep_trans; [apply k12dv_contact|].
  pose proof (walk_turn (1 :: S b :: K) 2 [T0; T0] [0; 0] eq_refl) as HW. cbn [repeat app] in HW.
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l (3 + n)) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  cbn [rev aftV]. rewrite <- !app_assoc. apply evstep_refl.
Qed.
Theorem endword_t1_Dv_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mdv (length X)) + 1) + 12 * Z.of_nat (length X) + 24 <= 32 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [] Z + Z.of_nat c = -8 * (Eh [h] X - 2) + 8 + 32 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mdv (length X) + 1) + 12 * length X + 28 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc t1 *> r).
Proof. word_hd h X t1 t1 down_V touch_V. Qed.
Theorem endword_t1_Dv_g2_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mdv (length X)) + 1) + 32 * Z.of_nat (length X) + 20 <= 32 * 4 ^ Z.of_nat (length X))%Z ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [h'] Z + Z.of_nat c = -8 * (Eh [] X - 2) + 8 + 16 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mdv (length X) + 1) + 32 * length X + 44 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h'] Z) (tc t1 *> r).
Proof. word_nil X t1 t1 down_V touch_V. Qed.
Lemma potD_dgE X : forall pos E, E <> [] -> Nat.even (length E) = true ->
  potD pos (dg X ++ E) <= 2 * length X * (pos + 2 * length X) + potD (pos + 2 * length X) E.
Proof.
  induction X as [|x v IH]; intros pos E HE HV.
  - cbn [dg app length]. replace (pos + 2 * 0) with pos by lia. lia.
  - cbn [dg]. destruct (pdig_ab x) as (a & b & -> & Ha & Hb). cbn [app].
    assert (HR : dg v ++ E <> []) by (intro E0; apply app_eq_nil in E0; tauto).
    assert (HL : Nat.even (length (dg v ++ E)) = true) by (rewrite length_app, dg_len, Nat.add_comm, Nat.even_add_mul_2; exact HV).
    rewrite potD_cons by discriminate. rewrite (potD_cons _ b _ HR). cbn [length]. rewrite evS, HL. cbn [negb].
    specialize (IH (S (S pos)) E HE HV).
    replace (pos + 2 * S (length v)) with (S (S pos) + 2 * length v) by lia.
    replace (a - 1) with 0 by lia. assert (b - 1 <= 1) by lia. nia.
Qed.
Definition mde (q : nat) : nat := 2 * q * (2 * q + 2) + 4 * (2 * q + 3).
Lemma dv_cells Hd X g l n r : g <= 3 ->
  cfgR l n (regP Hd X) (tc tE *> [S0]^^g *> Dv *> r) = cfgR l n (enc (2 :: (Hd ++ dg X ++ [0]) ++ [g; 1; 0])) (tc tE *> r).
Proof.
  intro Hg. unfold regP. change (2 :: (Hd ++ dg X ++ [0]) ++ [g; 1; 0]) with (((2 :: Hd) ++ dg X ++ [0]) ++ [g; 1; 0]).
  rewrite (enc_app _ [g; 1; 0]). unfold cfgR, CHr. rewrite rs_app. do 3 f_equal.
  destruct g as [|[|[|[|g]]]]; [reflexivity|reflexivity|reflexivity|reflexivity|lia].
Qed.
Lemma dn_tEdv A g : g <= 3 -> Inv A -> (1 <= fst (fin A))%Z -> (0 <= snd (fin A))%Z ->
  Inv (A ++ [g; 1; 0]) /\ fs (A ++ [g; 1; 0]) = (4 * Z.of_nat g + 8 * snd (fin A))%Z.
Proof.
  intros Hg HI HF HF2. unfold Inv, fs, fin in *. rewrite stD_app. destruct (stD (0, 0)%Z A) as [s t] eqn:ES. cbn [fst snd] in *. split.
  - apply AD_app. split; [exact HI|]. rewrite ES. cbn [AD]. unfold step. pose proof (hf_spec g). change (hf 1) with 0%Z. change (hf 0) with 0%Z.
    cbn [fst snd]. repeat split; lia.
  - cbn [stD]. unfold step. cbn [fst snd]. lia.
Qed.
Theorem endword_tE_Dv_law_hd g h X : g <= 3 -> h <= 1 -> (2 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mde (length X)) + 1) + 12 * Z.of_nat (length X) + 40 <= 32 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [] Z + Z.of_nat c = -8 * (Eh [h] X - Z.of_nat g) - 16 + 32 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mde (length X) + 1) + 12 * length X + 24 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^g *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> r).
Proof.
  intros Hg Hh HE HS. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_tEdv ([h] ++ dg X ++ [0]) g Hg S1 ltac:(h01 h; lia) ltac:(h01 h; lia)) as [I1 I2].
  assert (Hm : potD 1 (([h] ++ dg X ++ [0]) ++ [g; 1; 0]) <= mde (length X)).
  { rewrite <- !app_assoc. cbn [app]. rewrite potD_cons by (intro E; apply app_eq_nil in E; destruct E; discriminate).
    replace (length (dg X ++ [0; g; 1; 0])) with (2 * (length X + 2)) by (rewrite length_app, dg_len; cbn [length]; lia).
    replace (Nat.even (2 * (length X + 2))) with true by (symmetry; rewrite Nat.even_mul; reflexivity).
    pose proof (potD_dgE X 2 [0; g; 1; 0] ltac:(discriminate) eq_refl) as H. cbn [potD length Nat.even Nat.sub] in H. unfold mde.
    replace (h - 1) with 0 by lia. assert (g - 1 <= 2) by lia. clear - H H0 HE HU Hg S2 S3 S4;nia. }
  destruct (finish tE [] (([h] ++ dg X ++ [0]) ++ [g; 1; 0]) (mde (length X)) (2 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite !length_app, dg_len; cbn [length]; (clear;lia)) ltac:(clear;lia) ltac:(h01 h; (clear - HS I2 S4;lia))) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. rewrite (dv_cells [h] X g l n _ Hg). apply R.
Qed.
Theorem endword_tE_Dv_law_nil g X : g <= 3 -> 1 <= length X -> (2 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mde (length X)) + 1) + 32 * Z.of_nat (length X) + 56 <= 32 * 4 ^ Z.of_nat (length X))%Z ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [h'] Z + Z.of_nat c = -8 * (Eh [] X - Z.of_nat g) - 16 + 16 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mde (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^g *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> r).
Proof.
  intros Hg LX HE HS. pose proof (Inv_dg0 X ltac:(lia)) as S1. destruct (fin_dg0 X) as [S3 S4].
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_tEdv (dg X ++ [0]) g Hg S1 ltac:(lia) ltac:(lia)) as [I1 I2].
  assert (Hm : potD 1 ((dg X ++ [0]) ++ [g; 1; 0]) <= mde (length X)).
  { rewrite <- !app_assoc. cbn [app].
    pose proof (potD_dgE X 1 [0; g; 1; 0] ltac:(discriminate) eq_refl) as H. cbn [potD length Nat.even Nat.sub] in H. unfold mde.
    assert (g - 1 <= 2) by lia. clear - H H0 HE HU Hg LX S3 S4;nia. }
  destruct (finish2c tE ((dg X ++ [0]) ++ [g; 1; 0]) (mde (length X)) (1 + length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite !length_app, dg_len; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (h' & Z & k & c & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, k, c. split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h'; lia|]. split; [lia|].
  intros l n r. rewrite (dv_cells [] X g l n _ Hg). apply R.
Qed.
End lin3e126_dv.

Module lin3e133_vlife.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3c1_entry lin3r6_desc lin3c2_coll lin3e51_blife
 lin3e51_wake lin3e51_vb lin3e90_dig lin3s3_vdesc lin3s5_vdesc lin3e52_odd lin3e52_even lin3e54_wake0 lin3e107_frzv lin3e126_dv.
Definition cV (q : nat) : nat := match roundT (XV q (2 * Lp q - 1)) (TV q (2 * Lp q - 1)) with Some (_, _, c) => c | None => 0 end.
Lemma cV_eq q : 1 <= q -> roundT (XV q (2 * Lp q - 1)) (TV q (2 * Lp q - 1)) = Some (XV q (2 * Lp q - 2), TV q (2 * Lp q - 2), cV q).
Proof.
  intro Hq. pose proof (Lp_pos q) as HL. destruct (conjVO q (2 * Lp q - 1) Hq ltac:(lia)) as [c Hc].
  replace (2 * Lp q - 1 - 1) with (2 * Lp q - 2) in Hc by lia. unfold cV, XV, TV. rewrite Hc. reflexivity.
Qed.
Definition bV (q : nat) : nat := usedF (FVO (S q)) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) + usedEnd (FVO (S q)) + cV q.
Fixpoint DV (q : nat) : nat := match q with O => 0 | S q' => match q' with O => 36 | S _ => bV q' + DV q' end end.
Fixpoint dstkV (q : nat) : list nat := match q with O => [] | S q' => match q' with O => [] | S _ => dstkV q' ++ [2; gtok (S q')] end end.
Definition NV (p : nat) : nat := cV p + DV p.
Lemma DV_S q : 1 <= q -> DV (S q) = bV q + DV q.
Proof. destruct q; [lia|reflexivity]. Qed.
Lemma dstkV_S q : 1 <= q -> dstkV (S q) = dstkV q ++ [2; gtok (S q)].
Proof. destruct q; [lia|reflexivity]. Qed.
Theorem Vdesc q : 1 <= q -> forall l0 g r,
  cfgR l0 2 (XV q (2 * Lp q - 2)) (tc (TV q (2 * Lp q - 2)) *> [S0]^^(DV q + g) *> r) -[tm]->* lin3w_wipe.CHr l0 (dstkV q) WdV ([S0]^^g *> r).
Proof.
  induction q as [|q IH]; intros Hq l0 g r; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0].
  - change (DV 1) with 36. rewrite zeros_add.
    pose proof XVfin_eq as EX. pose proof TVfin_eq as ET. unfold vfin in EX, ET. rewrite EX, ET.
    exact (deathV l0 ([S0]^^g *> r)).
  - assert (Hq1 : 1 <= q) by lia. pose proof (Lp_pos (S q)) as HL.
    rewrite (DV_S q Hq1), (dstkV_S q Hq1).
    pose proof (fstepV q (2 * Lp (S q) - 2) 2 (bV q + DV q + g) l0 r _ _ (cV q) Hq1 ltac:(lia) (cV_eq q Hq1) ltac:(unfold bV; lia)) as R1.
    eapply evstep_trans; [exact R1|].
    replace (bV q + DV q + g - (usedF (FVO (S q)) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) + usedEnd (FVO (S q)) + cV q)) with (DV q + g) by (unfold bV; lia).
    eapply evstep_trans; [exact (IH Hq1 _ g r)|].
    unfold lin3w_wipe.CHr. rewrite lin3d26_debris.ls_app'.
    replace (6 + 3 * (2 * Lp (S q) - 2) + 2) with (gtok (S q)) by (unfold gtok; lia).
    apply evstep_refl.
Qed.
Lemma fzV_split p : 1 <= p -> exists Y,
  fzVw (S p) = T1 :: Y /\ Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\ vtail (blk (S p) (Lp (S p) - 1)) = TV p (2 * Lp p - 1).
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5.
  assert (EB : blk (S p) (Lp (S p) - 1) = pA :: blk p (Lp p - 2)).
  { cbn [Lp]. replace (4 * Lp p + 1 - 1) with (4 * Lp p) by lia.
    rewrite (blkS_A p) by lia. f_equal. f_equal. lia. }
  destruct (blk_split p (Lp p - 2) Hp) as (w & x & Hw).
  exists (T0 :: enc (dg w ++ [phi_ x])).
  unfold fzVw, XV, TV, phiVO, phiVO_hw. cbn [fst snd].
  replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia.
  cbn [fst snd]. rewrite EB, Hw.
  replace (pA :: w ++ [x]) with ((pA :: w) ++ [x]) by reflexivity.
  rewrite removelast_snoc, last_snoc.
  split; [|split].
  - cbn [dg pdig app enc dt repeat]. reflexivity.
  - unfold vbody. rewrite removelast_snoc, last_snoc. reflexivity.
  - unfold vtail. rewrite !last_snoc. reflexivity.
Qed.
Fixpoint wtlV (q : nat) : list rt :=
  match q with
  | O => []
  | S q' => match q' with O => repeat Tp 30 ++ [T0; T0] ++ repeat Tp 5 ++ [T1; T1; T0]
                        | S _ => repeat Tp (6 * Lp (S q') - 1) ++ T1 :: T0 :: wtlV q' end
  end.
Lemma wtlV_S q : 1 <= q -> wtlV (S q) = repeat Tp (6 * Lp (S q) - 1) ++ T1 :: T0 :: wtlV q.
Proof. destruct q; [lia|reflexivity]. Qed.
Lemma walk_dstkV q : 1 <= q -> walk (dstkV q) WdV = Some (Tp :: wtlV q).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0]; [reflexivity|].
  assert (Hq1 : 1 <= q) by lia.
  rewrite (dstkV_S q Hq1), walk_app, (IH Hq1), (wtlV_S q Hq1). pose proof (Lp_pos (S q)) as HL.
  assert (G2 : 2 <= gtok (S q)) by (unfold gtok; lia).
  cbn [walk nz andb]. replace (2 <=? gtok (S q)) with true by (symmetry; apply Nat.leb_le; exact G2).
  cbn [Nat.leb andb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz].
  replace (gtok (S q) - 2) with (S (6 * Lp (S q) - 1)) by (unfold gtok; lia). reflexivity.
Qed.
Lemma rs_wtlV q r : 1 <= q -> rs (wtlV q) r = [S0]^^(6 * Lp q) *> trainR (dts q) (Dv *> r).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0]; [reflexivity|].
  assert (Hq1 : 1 <= q) by lia.
  rewrite (wtlV_S q Hq1). cbn [dts trainR]. rewrite rs_repP. cbn [rs rc]. rewrite (IH Hq1). pose proof (Lp_pos (S q)) as HL.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp q) *> trainR (dts q) (Dv *> r))
    with (S0 >> mk6 *> [S0]^^(6 * Lp q) *> trainR (dts q) (Dv *> r)).
  rewrite zeros_S. replace (S (6 * Lp (S q) - 1)) with (6 * Lp (S q)) by lia. reflexivity.
Qed.
Definition clV (q s : nat) : nat := rl (XV q s) + tlen (TV q s).
Lemma level_costV q : 1 <= q -> bV q + clV (S q) (2 * Lp (S q) - 2) = 6 * Lp (S q) + 6 + clV q (2 * Lp q - 2).
Proof.
  intro Hq. pose proof (Lp_pos (S q)) as HL.
  assert (HF : famOK (FVO (S q))) by (cbn; lia).
  pose proof (usedF_eq (FVO (S q)) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd] in U.
  destruct (phiF_end (FVO (S q)) HF) as [c0 Hc0].
  pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd (FVO (S q))) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2. cbn [phiF] in C2.
  destruct (vshed_out_split q Hq) as (Y & HY1 & HY2 & HY3).
  rewrite HY1, HY3 in C2.
  pose proof (roundT_cells _ _ _ _ _ (cV_eq q Hq)) as C1. rewrite <- HY2 in C1.
  cbn [rl rtl] in C1, C2.
  unfold bV, clV, XV, TV in *. rewrite <- UE. lia.
Qed.
Lemma DV_closed q : 1 <= q -> DV q + clV q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 5.
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0]; [reflexivity|].
  assert (Hq1 : 1 <= q) by lia. specialize (IH Hq1). pose proof (level_costV q Hq1) as LC.
  rewrite (DV_S q Hq1). cbn [Lp]. cbn [Lp] in LC. lia.
Qed.
Theorem NV_closed p : 1 <= p -> NV p + clV p (2 * Lp p - 1) = 8 * Lp p + 4 * p + 8.
Proof.
  intro Hp. pose proof (DV_closed p Hp) as D. pose proof (roundT_cells _ _ _ _ _ (cV_eq p Hp)) as C1.
  unfold NV, clV in *. lia.
Qed.
Section VL.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Definition vTl : tailT := TV p (2 * Lp p - 1).
Lemma VlifeC L0 g r :
  CBr (base L0 2) [3] Y (tc vTl *> [S0]^^(NV p + g) *> r) -[tm]->* CHr L0 (dstkV p) WdV ([S0]^^g *> r).
Proof.
  pose proof (cV_eq p Hp) as Hc. rewrite <- EY in Hc.
  unfold NV. rewrite <- Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base L0 2) Y _ _ _ _ ([S0]^^(DV p + g) *> r) Hc)|].
  exact (Vdesc p Hp L0 g r).
Qed.
Definition fzW (r : side) : side := [S1]^^7 *> rs (T1 :: Y) (tc vTl *> r).
Definition fbehindV (g : nat) (r : side) : side := trainR (dts p) (Dv *> [S0]^^g *> r).
Lemma Vlife_tok t L K g r : 2 <= t ->
  CBr (base (ls L (t :: K)) 2) [3] Y (tc vTl *> [S0]^^(NV p + g) *> r) -[tm]->* CHr L (dstkV p ++ t :: K) WdV ([S0]^^g *> r).
Proof.
  intro Ht. eapply evstep_trans; [apply VlifeC|]. unfold CHr. rewrite lin3d26_debris.ls_app'. apply evstep_refl.
Qed.
Lemma sPO_WdV : sPO WdV.
Proof. eexists. right. reflexivity. Qed.
Lemma life_walkV D l m g r : D <> [] ->
  CBr (base l m) (stk D) [] ([S0] *> fzW ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [1]))) ([S0]^^(6 * Lp p) *> fbehindV g r).
Proof.
  intro HD. unfold fzW.
  eapply evstep_trans; [apply contact7|].
  eapply evstep_trans; [apply (Vlife_tok 3); lia|].
  assert (HW : walk (dstkV p ++ 3 :: stk D) WdV = Some (enc (inc_head (D ++ [1])) ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp). change (3 :: stk D) with ((1 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW sPO_WdV)|].
  unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
Lemma life_walk0V D l m g r : D <> [] ->
  CBr (base l m) (stk D) [] (fzW ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) ([S0]^^(6 * Lp p) *> fbehindV g r).
Proof.
  intro HD. unfold fzW.
  eapply evstep_trans; [apply contact7z|].
  eapply evstep_trans; [apply (Vlife_tok 2); lia|].
  assert (HW : walk (dstkV p ++ 2 :: stk D) WdV = Some (enc (inc_head (D ++ [0])) ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp). change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW sPO_WdV)|].
  unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
End VL.
Lemma fzV_fzW p : 1 <= p -> exists Y, Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\ forall r, lin3e52_even.fzV (S p) r = fzW p Y r.
Proof.
  intro Hp. destruct (fzV_split p Hp) as (Y & E1 & E2 & E3). exists Y. split; [exact E2|].
  intro r. unfold lin3e52_even.fzV, fzW, vTl. rewrite E1, E3. reflexivity.
Qed.
Definition cV2 (q : nat) : nat := match roundT (XV q (2 * Lp q - 2)) (TV q (2 * Lp q - 2)) with Some (_, _, c) => c | None => 0 end.
Lemma cV2_eq q : 1 <= q -> roundT (XV q (2 * Lp q - 2)) (TV q (2 * Lp q - 2)) = Some (XV q (2 * Lp q - 3), TV q (2 * Lp q - 3), cV2 q).
Proof.
  intro Hq. pose proof (Lp_ge5 q Hq) as HL. destruct (conjVO q (2 * Lp q - 2) Hq ltac:(lia)) as [c Hc].
  replace (2 * Lp q - 2 - 1) with (2 * Lp q - 3) in Hc by lia. unfold cV2, XV, TV. rewrite Hc. reflexivity.
Qed.
Definition bV2 (q : nat) : nat := usedF (FVO (S q)) (2 * Lp (S q) - 3) (2 * Lp (S q) - 3) + usedEnd (FVO (S q)) + cV q.
Definition NV2 (p : nat) : nat := cV2 p + bV2 (p - 1) + DV (p - 1).
Definition vT2 (p : nat) : tailT := TV p (2 * Lp p - 2).
Lemma VlifeC2 p Y : 2 <= p -> Tp :: T1 :: Y = XV p (2 * Lp p - 2) -> forall L0 g r,
  CBr (base L0 2) [3] Y (tc (vT2 p) *> [S0]^^(NV2 p + g) *> r) -[tm]->* CHr L0 (dstkV (p - 1) ++ [2; 6 * Lp p - 1]) WdV ([S0]^^g *> r).
Proof.
  intros Hp EY L0 g r. destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia.
  replace (S q - 1) with q by lia. unfold NV2, vT2. replace (S q - 1) with q by lia.
  pose proof (Lp_ge5 (S q) ltac:(lia)) as HL.
  pose proof (cV2_eq (S q) ltac:(lia)) as Hc. rewrite <- EY in Hc.
  rewrite <- !Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base L0 2) Y _ _ _ _ ([S0]^^(bV2 q + (DV q + g)) *> r) Hc)|].
  pose proof (fstepV q (2 * Lp (S q) - 3) 2 (bV2 q + (DV q + g)) L0 r _ _ (cV q) Hq ltac:(lia) (cV_eq q Hq) ltac:(unfold bV2; lia)) as R1.
  eapply evstep_trans; [exact R1|].
  replace (bV2 q + (DV q + g) - (usedF (FVO (S q)) (2 * Lp (S q) - 3) (2 * Lp (S q) - 3) + usedEnd (FVO (S q)) + cV q)) with (DV q + g) by (unfold bV2; lia).
  eapply evstep_trans; [exact (Vdesc q Hq _ g r)|].
  unfold lin3w_wipe.CHr, CHr. rewrite lin3d26_debris.ls_app'.
  replace (6 + 3 * (2 * Lp (S q) - 3) + 2) with (6 * Lp (S q) - 1) by lia. apply evstep_refl.
Qed.
Lemma level_costV_s q s : 1 <= q -> s <= 2 * Lp (S q) ->
  usedF (FVO (S q)) s s + usedEnd (FVO (S q)) + cV q + clV (S q) s = 3 * s + 12 + clV q (2 * Lp q - 2).
Proof.
  intros Hq Hs.
  assert (HF : famOK (FVO (S q))) by (cbn; lia).
  pose proof (usedF_eq (FVO (S q)) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd] in U.
  destruct (phiF_end (FVO (S q)) HF) as [c0 Hc0].
  pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd (FVO (S q))) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2. cbn [phiF] in C2.
  destruct (vshed_out_split q Hq) as (Y & HY1 & HY2 & HY3).
  rewrite HY1, HY3 in C2.
  pose proof (roundT_cells _ _ _ _ _ (cV_eq q Hq)) as C1. rewrite <- HY2 in C1.
  cbn [rl rtl] in C1, C2.
  unfold clV, XV, TV in *. rewrite <- UE. lia.
Qed.
Theorem NV2_closed p : 2 <= p -> NV2 p + clV p (2 * Lp p - 2) = 8 * Lp p + 4 * p + 5.
Proof.
  intro Hp. destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia. unfold NV2. replace (S q - 1) with q by lia.
  pose proof (Lp_ge5 (S q) ltac:(lia)) as HL.
  pose proof (roundT_cells _ _ _ _ _ (cV2_eq (S q) ltac:(lia))) as C0.
  pose proof (level_costV_s q (2 * Lp (S q) - 3) Hq ltac:(lia)) as LC.
  pose proof (DV_closed q Hq) as D. unfold bV2, clV in *. cbn [Lp] in *. lia.
Qed.
Section VL2.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 2).
Lemma life_walk2V D l m g r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) (tc (vT2 p) *> [S0]^^(NV2 p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp p - 3) *> trainR (dts p) (Dv *> [S0]^^g *> r)).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  eapply evstep_trans; [apply wake1_r|].
  eapply evstep_trans; [exact (VlifeC2 p Y Hp EY (ls (base l m) (stk D)) g r)|].
  pose proof (Lp_ge5 p ltac:(lia)) as HL.
  assert (HW : walk ((dstkV (p - 1) ++ [2; 6 * Lp p - 1]) ++ stk D) WdV = Some (enc (inc_head D) ++ repeat Tp (6 * Lp p - 4) ++ T1 :: T0 :: wtlV (p - 1))).
  { rewrite <- app_assoc, walk_app, (walk_dstkV (p - 1)) by lia.
    replace (6 * Lp p - 1) with (S (S (S (6 * Lp p - 4)))) by lia.
    cbn [app walk nz andb Nat.leb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  assert (EC : CHr (ls (base l m) (stk D)) (dstkV (p - 1) ++ [2; 6 * Lp p - 1]) WdV ([S0]^^g *> r)
               = CHr (base l m) ((dstkV (p - 1) ++ [2; 6 * Lp p - 1]) ++ stk D) WdV ([S0]^^g *> r)).
  { unfold CHr. rewrite (lin3d26_debris.ls_app' (base l m) (dstkV (p - 1) ++ [2; 6 * Lp p - 1]) (stk D)). reflexivity. }
  rewrite EC.
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW sPO_WdV)|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc]. rewrite (rs_wtlV (p - 1)) by lia.
  assert (ET : forall X : side, [S0]^^(6 * Lp p - 4) *> [S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp (p - 1)) *> trainR (dts (p - 1)) X =
                               [S0]^^(6 * Lp p - 3) *> trainR (dts p) X).
  { intro X. clear EY EC HW. destruct p as [|p']; [lia|]. replace (S p' - 1) with p' in * by lia. cbn [dts trainR].
    change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp p') *> trainR (dts p') X)
      with (S0 >> mk6 *> [S0]^^(6 * Lp p') *> trainR (dts p') X).
    rewrite zeros_S. replace (S (6 * Lp (S p') - 4)) with (6 * Lp (S p') - 3) by lia. reflexivity. }
  rewrite ET. apply evstep_refl.
Qed.
Definition fzW2 (r : side) : side := lin3e107_frzv.fzV Y (tc (vT2 p) *> r).
Lemma wake_touchV g D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (tc (vT2 p) *> [S0]^^(NV2 p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p - 3) *> fbehindV p g r).
Proof. intro HS. apply (touch_walk _ _ _ _ _ _ HS). rewrite stkL_stk. exact (life_walk2V (1 :: rev K3) l (3 + n) g r ltac:(discriminate)). Qed.
End VL2.
Lemma fzV_fzW2 p : 2 <= p -> exists Y, Tp :: T1 :: Y = XV p (2 * Lp p - 2) /\ forall r, lin3e52_even.fzV (S (S p)) r = fzW2 p Y r.
Proof.
  intro Hp. destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia.
  pose proof (Lp_ge5 q Hq) as H5. pose proof (Lp_ge5 (S q) ltac:(lia)) as H5'.
  assert (EB : blk (S (S (S q))) (Lp (S (S (S q))) - 1) = pA :: pA :: blk (S q) (Lp (S q) - 3)).
  { cbn [Lp]. rewrite (blkS_A (S (S q))) by (cbn [Lp]; lia). f_equal.
    replace (4 * (4 * (4 * Lp q + 1) + 1) + 1 - 1 - 3 * Lp (S (S q)) - 2) with (Lp (S (S q)) - 2) by (cbn [Lp]; lia).
    cbn [Lp]. rewrite (blkS_A (S q)) by (cbn [Lp]; lia). f_equal. f_equal. cbn [Lp]. lia. }
  destruct (blk_split (S q) (Lp (S q) - 3) ltac:(lia)) as (w & x & Hw).
  exists (T0 :: enc (dg w ++ [phi_ x])).
  split.
  - unfold XV, phiVO, phiVO_hw. cbn [fst snd].
    replace (2 * Lp (S q) - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp (S q) - 2 <=? Lp (S q)) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp (S q) - 2 - Lp (S q) - 1) with (Lp (S q) - 3) by lia.
    cbn [fst snd]. rewrite Hw. unfold vbody. rewrite removelast_snoc, last_snoc. reflexivity.
  - intro r. unfold lin3e52_even.fzV, fzVw, fzW2, lin3e107_frzv.fzV, vT2, TV, phiVO, phiVO_hw. rewrite EB, Hw.
    replace (2 * Lp (S q) - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp (S q) - 2 <=? Lp (S q)) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp (S q) - 2 - Lp (S q) - 1) with (Lp (S q) - 3) by lia.
    cbn [fst snd]. rewrite Hw.
    replace (pA :: pA :: w ++ [x]) with ((pA :: pA :: w) ++ [x]) by reflexivity.
    unfold vtail. rewrite removelast_snoc, !last_snoc. reflexivity.
Qed.
End lin3e133_vlife.
