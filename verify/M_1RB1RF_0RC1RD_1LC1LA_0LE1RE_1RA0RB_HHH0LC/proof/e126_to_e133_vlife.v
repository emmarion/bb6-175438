(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c1_to_s8_bor c2_to_c9_glue d18_to_d26_hand e17_to_e54_endl e50_to_e87_run e51_to_e107_sweep e54_to_e90_res
 e98_frz0_to_wake m3_to_s6_dd r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e126_dv.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_pair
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
  intros D [|b K] l n r NE HS; [congruence|]. rewrite lin3b1_jump.zeros_add. apply (touch_walk _ _ _ _ _ _ HS).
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
Lemma sof_le q h rho : rho < Lp q -> sof q h rho <= 2 * Lp q.
Proof. unfold sof. destruct (h =? 0); lia. Qed.
Lemma codes_sof q h rho : h <= 1 -> 1 <= rho -> rho < Lp q -> phiO q (sof q h rho) = (2 :: [h]) ++ dg (blk q rho) ++ [0] /\
  phiVO q (sof q h rho) = (vbody [h] (blk q rho), vtail (blk q rho)).
Proof.
  intros Hh _ Hr. unfold phiVO. rewrite phiO_hw, odd_codes by assumption. split; reflexivity.
Qed.
Lemma fresh_codes p : 1<=p ->
  let w:=blk p (Lp p-3) in
  phiO p (2*Lp p-2) = (2::[0])++dg w++[0] /\
  phiVO p (2*Lp p-2) = (vbody [0] w,vtail w).
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp).
  pose proof (codes_sof p 0 (Lp p-3) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
  unfold sof in A. cbn [Nat.eqb] in A. replace (Lp p-3+Lp p+1) with (2*Lp p-2) in A by lia.
  exact A.
Qed.
Definition clV (q s : nat) : nat := rl (XV q s) + tlen (TV q s).
(* At every nonzero index the vertical encoding including its tail
   is four cells shorter. This accounts for both initial gap formulas. *)
Lemma four_cells p s : 1<=p -> 1<=s -> clV p s+4=clO p s.
Proof.
  intros P S. unfold clV,clO,XV,TV,phiO,phiVO,phiVO_hw.
  rewrite (proj2 (Nat.eqb_neq s 0) ltac:(lia)).
  assert (A:forall h x, lin3e82_word.hok [h]=true ->
    rl (lin3e82_word.regV [h] (blk p x))+tlen (vtail (blk p x))+4 =
    rl (lin3e82_word.regP [h] (blk p x))).
  { intros h x H. pose proof (blk_len p x) as L.
    rewrite lin3e82_word.rl_regP,lin3e82_word.rl_regV by (exact H || (intro E;rewrite E in L;cbn in L;lia)). lia. }
  destruct (s<=?Lp p);[exact (A 1 _ eq_refl)|exact (A 0 _ eq_refl)].
Qed.
(* The zero-level terminus has no vertical register. *)
Definition DV q := match q with O => 0 | S _ => Bgap q end.
Definition NV q := match q with O => 4 | S _ => lin3e98_frz0.Nfz q end.
Definition dstkV := frames true [].
Lemma DV_closed q : 1<=q -> DV q + clV q (2*Lp q-2) = 8*Lp q+4*q+5.
Proof.
  intro H. pose proof (Lp_ge5 q H). pose proof (four_cells q (2*Lp q-2) H ltac:(lia)).
  pose proof (Bgap_eq q). replace (DV q) with (Bgap q) by (destruct q;[lia|reflexivity]). lia.
Qed.
Theorem Vdesc q : 1 <= q -> forall l0 g r,
  cfgR l0 2 (XV q (2 * Lp q - 2)) (tc (TV q (2 * Lp q - 2)) *> [S0]^^(DV q + g) *> r) -[tm]->* lin3w_wipe.CHr l0 (dstkV q) WdV ([S0]^^g *> r).
Proof.
  intros H l g r. replace (DV q) with (Bgap q) by (destruct q;[lia|reflexivity]).
  refine (descend true tE [] WdV [] 5 (or_introl eq_refl) _ _ q H l g r).
  - intros p Hp. pose proof (DV_closed p Hp) as B. destruct p;[lia|exact B].
  - intros a z. pose proof (deathV a z) as R. rewrite <-XVfin_eq,<-TVfin_eq in R. exact R.
Qed.
Lemma fzV_split p : 1 <= p -> exists Y,
  fzVw (S p) = T1 :: Y /\ Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\ vtail (blk (S p) (Lp (S p) - 1)) = TV p (2 * Lp p - 1).
Proof.
 intros Hp. destruct (vsplit_core p Hp) as (Y & E1 & _ & E2 & E3 & _). exists Y. exact (conj E1 (conj E2 E3)).
Qed.
Lemma result_V q r : 1 <= q ->
  stack_result (dstkV q) WdV r ([S0]^^(6 * Lp q) *> trainR (dts q) (Dv *> r)).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct (Nat.eq_dec q 0) as [->|H]; [repeat split; constructor|].
  unfold dstkV. cbn [frames]. rewrite (proj2 (Nat.eqb_neq q 0) H). apply train_pair. apply IH. lia.
Qed.
Theorem NV_closed p : 1 <= p -> NV p + clV p (2 * Lp p - 1) = 8 * Lp p + 4 * p + 8.
Proof.
  intro H. pose proof (Lp_pos p). pose proof (four_cells p (2*Lp p-1) H ltac:(lia)) as E.
  pose proof (lin3e98_frz0.frz_room0 p) as A. rewrite lin3e51_wakef.fzr_eq in A.
  replace (NV p) with (lin3e98_frz0.Nfz p) by (destruct p;[lia|reflexivity]). unfold clO in E. lia.
Qed.
Section VL.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Definition vTl : tailT := TV p (2 * Lp p - 1).
Lemma VlifeC L0 g r :
  CBr (base L0 2) [3] Y (tc vTl *> [S0]^^(NV p + g) *> r) -[tm]->* CHr L0 (dstkV p) WdV ([S0]^^g *> r).
Proof.
  destruct (fresh_V p Hp) as [c Hc].
  pose proof (roundT_cells _ _ _ _ _ Hc) as A. rewrite <- EY in Hc.
  pose proof (NV_closed p Hp) as N. pose proof (DV_closed p Hp) as D. unfold clV in *.
  replace (NV p+g) with (c+(DV p+g)) by lia. rewrite zeros_add.
  eapply evstep_trans; [exact (after_gadget (base L0 2) Y _ _ _ _ ([S0]^^(DV p + g) *> r) Hc)|].
  exact (Vdesc p Hp L0 g r).
Qed.
Definition fzW (r : side) : side := [S1]^^7 *> rs (T1 :: Y) (tc vTl *> r).
Definition fbehindV (g : nat) (r : side) : side := trainR (dts p) (Dv *> [S0]^^g *> r).
Lemma life_walkV D l m g r : D <> [] ->
  CBr (base l m) (stk D) [] ([S0] *> fzW ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [1]))) ([S0]^^(6 * Lp p) *> fbehindV g r).
Proof.
  intro HD. unfold fzW.
  eapply evstep_trans; [apply contact7|].
  eapply evstep_trans; [apply VlifeC|].
  exact (result_digit _ _ _ _ (base l m) D 1 (result_V p ([S0]^^g *> r) Hp)).
Qed.
Lemma life_walk0V D l m g r : D <> [] ->
  CBr (base l m) (stk D) [] (fzW ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) ([S0]^^(6 * Lp p) *> fbehindV g r).
Proof.
  intro HD. unfold fzW.
  eapply evstep_trans; [apply contact7z|].
  eapply evstep_trans; [apply VlifeC|].
  exact (result_digit _ _ _ _ (base l m) D 0 (result_V p ([S0]^^g *> r) Hp)).
Qed.
End VL.
Lemma fzV_fzW p : 1 <= p -> exists Y, Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\ forall r, lin3e52_even.fzV (S p) r = fzW p Y r.
Proof.
  intro Hp. destruct (fzV_split p Hp) as (Y & E1 & E2 & E3). exists Y. split; [exact E2|].
  intro r. unfold lin3e52_even.fzV, fzW, vTl. rewrite E1, E3. reflexivity.
Qed.
(* The short contact spends the first round before shedding the register.
   Its gap is exactly DV, with that first round split off. *)
Definition vT2 (p : nat) : tailT := TV p (2 * Lp p - 2).
Lemma VlifeC2 p Y : 2 <= p -> Tp :: T1 :: Y = XV p (2 * Lp p - 2) -> forall L0 g r,
  CBr (base L0 2) [3] Y (tc (vT2 p) *> [S0]^^(DV p + g) *> r) -[tm]->* CHr L0 (dstkV (p - 1) ++ [2; 6 * Lp p - 1]) WdV ([S0]^^g *> r).
Proof.
  intros Hp EY L0 g r. destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia.
  replace (S q - 1) with q by lia. unfold vT2. pose proof (Lp_ge5 (S q) ltac:(lia)).
  destruct (conjVO (S q) (2 * Lp (S q) - 2) ltac:(lia) ltac:(lia)) as (c & Hc).
  replace (2 * Lp (S q) - 2 - 1) with (2 * Lp (S q) - 3) in Hc by lia.
  pose proof (DV_closed (S q) ltac:(lia)) as E. pose proof (DV_closed q Hq) as B.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C.
  set (s:=2*Lp (S q)-3) in *.
  assert (A:c<=DV (S q)).
  { pose proof (four_cells (S q) s ltac:(lia) ltac:(unfold s;lia)) as U.
    pose proof (clO_le (S q) s). pose proof (Lp_ge (S q)).
    unfold clV,XV,TV in *. lia. }
  replace (DV (S q)+g) with (c+(DV (S q)-c+g)) by lia. rewrite zeros_add.
  unfold XV,TV in EY. rewrite <-EY in Hc.
  eapply evstep_trans;[exact (after_gadget (base L0 2) Y _ _ _ _ ([S0]^^(DV (S q)-c+g) *> r) Hc)|].
  eapply evstep_trans.
  { apply (drop_level true tE q s _ _ (DV q+g));[left;reflexivity|lia|unfold s;lia|].
    change (DV (S q)-c+g+clV (S q) s=3*s+12+clV q (2*Lp q-2)+(DV q+g)).
    unfold clV,XV,TV,s in *. cbn [Lp] in *. lia. }
  eapply evstep_trans; [exact (Vdesc q Hq _ g r)|].
  unfold lin3w_wipe.CHr, CHr. rewrite lin3d26_debris.ls_app'.
  unfold s. replace (6 + 3 * (2 * Lp (S q) - 3) + 2) with (6 * Lp (S q) - 1) by lia. apply evstep_refl.
Qed.
Section VL2.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 2).
Lemma life_walk2V D l m g r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) (tc (vT2 p) *> [S0]^^(DV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp p - 3) *> trainR (dts p) (Dv *> [S0]^^g *> r)).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  eapply evstep_trans; [apply wake1_r|].
  eapply evstep_trans; [exact (VlifeC2 p Y Hp EY (ls (base l m) (stk D)) g r)|].
  exact (result_digits _ _ _ _ (base l m) D
    (short_pair _ _ _ _ p ltac:(lia) (result_V (p-1) ([S0]^^g *> r) ltac:(lia))) HD).
Qed.
Definition fzW2 (r : side) : side := lin3e107_frzv.fzV Y (tc (vT2 p) *> r).
Lemma wake_touchV g D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (tc (vT2 p) *> [S0]^^(DV p + g) *> r)) -[tm]->+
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
  - intro r. unfold lin3e52_even.fzV, fzVw, lin3s3_vdesc.fzVw, fzW2, lin3e107_frzv.fzV, vT2, TV, phiVO, phiVO_hw. rewrite EB, Hw.
    replace (2 * Lp (S q) - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp (S q) - 2 <=? Lp (S q)) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp (S q) - 2 - Lp (S q) - 1) with (Lp (S q) - 3) by lia.
    cbn [fst snd]. rewrite Hw.
    replace (pA :: pA :: w ++ [x]) with ((pA :: pA :: w) ++ [x]) by reflexivity.
    unfold vtail. rewrite removelast_snoc, !last_snoc. reflexivity.
Qed.
End lin3e133_vlife.
