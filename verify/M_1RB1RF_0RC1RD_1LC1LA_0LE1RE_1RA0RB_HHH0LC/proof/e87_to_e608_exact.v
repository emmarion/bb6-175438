(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c1_to_z09_fold c3_to_d28_climb d27_to_e65_tail d28_to_d44_partial e105_to_e107_skel
 e105_to_e608_balance e111_to_e612_bound e12_to_e17_bval e131_to_e197_turn e22_to_e55_even e232_to_e493_land e26_to_e485_digits e331_pack_to_pack
 e395_to_e395_start e395_to_e761_measure e48_to_e88_norm e50_to_e87_run e51_to_e111_item e51_to_e93_frz e74_to_e196_spill e77_to_perf_ta
 e84_to_zq_form e86_to_e90_vfin e93_to_e612_life s14_to_z09_eng.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e123_inst.
Import Znumtheory Zpow_facts lin3e123_tg lin3e123_chk lin3e123_data.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Lemma fz_two p q l : fzOK (N.to_nat p) -> fzOK (N.to_nat q) ->
 forallb (fun x => match x with JOc (OBb n _ _ _) => (n =? p)%N || (n =? q)%N | _ => true end)%bool l = true -> Forall fzI l.
Proof.
 intros H1 H2 T. apply Forall_forall. intros x X. apply (proj1 (forallb_forall _ _) T) in X.
 destruct x as [[|n ? ? ?|]|]; try exact I. apply orb_prop in X. destruct X as [X|X]; apply N.eqb_eq in X; subst n; assumption.
Qed.
Lemma r5_fz r : fzOK (N.to_nat 31395) -> fzOK (N.to_nat 2009427) -> Forall fzI (r5_xs r).
Proof. intros H1 H2. apply (fz_two 31395 2009427 _ H1 H2). vm_cast_no_check (eq_refl true). Qed.
End lin3e123_inst.

Module lin3e130_cy.
Import lin3r_rules lin3e15_psi lin3e17_any lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e93_hd0 lin3e93_sweep lin3e107_cons
 lin3e107_cfold lin3e111_item.
Local Open Scope Z_scope.
Definition ilen1 (it : item) : nat := match it with XO o => olen1 o | XM h => (6 + N.to_nat h)%nat end.
Fixpoint ilen (its : list item) : nat := match its with [] => 0%nat | it :: t => (ilen1 it + ilen t)%nat end.
Lemma ilen_app xs ys : ilen (xs ++ ys) = (ilen xs + ilen ys)%nat.
Proof. induction xs as [|x xs IH]; [reflexivity|]. cbn [app ilen]. rewrite IH. lia. Qed.
Theorem sweep_lawCY its : forall s s', vsweepY s its = Some s' -> StepOKC s (itemsV its) (ilen its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepY] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [ilen]; lia].
  - destruct (vitemX s it) as [s1|] eqn:E; [|discriminate]. destruct it as [o|h]; cbn [vitemX] in E.
    + pose proof (StepOKC_trans s _ _ s1 _ _ s' (vobjXC_ok s o s1 E) (IH s1 s' H)) as B.
      intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|].
      split; [|exact Q2]. destruct o; exact R2.
    + exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Theorem frontierCS (obj : side -> side) (len : nat) s k Hd q Iv (T : Z) : StepOKC s obj len (k, Hd, q, Iv) ->
  (T mod 4 = 0)%Z -> (T <= Iv)%Z -> (12 * Z.of_nat q <= T + hv Hd * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists Z n' c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Eh Hd Z = T - Z.of_nat c)%Z /\ (c <= 12 * q)%nat /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->* cfgK k Hd Z l n' 0inf /\
    (Z.of_nat (n' + cl k Hd Z) + Eh Hd Z = Z.of_nat (n + clS s W + N.to_nat G + len) + Iv)%Z.
Proof.
  intros HS HT HI HL W G HR l n. destruct (HS W G HR l n 0inf) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  pose proof HR1 as (Hne & LW & HH & HE). cbn [cfgS clS] in R1, Q1. rewrite lin3e44_reach.zeros_blank in R1. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
  destruct (Eh4 Hd W1) as [a Ea]. pose proof (Z_div_mod_eq_full T 4) as ET.
  set (m := Z.to_nat (a - T / 4)). assert (Em : (Z.of_nat m = a - T / 4)%Z) by (unfold m; lia).
  assert (EW : (Ew W1 = Eh Hd W1 + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
  destruct (jump_any (isV k) (kT k) Hd m W1 HH (inOK_k k W1 Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & RJ).
  set (X := itw j W1) in *. assert (HXne : X <> []) by exact (ne_len' W1 _ Hne Lj).
  assert (HE12 : (12 * Z.of_nat (length X) <= Ew X)%Z) by lia.
  destruct (norm_run (isV k) (kT k) Hd X l (3 * j + n1) 0inf HH (inOK_k k X HXne) HXne HE12) as (RN & A & B & C & D & E & F & _).
  set (t := tnorm (3 * length X) X) in *. set (Zf := itw t X) in *.
  assert (CJ : (3 * j + n1 + cl k Hd X = n1 + cl k Hd W1 + 4 * m)%nat).
  { pose proof (conserve_K k Hd W1 n1 ([S0]^^(4 * m)) k Hd X (3 * j + n1) [] (fun l0 r0 => RJ l0 n1 r0)) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia. }
  assert (CN : (3 * t + (3 * j + n1) + cl k Hd Zf = 3 * j + n1 + cl k Hd X + ckW X Zf)%nat).
  { pose proof (conserve_K k Hd X (3 * j + n1) ([S0]^^(ckW X Zf)) k Hd Zf (3 * t + (3 * j + n1)) []
                  (fun l0 r0 => proj1 (norm_run (isV k) (kT k) Hd X l0 (3 * j + n1) r0 HH (inOK_k k X HXne) HXne HE12))) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia. }
  exists Zf, (3 * t + (3 * j + n1))%nat, (ckW X Zf).
  split; [exact A|]. split; [exact B|]. split; [lia|]. split; [unfold Eh; rewrite D, C, Lj, LW; lia|]. split; [lia|]. split.
  - eapply evstep_trans; [exact R1|]. unfold cfgK.
    pose proof (RJ l n1 0inf) as RJ'. rewrite lin3e44_reach.zeros_blank in RJ'. eapply evstep_trans; [exact RJ'|].
    rewrite lin3e44_reach.zeros_blank in RN. exact RN.
  - unfold Eh in *. rewrite D, C, Lj, LW in *. lia.
Qed.
End lin3e130_cy.

Module lin3e131_fz.
Import lin3k_phi lin3b1_jump lin3d14_kappa lin3e51_blife lin3e51_wakef lin3e123_tg.
Local Open Scope nat_scope.
Lemma Lp_mono a b : a <= b -> Lp a <= Lp b.
Proof. induction 1; [lia|]. cbn [Lp]. lia. Qed.
Lemma blk_A p c : c < Lp p -> blk (S p) (Lp (S p) - c) = pA :: blk p (Lp p - (c + 1)).
Proof.
  intro H. cbn [blk Lp]. cbv zeta. pose proof (Lp_pos p) as HL.
  replace (4 * Lp p + 1 - c =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp p + 1 - c <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp p + 1 - c <=? 2 * Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp p + 1 - c =? 2 * Lp p + 1) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp p + 1 - c <=? 3 * Lp p + 1) with false by (symmetry; apply Nat.leb_gt; lia).
  f_equal. f_equal. lia.
Qed.
Theorem blk_As j : forall k c, c + j <= Lp k -> blk (j + k) (Lp (j + k) - c) = repeat pA j ++ blk k (Lp k - (c + j)).
Proof.
  induction j as [|j IH]; intros k c H.
  - cbn [Nat.add repeat app]. rewrite Nat.add_0_r. reflexivity.
  - cbn [Nat.add repeat app]. pose proof (Lp_mono k (j + k) ltac:(lia)) as HM.
    rewrite blk_A by lia. f_equal. rewrite (IH k (c + 1)) by lia. do 3 f_equal. lia.
Qed.
Lemma dsum_dgA j : dsum (dg (repeat pA j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. rewrite IH. lia. Qed.
Theorem fzcl_dsum p : 1 <= p -> fzcl p = 6 * p + 11 + dsum (dg (blk p (Lp p - 2))).
Proof.
  intro Hp. rewrite fzcl_eq, fzr_eq. pose proof (Lp_pos p) as HL. pose proof (Lp_ge p) as HG. unfold phiO.
  replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  rewrite rl_enc. cbn [dsum length]. rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len', blk_len. cbn [dsum length].
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. lia.
Qed.
Theorem fzcl_split k p : 1 <= p -> k <= p -> p - k + 2 <= Lp k ->
  fzcl p + k = 7 * p + 11 + dsum (dg (blk k (Lp k - (p - k + 2)))).
Proof.
  intros Hp Hk HL. rewrite (fzcl_dsum p Hp).
  replace p with ((p - k) + k) at 2 3 by lia. rewrite (blk_As (p - k) k 2) by lia.
  rewrite dg_app, lin3d14_kappa.dsum_app, dsum_dgA. replace (2 + (p - k)) with (p - k + 2) by lia. lia.
Qed.
Theorem fzOK_iff k p : 1 <= p -> k <= p -> p - k + 2 <= Lp k ->
  (fzOK p <-> dsum (dg (blk k (Lp k - (p - k + 2)))) = k).
Proof. intros Hp Hk HL. unfold fzOK. pose proof (fzcl_split k p Hp Hk HL). lia. Qed.
Definition fzbN (p : N) (k : nat) : bool :=
  ((1 <=? p) && (N.of_nat k <=? p) && (p - N.of_nat k + 2 <=? LpN k)
   && Nat.eqb (dsum (dg (blkN k (LpN k - (p - N.of_nat k + 2))))) k)%N%bool.
Theorem fzbN_ok p k : fzbN p k = true -> fzOK (N.to_nat p).
Proof.
  unfold fzbN. intro H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply N.leb_le in H1, H2, H3. apply Nat.eqb_eq in H4. rewrite LpN_eq in *.
  apply (fzOK_iff k (N.to_nat p)); [lia|lia|lia|].
  rewrite <- blkN_eq. replace (N.of_nat (Lp k - (N.to_nat p - k + 2))) with (N.of_nat (Lp k) - (p - N.of_nat k + 2))%N by lia. exact H4.
Qed.
Lemma fz_31395 : fzOK (N.to_nat 31395). Proof. apply (fzbN_ok _ 8). vm_compute. reflexivity. Qed.
Lemma fz_2009427 : fzOK (N.to_nat 2009427). Proof. apply (fzbN_ok _ 11). vm_compute. reflexivity. Qed.
End lin3e131_fz.

Module lin3e342_fold.
Import lin3e93_sweep lin3e123_chk lin3e123_inst lin3e123_data lin3e131_fz lin3e332_test.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition next119 :=
 A (repeat (g 3 502356 502357) 10 ++ repeat (g 3 2009428 2009429) 6 ++
  [d 1004712 1;d 1 1004711;d 0 1]) 1 4018856 4018857.
Definition aligned r :=
  firstn 118 (corrected r) ++ next119::skipn 119 (corrected r).
Lemma aligned_check : forallb (fun r => cfull4 K1 0 15700%N 1000000000 (aligned r) r5_ss
 (KV, 1%nat, 16411559%N, 900000000)) [0;1;2;3] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aligned_fz r : Forall fzI (aligned r).
Proof.
 assert (H:Forall fzI (corrected r)).
 { constructor;[exact I|]. exact (Forall_inv_tail (r5_fz r fz_31395 fz_2009427)). }
 unfold aligned. apply Forall_app. split.
 - rewrite <- (firstn_skipn 118 (corrected r)) in H. exact (proj1 (proj1 (Forall_app _ _ _) H)).
 - constructor;[exact I|]. rewrite <- (firstn_skipn 119 (corrected r)) in H.
   exact (proj2 (proj1 (Forall_app _ _ _) H)).
Qed.
End lin3e342_fold.

Module lin3e395_class.
Import lin3e107_cfold lin3e130_cy lin3e123_tg lin3e123_chk lin3e93_sweep lin3e395_pieces.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition segment_check (p:N) j :=
 match j with
 | GBm _ _ b => b <=? 2*Z.of_N p
 | DBt q n => (q+n<=?p)%N
 end.
Lemma segments_size p ss gs :
 (5<=N.to_nat p)%nat -> forallb (segment_check p) ss=true ->
 segsOK gs (map toSeg ss) ->
 Z.of_nat (tlenN gs)<=4*Z.of_nat (length ss)*p4 (N.to_nat p).
Proof.
 intro H. revert gs. induction ss as [|[r a b|q n] t IH];intros gs Test S0.
 - change (gs=[]) in S0. subst gs. cbn [tlenN length]. lia.
 - apply andb_prop in Test as [B C]. change (b<=?2*Z.of_N p=true) in B.
   apply Z.leb_le in B. destruct S0 as (g & xs & -> & G & X).
   pose proof (gap_size (N.to_nat p) g r a b ltac:(lia) G).
   specialize (IH xs C X). cbn [tlenN length]. rewrite Nat2Z.inj_succ.
   pose proof (linear_p4 _ H). rewrite !Nat2Z.inj_add. nia.
 - apply andb_prop in Test as [B C]. change ((q+n<=?p)%N=true) in B.
   apply N.leb_le in B. destruct S0 as (xs & -> & X).
   pose proof (train_size _ (N.to_nat q) (N.to_nat n) H ltac:(lia)).
   specialize (IH xs C X). rewrite tlen_join,Nat2Z.inj_add.
   cbn [length]. rewrite Nat2Z.inj_succ. nia.
Qed.
Definition item_check (p:N) x :=
 match x with
 | JMc _ _ b => b<=?2*Z.of_N p
 | JOc (OBb q _ _ b) => (q<=?p)%N && (b<=?2*Z.of_N p)
 | JOc (OAb s _ _ b) | JOc (OTb s _ _ b) =>
      forallb (segment_check p) s && (b<=?2*Z.of_N p)
 end.
Definition weight_item (x:itb) :=
 match x with
 | JOc (OAb s _ _ _) | JOc (OTb s _ _ _) => 4*Z.of_nat (length s)+32
 | _=>32
 end.
Lemma item_size p x i :
 (5<=N.to_nat p)%nat -> item_check p x=true -> inItB i (toIt x) ->
 Z.of_nat (ilen1 i)<=weight_item x*p4 (N.to_nat p).
Proof.
 intros H. pose proof (linear_p4 _ H) as L.
 destruct x as [[ss r a b|q r a b|ss r a b]|r a b],i as [[gs g|j g|gs g]|g];
   intros T I0;try contradiction;
   cbn [weight_item ilen1 olen1];
   try (apply andb_prop in T as [A T];destruct I0 as [X I0]);
   apply Z.leb_le in T;
   pose proof (gap_size (N.to_nat p) g r a b ltac:(lia) I0) as G.
 - pose proof (segments_size _ _ _ H A X). rewrite !Nat2Z.inj_add. nia.
 - subst j. apply N.leb_le in A. apply frozen_size;lia.
 - pose proof (segments_size _ _ _ H A X). rewrite !Nat2Z.inj_add. nia.
 - lia.
Qed.
Fixpoint weights xs :=
 match xs with []=>0 | x::t=>weight_item x + weights t end.
Lemma items_size p xs its :
 (5<=N.to_nat p)%nat -> forallb (item_check p) xs=true ->
 Forall2 inItB its (map toIt xs) ->
 Z.of_nat (ilen its)<=weights xs*p4 (N.to_nat p).
Proof.
 intro H. revert its. induction xs as [|x xs IH];intros its T A;inversion A;subst.
 - reflexivity.
 - apply andb_prop in T as [J K]. cbn [weights ilen].
   rewrite Nat2Z.inj_add,Z.mul_add_distr_r. apply Z.add_le_mono.
   + apply item_size;assumption.
   + apply IH;assumption.
Qed.
End lin3e395_class.

Module lin3e395_five.
Import lin3e123_chk lin3e395_class lin3e342_fold lin3e123_data.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition limit (xs:list itb) (ss:list sgb) :=
 weights xs + 4*Z.of_nat (length ss)+32.
Lemma length_tests :
 forallb (item_check 16411559) (aligned 0)=true /\
 forallb (segment_check 16411559) r5_ss=true /\
 limit (aligned 0) r5_ss<=65536.
Proof. vm_compute. repeat split;discriminate. Qed.
End lin3e395_five.

Module lin3e395_range.
Import lin3e51_sweepv lin3e107_cfold lin3e111_item lin3e130_cy lin3e123_tg lin3e123_chk lin3e395_class lin3e395_five lin3e395_pieces lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma combined p xs ss its gs g :
 (64<=N.to_nat p)%nat -> forallb (item_check p) xs=true ->
 forallb (segment_check p) ss=true -> limit xs ss<=65536 ->
 Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) ->
 Z.of_N g<=2*p4 (N.to_nat p) ->
 Z.of_nat (ilen (its++[XO (OA gs g)]))<=65536*p4 (N.to_nat p).
Proof.
 intros L T U C F S0 G.
 pose proof (items_size p xs its ltac:(lia) T F).
 pose proof (segments_size p ss gs ltac:(lia) U S0).
 pose proof (linear_p4 (N.to_nat p) ltac:(lia)).
 apply Z.le_trans with (limit xs ss*p4 (N.to_nat p));[|apply Z.mul_le_mono_nonneg_r;lia].
 rewrite ilen_app. cbn [ilen ilen1 olen1]. rewrite !Nat2Z.inj_add. unfold limit. nia.
Qed.
End lin3e395_range.

Module lin3e405_last.
Import lin3e51_sweepv lin3e107_sweep lin3e130_cy lin3e111_item lin3e123_tg lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma vend_cancel s g hd p f :
 vend s true g = Some (KV,hd,p,f) -> (Z.of_N g+f) mod 4=0.
Proof.
 destruct s as [[[k a] q] i]. unfold vend. cbv zeta.
 destruct k; [idtac | destruct a as [|x [|y xs]] | destruct (bres i) as [|[|[|[|r]]]] eqn:Hb];
 repeat match goal with
 | |- context [if ?t then _ else _] => destruct t
 end; intro H; try discriminate; match type of H with Some (_,_,_,?e) = _ => assert (f=e) by congruence end; lia.
Qed.
Definition span_to_Dd xs gs := Z.of_nat (ilen xs + tlenN gs + 15).
Theorem sweep_cancel s xs gs g hd p f :
 vsweepY s (xs++[XO (OA gs g)])=Some (KV,hd,p,f) ->
 (Z.of_nat (ilen (xs++[XO (OA gs g)]))+f) mod 4=span_to_Dd xs gs mod 4.
Proof.
 rewrite vsweepY_app. destruct (vsweepY s xs) as [u|];[|discriminate].
 cbn [vsweepY vitemX vobjX vobj]. destruct (vtrain u gs) as [v|];[|discriminate].
 destruct (vend v true g) as [w|] eqn:H;[|discriminate].
 intro E. injection E as E. subst w. pose proof (vend_cancel _ _ _ _ _ H).
 unfold span_to_Dd. rewrite ilen_app. cbn [ilen ilen1 olen1]. lia.
Qed.
End lin3e405_last.

Module lin3e406_span.
Import lin3b1_jump lin3s7_blk lin3e105_tw lin3e107_cons lin3e107_cfold lin3e35_kap lin3e105_skel lin3e123_tg lin3e123_chk lin3e51_vseg lin3e106_cons
 lin3e395_pieces lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition smallKap (p:N) : N :=
 let t:=11%nat in
 let m:=(p-11)%N in
 (m + cellsW (blkN t (LpN t - (2+m))))%N.
Lemma smallKap_ok p : (11<=p<=2009427)%N ->
 kapG 2 (N.to_nat p)=smallKap p.
Proof.
 intro B. unfold smallKap. cbv zeta.
 replace (N.to_nat p) with (N.to_nat (p-11)+11)%nat by lia.
 rewrite kapG_split by (change (LpN 11) with 5592405%N || idtac;lia).
 rewrite N2Nat.id. reflexivity.
Qed.
Definition frozen_part p := 1+2*Z.of_N p+Z.of_N (smallKap p).
Lemma frozen_mod p g : (11<=p<=2009427)%N ->
 Z.of_nat (length (fzBL (N.to_nat p) (N.to_nat g))) mod 4 =
 (frozen_part p+Z.of_N g) mod 4.
Proof.
 intro B. unfold fzBL. rewrite !length_app,!len_p1,flat_len.
 pose proof (rl_fz (N.to_nat p)).
 pose proof (Nfz_kap (N.to_nat p) ltac:(lia)) as A.
 rewrite smallKap_ok in A by exact B. unfold frozen_part. lia.
Qed.
Lemma train_mod q n : Z.of_nat (tlenN (dsegN q n)) mod 4=0.
Proof.
 induction n as [|n IH];[reflexivity|].
 cbn [tlenN dsegN]. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (LpN3 (q+n)) as E. rewrite <-p4_eq,p4S' in E. lia.
Qed.
Fixpoint seg_part ss :=
 match ss with
 | []=>0
 | GBm r _ _::t=>6+Z.of_nat r+seg_part t
 | DBt _ _::t=>seg_part t
 end.
Lemma seg_mod ss gs : segsOK gs (map toSeg ss) ->
 Z.of_nat (tlenN gs) mod 4=seg_part ss mod 4.
Proof.
 revert gs. induction ss as [|[r a b|q n] t IH];intros gs S0.
 - change (gs=[]) in S0. subst. reflexivity.
 - destruct S0 as (g & xs & -> & [E _] & X). unfold rN in E.
   specialize (IH xs X). cbn [tlenN seg_part]. lia.
 - destruct S0 as (xs & -> & X). specialize (IH xs X).
   rewrite tlen_join. pose proof (train_mod (N.to_nat q) (N.to_nat n)).
   cbn [seg_part]. lia.
Qed.
End lin3e406_span.

Module lin3zq_read.
(* A reader: the tape at the right of a row, given as items of the engine (runs and unit trains), is read as a list of trains and frozen
   objects; and boxes around the numbers it finds. *)
Import lin3r_rules lin3b2_rle lin3b2_sim lin3s11_tape lin3c3_marker lin3d25_train lin3d28_dd lin3e51_sweepv lin3e51_vseg lin3e51_wakef lin3e111_item
 lin3e123_tg lin3e123_chk lin3e131_fz lin3e331_unit lin3e331_pack.
Local Open Scope nat_scope.
Definition denI (Z : list titem) : side := den (matI Z) 0inf.
(* take the runs A off the front of Z; the last of them may be a part of a run of zeros; the rest of that run is the gap *)
Fixpoint strip0 (A : list run) (Z : list titem) : option (N * list titem) :=
 match A,Z with
 | [],TRun (S0,g)::Z' => Some (g,Z')
 | [(S0,k)],TRun (S0,g)::Z' => if (k<=?g)%N then Some ((g-k)%N,Z') else None
 | (S0,k)::A',TRun (S0,g)::Z' => if (k=?g)%N then strip0 A' Z' else None
 | (S1,k)::A',TRun (S1,g)::Z' => if (k=?g)%N then strip0 A' Z' else None
 | _,_ => None end.
Lemma zeros_split k g r : (k<=g)%N -> [S0]^^(N.to_nat g) *> r=[S0]^^(N.to_nat k) *> [S0]^^(N.to_nat (g-k)) *> r.
Proof. intro H. replace (N.to_nat g) with (N.to_nat k+N.to_nat (g-k)) by lia. rewrite lpow_add,Str_app_assoc. reflexivity. Qed.
Lemma strip0_ok A : forall Z g Z',strip0 A Z=Some (g,Z') -> denI Z=den A ([S0]^^(N.to_nat g) *> denI Z').
Proof.
 unfold denI. induction A as [|[[] k] A IH];intros Z g Z' H.
 - destruct Z as [|[[[] x]|p M] Z];try discriminate H. injection H as <- <-. reflexivity.
 - destruct Z as [|[[[] x]|p M] Z];try (destruct A;discriminate H).
   destruct A as [|a A].
   + cbn [strip0] in H. destruct (N.leb_spec k x) as [L|L];[|discriminate H]. injection H as <- <-. cbn [matI den]. apply zeros_split. exact L.
   + assert (H':(if (k=?x)%N then strip0 (a::A) Z else None)=Some (g,Z')) by exact H.
     destruct (N.eqb_spec k x) as [->|N];[|discriminate H']. cbn [matI den]. f_equal. exact (IH _ _ _ H').
 - destruct Z as [|[[[] x]|p M] Z];try discriminate H. cbn [strip0] in H.
   destruct (N.eqb_spec k x) as [->|N];[|discriminate H]. cbn [matI den]. f_equal. exact (IH _ _ _ H).
Qed.
Fixpoint parse (fuel : nat) (ps : list nat) (Z : list titem) (acc : list seg) (st : bool) : option (list kob * list seg) :=
 match fuel with O => None | S f =>
 if st then match Z with
  | TRun (S0,h)::Z' => parse f ps Z' (SG h::acc) false
  | TReg p M::Z' => if M<=?p then parse f ps Z' (SD (S p-M) M::acc) true else None
  | _ => None end
 else match Z with
  | TRun (S1,n)::Z' =>
    if (n=?6)%N then parse f ps Z' acc true
    else if (n=?12)%N then match Z' with
     | TRun (S0,x)::TRun (S1,y)::Z1 => if ((x=?1)%N && (y=?2)%N)%bool then
       match Z1 with
       | [] => Some ([],rev acc)
       | TRun (S0,g)::Z2 => match parse f ps Z2 [] false with Some (os,l) => Some (KA (rev acc) g::os,l) | None => None end
       | _ => None end else None
     | _ => None end
    else match acc,ps with
     | [],p::ps' => if 1<=?p then match strip0 (lin3z09_child.WOvR (S p)) Z with
        | Some (g,Z2) => match parse f ps' Z2 [] false with Some (os,l) => Some (KB p g::os,l) | None => None end
        | None => None end else None
     | _,_ => None end
  | _ => None end end.
Definition gapsN (ss : list seg) := map N.to_nat (expand ss).
Lemma gaps_app a b r : trainR (gapsN (a++b)) r=trainR (gapsN a) (trainR (gapsN b) r).
Proof.
 unfold gapsN. rewrite combined,map_app. generalize (map N.to_nat (expand a)) as x, (map N.to_nat (expand b)) as y.
 intros x y. induction x as [|h x IH];[reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity.
Qed.
Lemma reg_marks M : forall p r, M<=p -> mk6 *> den (regRuns p M) r=trainR (map N.to_nat (dsegN (S p-M) M)) (mk6 *> r).
Proof.
 induction M as [|M IH];intros p r H;[reflexivity|]. cbn [regRuns den dsegN map trainR].
 replace (S p-S M+M) with p by lia. rewrite lin3e0_fastphi.LpF_eq. do 2 f_equal.
 change ([S1]^^(N.to_nat 6)) with mk6. rewrite IH by lia. replace (S (Nat.pred p)-M) with (S p-S M) by lia. reflexivity.
Qed.
Definition front (acc : list seg) (st : bool) (r : side) := trainR (gapsN (rev acc)) ((if st then mk6 else []) *> r).
Definition result (os : list kob) (l : list seg) := itemsV (letters os++[XO (OA (expand l) 0)]) 0inf.
Lemma parse_ok fuel : forall ps Z acc st os l,parse fuel ps Z acc st=Some (os,l) -> front acc st (denI Z)=result os l.
Proof.
 induction fuel as [|f IH];intros ps Z acc st os l H;[discriminate H|]. cbn [parse] in H. unfold front,denI in *. destruct st.
 - destruct Z as [|[[[] h]|p M] Z];try discriminate H.
   + rewrite <-(IH _ _ _ _ _ _ H). cbn [rev]. rewrite gaps_app. reflexivity.
   + destruct (Nat.leb_spec M p) as [L|L];[|discriminate H]. rewrite <-(IH _ _ _ _ _ _ H). cbn [rev matI]. rewrite gaps_app,den_app,reg_marks by exact L.
     unfold gapsN at 3. cbn [expand exps]. rewrite app_nil_r. reflexivity.
 - destruct Z as [|[[[] n]|p M] Z];try discriminate H.
   destruct (N.eqb_spec n 6) as [->|N6].
   { rewrite <-(IH _ _ _ _ _ _ H). reflexivity. }
   destruct (N.eqb_spec n 12) as [->|N12].
   { destruct Z as [|[[[] x]|] [|[[[] y]|] Z]];try discriminate H.
     destruct (N.eqb_spec x 1) as [->|];[|discriminate H]. destruct (N.eqb_spec y 2) as [->|];[|discriminate H]. cbn [andb] in H.
     destruct Z as [|[[[] g]|] Z];try discriminate H.
     - injection H as <- <-. reflexivity.
     - destruct (parse f ps Z [] false) as [[os1 l1]|] eqn:E;[|discriminate H]. injection H as <- <-.
       unfold result,letters. cbn [map app itemsV toS objsV]. fold (letters os1). fold (result os1 l1). rewrite <-(IH _ _ _ _ _ _ E). reflexivity. }
   destruct acc;[|discriminate H]. destruct ps as [|p ps];[discriminate H|]. destruct (Nat.leb_spec 1 p) as [L|L];[|discriminate H].
   destruct (strip0 _ _) as [[g Z2]|] eqn:Sg;[|discriminate H].
   destruct (parse f ps Z2 [] false) as [[os1 l1]|] eqn:E;[|discriminate H]. injection H as <- <-.
   apply strip0_ok in Sg. unfold denI in Sg. rewrite Sg,lin3z09_child.WOvR_eq.
   unfold result,letters. cbn [map app itemsV toS objsV]. fold (letters os1). fold (result os1 l1). rewrite <-(IH _ _ _ _ _ _ E).
   cbn [rev app gapsN expand map trainR].
   rewrite <-lin3e77_real.WOv_fzB by exact L.
   pose proof (lin3e25_stop.WOvR_den (S p) [] ([S0]^^(N.to_nat g) *> den (matI Z2) 0inf)) as W. rewrite app_nil_r in W. exact W.
Qed.
(* boxes *)
Definition boxS (s : seg) : sgb := match s with SG h => GBm (N.to_nat (h mod 4)) (Z.of_N (N.log2 h)) (Z.of_N (N.size h)) | SD q n => DBt (N.of_nat q) (N.of_nat n) end.
Definition posS (s : seg) : bool := match s with SG h => (0<?h)%N | _ => true end.
Definition boxO (o : kob) : itb := match o with
 | KA ss g => JOc (OAb (map boxS ss) (N.to_nat (g mod 4)) (Z.of_N (N.log2 g)) (Z.of_N (N.size g)))
 | KB p g => JOc (OBb (N.of_nat p) (N.to_nat (g mod 4)) (Z.of_N (N.log2 g)) (Z.of_N (N.size g))) end.
Definition posO (o : kob) : bool := match o with KA ss g => forallb posS ss && (0<?g)%N | KB _ g => (0<?g)%N end.
Lemma box_num h : (0<?h)%N=true -> inGZ h (N.to_nat (h mod 4),2^Z.of_N (N.log2 h),2^Z.of_N (N.size h))%Z.
Proof.
 intro P. apply gapb_ok. unfold gapb. rewrite P,Nat.eqb_refl,!Z.leb_refl. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.
Lemma box_segs ss : forallb posS ss=true -> segsOK (expand ss) (map toSeg (map boxS ss)).
Proof.
 induction ss as [|[h|q n] ss IH];[reflexivity| |];intro P;cbn [forallb posS] in P;cbn [map boxS toSeg segsOK expand exps].
 - apply andb_prop in P as [A B]. eexists _,_. split;[reflexivity|]. split;[exact (box_num h A)|exact (IH B)].
 - rewrite !Nat2N.id. eexists. split;[reflexivity|exact (IH P)].
Qed.
Lemma box_items os : forallb posO os=true -> Forall2 inItB (letters os) (map toIt (map boxO os)).
Proof.
 induction os as [|o os IH];[constructor|]. cbn [forallb]. intro P. apply andb_prop in P as [A B]. unfold letters. cbn [map]. constructor;[|exact (IH B)].
 destruct o as [ss g|p g];cbn [posO] in A.
 - apply andb_prop in A as [A1 A2]. split;[exact (box_segs ss A1)|exact (box_num g A2)].
 - split;[symmetry;apply Nat2N.id|exact (box_num g A)].
Qed.
End lin3zq_read.

Module lin3e395_tail.
Import String lin3e123_tg lin3e395_start lin3e395_pieces lin3e395_band lin3e216_room lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e137_cnt.cntA lin3e96_ind.Lres lin3e96_ind.nnL lin3e94_trunc.TrS.
Lemma cap_sweep p fb v :
 20000<=Z.of_nat p ->
 v<=initial_width 2 fb+12*Z.of_nat p+65544*p4 p+7 ->
 v<=p4 (p+9).
Proof.
 intros L A. pose proof (small_start fb).
 pose proof (linear_p4 p ltac:(lia)). assert (M:(20000<=p)%nat) by (apply Nat2Z.inj_le;exact L).
 pose proof (compare_p4 _ _ M).
 rewrite p4_addZ. change (p4 9) with 262144. lia.
Qed.
Local Open Scope nat_scope.
End lin3e395_tail.

Module lin3e87_free.
Import lin3r_rules lin3b1_jump lin3e50_sweep.
Local Open Scope N_scope.
Theorem free_rounds F s n k l : famOK F -> s <= maxSN F -> 1 <= k -> k <= s ->
  rden (F, s, n) l 0inf -[tm]->+ rden (F, s - k, n + 3 * k) l 0inf.
Proof.
  intros HF Hs Hk1 Hk.
  destruct (phi_jump_N F s k (usedFN F s k) l (N.to_nat n) 0inf HF Hs Hk (N.le_refl _)) as (t & Ht & R).
  rewrite N.sub_diag in R. change (N.to_nat 0) with 0%nat in R. cbn [lpow Str_app] in R.
  rewrite lin3b2_rle.zeros_inf in R.
  unfold rden. replace (N.to_nat (n + 3 * k)) with (3 * N.to_nat k + N.to_nat n)%nat by lia.
  destruct t as [|t]; [lia|]. exact (multistep_progress _ _ _ _ R).
Qed.
Theorem free_to F s n s0 n0 l : famOK F -> s <= maxSN F -> s0 < s -> 3 * s + n = 3 * s0 + n0 ->
  rden (F, s, n) l 0inf -[tm]->+ rden (F, s0, n0) l 0inf.
Proof.
  intros HF Hs H0 E.
  pose proof (free_rounds F s n (s - s0) l HF Hs ltac:(lia) ltac:(lia)) as R.
  replace (s - (s - s0)) with s0 in R by lia. replace (n + 3 * (s - s0)) with n0 in R by lia. exact R.
Qed.
End lin3e87_free.

Module lin3e404_measure.
Import lin3r_rules lin3b1_jump lin3e15_psi lin3e17_any lin3e50_sweep lin3e82_word lin3e87_free lin3e93_sweep lin3e91_sweep lin3e96_ind lin3e105_tw
 lin3e107_cfold lin3e130_cy lin3e35_cst lin3e136_dv.
Local Open Scope Z_scope.
Theorem exact_sweep m s0 obj len h P If W G n0 :
  Rep s0 W G -> StepOKC s0 obj len (KV,[h],P,If) -> (h<=1)%nat -> (2<=P)%nat ->
  12*Z.of_nat P+3<=If+Z.of_nat h*p4 (S P) ->
  exists c1, cfgS s0 W (Lpin m) n0 ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+
    swCfg m (SwO P 1 c1) /\ swForm (SwO P 1 c1) /\
    If+p4 (S P)-9*Z.of_nat P-5<=Z.of_N (aO 1 c1) /\
    Z.of_N (aO 1 c1)<=Z.of_nat (n0+clS s0 W+N.to_nat G+len)+12*Z.of_nat P+2*p4 (S P)+7 /\
    Z.of_N (aO 1 c1)=Z.of_nat (n0+clS s0 W+N.to_nat G+len)+If+p4 (S P)-4*Z.of_nat P-1.
Proof.
  intros HR HS Hh HP H1.
  set (T := (4 * (If / 4))%Z).
  pose proof (Z_div_mod_eq_full If 4) as ET. pose proof (Z.mod_pos_bound If 4 ltac:(lia)) as HB.
  assert (HT4 : (T mod 4 = 0)%Z) by (unfold T; rewrite Z.mul_comm; apply Z.mod_mul; lia).
  assert (HTle : (T <= If)%Z) by (unfold T; lia).
  assert (HTge : (If - 3 <= T)%Z) by (unfold T; lia).
  assert (HL : (12 * Z.of_nat P <= T + hv [h] * p4 (S P))%Z) by (cbn [hv]; lia).
  destruct (frontierCS obj len s0 KV [h] P If T HS HT4 HTle HL W G HR (Lpin m) n0) as (Z & n' & c & A & B & C & D & E & R & Q).
  rewrite (endV h Z P (Lpin m) n' 0inf A C Hh) in R.
  destruct (sOf_lb h Z P A C Hh) as [SL SU]. rewrite p4_eq in *.
  set (s := sOf h P Z) in *.
  assert (Hs2 : (2 <= s)%N) by (unfold s, sOf; destruct (h =? 1)%nat; (clear - B HB HP HT4 SU T s;lia)).
  set (c1 := (3 * s + N.of_nat n' - 3)%N).
  assert (F : rden (FVO P, s, N.of_nat n') (Lpin m) 0inf -[tm]->+ rden (FVO P, 1%N, c1) (Lpin m) 0inf).
  { apply free_to; [cbn [famOK]; (clear - HB HP;lia)|exact SU|(clear - HB Hs2 s;lia)|unfold c1; (clear - HB HP HT4 Hs2 T s;lia)]. }
  exists c1.
  split; [exact (evstep_progress_trans _ _ _ _ R F)|].
  assert (Ea : Z.of_N (aO 1 c1) = 4 + 3 * Z.of_N s + Z.of_nat n') by (unfold aO,c1;lia).
  split.
  - cbn [swForm]. split; [exact HP|]. split; [(clear - HB;lia)|]. pose proof (LpN3 P) as L3.
    assert (0 < 4 ^ Z.of_nat (S P))%Z by (apply Z.pow_pos_nonneg; (clear - HB HP;lia)). lia.
  - pose proof (lin3e35_cst.cellsW_le Z).
    pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S P)) ltac:(clear - HB;lia) ltac:(clear - HB HP;lia)).
    pose proof (idx3 _ (proj1 (okG_blk _ A))) as J0.
    rewrite Ew_Ev,C in J0.
    rewrite cl_V in Q by (try (cbn [hok];apply Nat.leb_le;(clear - HB Hh;lia));intro J;rewrite J in C;cbn in C;(clear - C HB HP HT4 Hs2 T s;lia)).
    change (hc [h]) with (3+h)%nat in Q.
    pose proof (LpN3 P).
    unfold Eh in Q. rewrite C in Q.
    unfold s,sOf in Ea. destruct h as [|[|h]];[| |(clear - HB Hh c1;lia)];
      cbn [hv Nat.eqb] in Q,Ea;(clear - D E Ea H2 HB HP HT4 Hs2 J0 Q SL SU T c1 s;lia).
Qed.
End lin3e404_measure.

Module lin3e608_exact.
Import Individual62 lin3r_rules lin3b1_jump lin3e105_tw lin3e107_cfold lin3e130_cy lin3e50_sweep lin3e82_word lin3e87_free lin3e91_sweep lin3e96_ind
 lin3e608_balance lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem marker_exact m s0 obj len h P If W G n0 :
  Rep s0 W G -> StepOKC s0 obj len (KV,[h],P,If) -> (h<=1)%nat -> (2<=P)%nat ->
  12*Z.of_nat P+3<=If+Z.of_nat h*p4 (S P) ->
  exists c1, cfgS s0 W (Lpin m) n0 ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+
    swCfg m (SwO P 1 c1) /\ swForm (SwO P 1 c1) /\
    Z.of_N (aO 1 c1) = Z.of_nat (n0+clS s0 W+N.to_nat G+len) + If + p4 (S P) -4*Z.of_nat P-1.
Proof.
  intros HR HS Hh HP H1.
  set (T := (4 * (If / 4))%Z).
  pose proof (Z_div_mod_eq_full If 4) as ET. pose proof (Z.mod_pos_bound If 4 ltac:(lia)) as HB.
  assert (HT4 : (T mod 4 = 0)%Z) by (unfold T; rewrite Z.mul_comm; apply Z.mod_mul; lia).
  assert (HTle : (T <= If)%Z) by (unfold T; lia).
  assert (HTge : (If - 3 <= T)%Z) by (unfold T; lia).
  assert (HL : (12 * Z.of_nat P <= T + hv [h] * p4 (S P))%Z) by (cbn [hv]; lia).
  destruct (frontierCS obj len s0 KV [h] P If T HS HT4 HTle HL W G HR (Lpin m) n0) as (Z & n' & c & A & B & C & D & E & R & Q).
  rewrite (endV h Z P (Lpin m) n' 0inf A C Hh) in R.
  destruct (sOf_lb h Z P A C Hh) as [SL SU]. rewrite p4_eq in *.
  set (s := sOf h P Z) in *.
  assert (Hs2 : (2 <= s)%N) by (unfold s, sOf; destruct (h =? 1)%nat; (clear - B HB HP HT4 SU T s;lia)).
  set (c1 := (3 * s + N.of_nat n' - 3)%N).
  assert (F : rden (FVO P, s, N.of_nat n') (Lpin m) 0inf -[tm]->+ rden (FVO P, 1%N, c1) (Lpin m) 0inf).
  { apply free_to; [cbn [famOK]; (clear - HB HP;lia)|exact SU|(clear - HB Hs2 s;lia)|unfold c1; (clear - HB HP HT4 Hs2 T s;lia)]. }
  exists c1.
  split; [exact (evstep_progress_trans _ _ _ _ R F)|].
  assert (Ea : Z.of_N (aO 1 c1) = 4 + 3 * Z.of_N s + Z.of_nat n') by (unfold aO,c1;(clear - HB HP HT4 Hs2 T s;lia)).
  split.
  - cbn [swForm]. split; [exact HP|]. split; [(clear - HB;lia)|]. pose proof (LpN3 P) as L3.
    assert (0 < 4 ^ Z.of_nat (S P))%Z by (apply Z.pow_pos_nonneg; (clear - HB HP;lia)). lia.
  - pose proof (cancel_head h Z P A C Hh HP) as U. rewrite p4_eq in U. fold s in U. clear - Ea HB HP HT4 Hs2 Q T U c1 s;lia.
Qed.
End lin3e608_exact.
