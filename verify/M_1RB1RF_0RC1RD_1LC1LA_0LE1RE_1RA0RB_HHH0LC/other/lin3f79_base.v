From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d25_train lin3e17_val lin3e51_sweepv lin3e93_sweep lin3e107_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_dv lin3e126_foldz lin3s3_vdesc lin3e52_even lin3e131_foldw lin3e133_vlife lin3e133_foldv lin3e136_foldv lin3e709_stage lin3e709_render lin3f79_pot.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition StepOKL (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    (n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len /\ Law s len s').
Lemma StepOKL_weak s obj len s' : StepOKL s obj len s' -> StepOKC s obj len s'.
Proof.
  intros A W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1 & _).
  exists W1, G1, n1. split; [exact HR1|]. split; [exact R1|exact E1].
Qed.
Lemma StepOKL_law s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> Law s len s'.
Proof. intros A HR. destruct (A W G HR (const S0) 0 (const S0)) as (W1 & G1 & n1 & _ & _ & _ & L). exact L. Qed.
Lemma StepOKL_intro s obj len s' : StepOKC s obj len s' -> (forall W G, Rep s W G -> Law s len s') -> StepOKL s obj len s'.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1).
  exists W1, G1, n1. split; [exact HR1|]. split; [exact R1|]. split; [exact E1|exact (B W G HR)].
Qed.
Lemma StepOKL_trans s o1 a1 s1 o2 a2 s2 : StepOKL s o1 a1 s1 -> StepOKL s1 o2 a2 s2 -> StepOKL s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1 & L1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2 & L2). exists W2, G2, n2. split; [exact HR2|]. split; [|split;[lia|exact (Law_trans _ _ _ _ _ L1 L2)]].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma StepOKL_mk s h s' : vmk s h = Some s' -> StepOKL s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof. intro HV. apply StepOKL_intro; [exact (StepOKC_mk s h s' HV)|]. intros W G HR. exact (vmk_law s h s' W G HV HR). Qed.
Lemma vendC_okL s o g s' : vend s o g = Some s' -> StepOKL s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof. intro HV. apply StepOKL_intro; [exact (vendC_ok s o g s' HV)|]. intros W G HR. exact (vend_law s o g s' W G HV HR). Qed.
Lemma vendVC_okL s g s' : vendV s g = Some s' -> StepOKL s (fun r => Dv *> [S0]^^(N.to_nat g) *> r) (10 + N.to_nat g) s'.
Proof. intro HV. apply StepOKL_intro; [exact (vendVC_ok s g s' HV)|]. intros W G HR. exact (vendV_law s g s' W G HV HR). Qed.
Lemma vtrainC_okL hs : forall s s', vtrain s hs = Some s' -> StepOKL s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|]. split; [cbn [tlenN]; lia|exact (Law_refl s)].
  - destruct (vmk s h) as [s1|] eqn:E; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (StepOKL_mk s h s1 E) (IH s1 s' H)).
Qed.
Lemma vobjXC_okL s o s' : vobjX s o = Some s' -> StepOKL s (fun r => objsV [o] r) (olen1 o) s'.
Proof.
  intro H. destruct o as [gs g|p g2|hs g]; cbn [vobjX vobj objsV olen1] in *.
  - destruct (vtrain s gs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL gs s s1 E1) (vendC_okL s1 true g s' H)).
  - destruct (vfrzX s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pX s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKL_trans s1 _ _ s2 _ _ s' (vtrainC_okL (dtsN (pX s p)) s1 s2 E2) (vendC_okL s2 false (g2 - bnX s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzXC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    pose proof (vfrzX_law s p g2 s1 W G E1 HR) as F1.
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. unfold Law in *. split; lia.
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL hs s s1 E1) (vendC_okL s1 false g s' H)).
Qed.
Lemma sweep_lawCL os : forall s s', vsweepX s os = Some s' -> StepOKL s (objsV os) (olen os) s'.
Proof.
  induction os as [|o t IH]; intros s s' H; cbn [vsweepX] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|]. split; [cbn [olen]; lia|exact (Law_refl s)].
  - destruct (vobjX s o) as [s1|] eqn:E; [|discriminate].
    pose proof (StepOKL_trans s _ _ s1 _ _ s' (vobjXC_okL s o s1 E) (IH s1 s' H)) as B.
    intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split; [|exact Q2].
    destruct o; exact R2.
Qed.
Lemma vobjZC_okL s o s' : vobjZ s o = Some s' -> StepOKL s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; cbn [vobjZ objZ olenZ1] in *.
  - exact (vobjXC_okL s (OA gs g) s' H).
  - destruct (vfrzZ s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pZ s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKL_trans s1 _ _ s2 _ _ s' (vtrainC_okL (dtsN (pZ s p)) s1 s2 E2) (vendC_okL s2 false (g2 - bnZ s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzZC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    pose proof (vfrzZ_law s p g2 s1 W G E1 HR) as F1.
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. cbn [olen1]. unfold Law in *. split; lia.
  - exact (vobjXC_okL s (OT hs g) s' H).
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKL_trans s _ _ s1 _ _ s' (vtrainC_okL hs s s1 E1) (vendVC_okL s1 g s' H)).
Qed.
Lemma vobjWC_okL s o s' : vobjW s o = Some s' -> StepOKL s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; try exact (vobjZC_okL s _ s' H). cbn [vobjW objZ olenZ1] in *.
  destruct (vfrzW s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pW s p))) as [s2|] eqn:E2; [|discriminate].
  pose proof (StepOKL_trans s1 _ _ s2 _ _ s' (vtrainC_okL (dtsN (pW s p)) s1 s2 E2) (vendC_okL s2 false (g2 - bnW s p) s' H)) as B.
  intros W G HR l n r. destruct (vfrzWC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  pose proof (vfrzW_law s p g2 s1 W G E1 HR) as F1.
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  + eapply evstep_trans; [exact R1|exact R2].
  + rewrite fbL_len in Q1, F1. change (length (endc false)) with 14 in Q2, L2. cbn [olen1]. unfold Law in *. split; lia.
Qed.
Lemma sweep_lawCWL its : forall s s', vsweepW s its = Some s' -> StepOKL s (itemsW its) (ilenW its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepW] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|]. split; [cbn [ilenW]; lia|exact (Law_refl s)].
  - destruct (vitemW s it) as [s1|] eqn:E; [|discriminate]. destruct it as [o|h]; cbn [vitemW] in E.
    + exact (StepOKL_trans s _ _ s1 _ _ s' (vobjWC_okL s o s1 E) (IH s1 s' H)).
    + exact (StepOKL_trans s _ _ s1 _ _ s' (StepOKL_mk s h s1 E) (IH s1 s' H)).
Qed.
Lemma vwordV_okL p Y : 1 <= p -> Tp :: T1 :: Y = XV p (2 * Lp p - 1) -> forall s g s', vwordV p s g = Some s' ->
  StepOKL s (fun r => fzW p Y ([S0]^^(NV p + N.to_nat g) *> r)) (8 * Lp p + 4 * p + 14 + N.to_nat g) s'.
Proof.
  intros Hp EY s g s'. unfold vwordV. destruct (vfrzV p s) as [s1|] eqn:E1; [|discriminate]. intro E2.
  pose proof (vobjZC_okL s1 _ s' E2) as B. intros W G HR l n r.
  destruct (vfrzV_ok p Y Hp EY (N.to_nat g) s s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & C1).
  pose proof (vfrzV_law p s s1 W G (N.to_nat g) E1 HR) as F1.
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & C2 & L2).
  exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|]. cbn [objZ] in R2. rewrite dts_dtsN in R2. exact R2.
  - rewrite fbVL_len, (fzWL_len p Y Hp EY) in C1. cbn [olenZ1] in C2, L2. unfold Law in *. split; lia.
Qed.
Lemma vwordV_fzVL p s g s' : 1 <= p -> vwordV p s g = Some s' ->
  StepOKL s (fun r => lin3e52_even.fzV (S p) ([S0]^^(NV p + N.to_nat g) *> r)) (8 * Lp p + 4 * p + 14 + N.to_nat g) s'.
Proof.
  intros Hp H. destruct (fzV_fzW p Hp) as (Y & EY & EF). intros W G HR l n r.
  destruct (vwordV_okL p Y Hp EY s g s' H W G HR l n r) as (W2 & G2 & n2 & A & B & C).
  exists W2, G2, n2. split; [exact A|]. split; [rewrite EF; exact B|exact C].
Qed.
Lemma vitemVC_okL s it s' : vitemV s it = Some s' -> StepOKL s (itemV it) (ilenV1 it) s'.
Proof.
  destruct it as [i|p g]; cbn [vitemV itemV ilenV1]; intro H.
  - assert (H1 : vsweepW s [i] = Some s') by (cbn [vsweepW]; rewrite H; reflexivity).
    pose proof (sweep_lawCWL [i] s s' H1) as L. cbn [itemsW ilenW] in L.
    intros W G HR l n r. destruct (L W G HR l n r) as (W' & G' & n' & A & B & C & D). exists W', G', n'. split; [exact A|]. split; [exact B|].
    unfold Law in *. split; lia.
  - destruct (1 <=? p) eqn:E; [|discriminate]. apply Nat.leb_le in E. exact (vwordV_fzVL p s g s' E H).
Qed.
Lemma word_lawL k o s d :
 vobj s (view k o)=Some d ->
 StepOKL s (wordSide k o) (olen [view k o]) d.
Proof. intro E. apply sweep_lawCL. unfold view in *. cbn [vsweepX vobjX]. rewrite E. reflexivity. Qed.
Lemma full_motionL s gs y d :
 vobj s (OA gs y)=Some d ->
 StepOKL s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof. intro E. apply sweep_lawCL. cbn [vsweepX vobjX]. rewrite E. reflexivity. Qed.
