(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand e126_to_e133_vlife e126_to_e402_gate e15_to_e17_bval e17_to_e54_endl e50_to_e87_run
 e51_to_e107_sweep e51_to_z07_low e54_to_e90_res e93_to_e191_boundary r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e133_vcell.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_word lin3c2_coll lin3e51_blife lin3e93_frz lin3s3_vdesc
 lin3e52_odd lin3e131_frzv3 lin3e133_vlife lin3zg_touch.
Section VCell.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Variable g : nat.
Lemma v_wakes : Wakes Y (fun r => tc (vTl p) *> [S0]^^(NV p + g) *> r) (fbehindV p g) (6 * Lp p).
Proof. intros [|[|c]] D l m r Hc HD; [exact (life_walk0V p Y Hp EY D l m g r HD)|exact (life_walkV p Y Hp EY D l m g r HD)|lia]. Qed.
Lemma v_dies : Dies Y (fun r => tc (vTl p) *> [S0]^^(NV p + g) *> r) (fbehindV p g) (6 * Lp p).
Proof.
  intros L r. eapply evstep_trans; [exact (contact7 L [] Y _)|].
  eapply evstep_trans; [apply (VlifeC p Y Hp EY)|].
  exact (lin3e51_wake.result_digit _ _ _ _ L [] 1 (result_V p ([S0]^^g *> r) Hp)).
Qed.
End VCell.
End lin3e133_vcell.

Module lin3e133_foldv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_val lin3e82_word lin3e51_wake lin3e93_sweep lin3e107_cons lin3e107_cfold lin3e126_dv
 lin3e126_foldz lin3s3_vdesc lin3e133_vlife lin3e133_vcell.
Section FoldV.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Definition fzWL (x : nat) : list sym := [S1]^^7 ++ flat (T1 :: Y) ++ tc (vTl p) ++ [S0]^^x.
Lemma fzW_L x r : fzW p Y ([S0]^^x *> r) = fzWL x *> r.
Proof. unfold fzW, fzWL. rewrite rs_flat, !Str_app_assoc. reflexivity. Qed.
Definition fbVL (g : nat) : list sym := trainL (dts p) ++ Dv ++ [S0]^^g.
Lemma fbehindV_L g r : fbehindV p g r = fbVL g *> r.
Proof. unfold fbehindV, fbVL. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
Lemma fbVL_len g : length (fbVL g) = tlenN (dtsN p) + (10 + g).
Proof. unfold fbVL. rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity. Qed.
Lemma fzWL_len g : length (fzWL (NV p + g)) = 8 * Lp p + 4 * p + 14 + g.
Proof.
  unfold fzWL. rewrite !length_app, !len_p1, flat_len. pose proof (NV_closed p Hp) as E. unfold clV, vTl in *. rewrite <- EY in E.
  unfold tlen in E. cbn [rl rtl] in *. lia.
Qed.
End FoldV.
End lin3e133_foldv.

Module lin3f79_pot.
Import lin3k_phi lin3b1_jump lin3e17_val lin3e17_any lin3e82_word lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e93_sweep lin3e107_sweep lin3e107_cons
 lin3e107_cfold lin3e126_foldz lin3e133_foldv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lval.
Definition ivS (s:sst) : Z := let '(_,_,_,Iv) := s in Iv.
Definition szS (s:sst) : nat := let '(_,_,q,_) := s in q.
Definition rho (s:sst) : nat := let '(k,Hd,q,_) := s in (2*q+length Hd+(if isV k then 0 else 2))%nat.
Definition Phi (s:sst) : Z := 16384*2^(Z.of_nat (rho s)).
Definition Law (s:sst) (len:nat) (s':sst) : Prop := 16*ivS s'+Z.of_nat len<=16*ivS s+Phi s'-Phi s.
Lemma Law_refl s : Law s 0 s.
Proof. unfold Law. lia. Qed.
Lemma Law_trans s a s1 b s2 : Law s a s1 -> Law s1 b s2 -> Law s (a+b) s2.
Proof. unfold Law. lia. Qed.
Lemma p4_gt q : 0<p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma p4_suc q : p4 (S q)=4*p4 q.
Proof. rewrite !p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma phi_ge s : 16384*p4 (szS s)<=Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. unfold Phi. cbn [szS rho].
 assert (p4 q<=2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))).
 { rewrite p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma phi_le k Hd q Iv : hok Hd=true -> Phi (k,Hd,q,Iv)<=131072*p4 q.
Proof.
 intro HH. unfold Phi. cbn [rho].
 assert (E:2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))<=2^(2*Z.of_nat q+3)).
 { apply Z.pow_le_mono_r;[lia|]. destruct Hd as [|a [|c t]];[| |discriminate HH];cbn [length];destruct (isV k);lia. }
 rewrite Z.pow_add_r,Z.pow_mul_r,<-p4_eq in E by lia. change (2^3) with 8 in E. lia.
Qed.
Lemma phi_step s s' : (rho s+1<=rho s')%nat -> 2*Phi s<=Phi s'.
Proof.
 intro H. unfold Phi.
 assert (2*2^Z.of_nat (rho s)<=2^Z.of_nat (rho s')).
 { rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma law_key s s' c : (rho s+1<=rho s')%nat -> 16*ivS s'+c-16*ivS s<=16384*p4 (szS s) ->
 16*ivS s'+c<=16*ivS s+Phi s'-Phi s.
Proof. intros H A. pose proof (phi_step s s' H). pose proof (phi_ge s). lia. Qed.
Lemma Ew_ub W : Ew W<=4^Z.of_nat (S (length W))-4.
Proof.
 induction W as [|x v IH].
 - cbn [Ew length]. change (4^Z.of_nat 1) with 4. lia.
 - cbn [Ew length]. rewrite (p4S (S (length v))).
   assert (0<4^Z.of_nat (S (length v))) by (apply Z.pow_pos_nonneg;lia).
   destruct x;cbn [edg];lia.
Qed.
Lemma rep_up k Hd q Iv W G : Rep (k,Hd,q,Iv) W G -> hok Hd=true /\ Iv<=4*p4 q.
Proof.
 intros (Hne & LW & HH & HE). split;[exact HH|].
 pose proof (Ew_ub W) as U. unfold Eh in HE. rewrite LW in *. rewrite p4_eq.
 rewrite (p4S q) in *. assert (0<4^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia).
 assert (0<=hv Hd) by (destruct Hd as [|a [|b t]];cbn [hv];lia).
 assert (0<=hv Hd*(4*4^Z.of_nat q)) by nia. lia.
Qed.
Lemma low_iv Hd q Iv : hok Hd=true -> -4<=lval Hd q Iv -> -7-4*p4 q<=Iv.
Proof.
Local Transparent lval.
unfold lval,bres. intros HH L.
 pose proof (p4_gt q) as P. rewrite p4_suc in L.
 destruct Hd as [|a [|c t]];cbn [hok hv] in *;[lia| |discriminate].
 apply Nat.leb_le in HH. assert (Z.of_nat a*(4*p4 q)<=4*p4 q) by nia. lia.
Local Opaque lval.
Qed.
Ltac brk H :=
 repeat (match type of H with context[match ?x with _ => _ end] => destruct x eqn:? end;try discriminate H).
Ltac props :=
 repeat match goal with
 | E:(_ && _)%bool=true |- _ => apply andb_prop in E;destruct E
 | E:(_ <=? _)%Z=true |- _ => apply Z.leb_le in E
 | E:(_ <? _)%Z=true |- _ => apply Z.ltb_lt in E
 | E:(_ <=? _)%nat=true |- _ => apply Nat.leb_le in E
 | E:(_ <? _)%nat=true |- _ => apply Nat.ltb_lt in E
 end.
Ltac getS H s' := apply (f_equal (fun o => match o with Some x => x | None => s' end)) in H;cbv beta iota in H;subst s'.
Ltac fin HH q :=
 first [cbn [hok] in HH;discriminate HH
 |apply law_key;[cbn [rho isV length];lia|cbn [ivS szS];pose proof (p4_gt q);try rewrite !p4_suc;lia]].
Lemma vmk_law s h s' W G : vmk s h=Some s' -> Rep s W G -> Law s (6+N.to_nat h) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vmk in H. cbv zeta in H.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma vend_law s o g s' W G : vend s o g=Some s' -> Rep s W G -> Law s (length (endc o)+N.to_nat g) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vend in H. cbv zeta in H.
 assert (EL:(length (endc o)<=15)%nat) by (destruct o;cbv;lia). revert EL. generalize (length (endc o)). intros c EL.
 brk H;props;getS H s';fin HH q.
Qed.
End lin3f79_pot.

Module lin3f79_base.
(* One sweep counts the cells traversed and bounds the change in potential. *)
Import lin3r_rules lin3c3_marker lin3d25_train lin3e17_val lin3e51_sweepv lin3e93_sweep lin3e107_sweep lin3e107_cfold lin3e126_dv lin3e126_foldz
 lin3e133_vlife lin3e133_foldv lin3f79_pot.
Definition StepOKL (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    (n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len /\ Law s len s').
Lemma StepOKL_intro s obj len s' : StepOKC s obj len s' -> (forall W G, Rep s W G -> Law s len s') -> StepOKL s obj len s'.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1).
  exists W1, G1, n1. exact (conj HR1 (conj R1 (conj E1 (B W G HR)))).
Qed.
Lemma StepOKL_weak s obj len s' : StepOKL s obj len s' -> StepOKC s obj len s'.
Proof.
  intros A W G HR l n r. destruct (A W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & E1 & _).
  exists W1, G1, n1. exact (conj HR1 (conj R1 E1)).
Qed.
Lemma StepOKL_law s obj len s' W G : StepOKL s obj len s' -> Rep s W G -> Law s len s'.
Proof. intros A HR. destruct (A W G HR (const S0) 0 (const S0)) as (W1 & G1 & n1 & _ & _ & _ & L). exact L. Qed.
Lemma StepOKL_trans s o1 a1 s1 o2 a2 s2 : StepOKL s o1 a1 s1 -> StepOKL s1 o2 a2 s2 -> StepOKL s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1 & L1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2 & L2). exists W2, G2, n2. split; [exact HR2|]. split; [|split;[lia|exact (Law_trans _ _ _ _ _ L1 L2)]].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma StepOKL_mk s h s' : vmk s h = Some s' -> StepOKL s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof. intro H. exact (StepOKL_intro _ _ _ _ (StepOKC_mk s h s' H) (fun W G HR => vmk_law s h s' W G H HR)). Qed.
Lemma vendC_okL s o g s' : vend s o g = Some s' -> StepOKL s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof. intro H. exact (StepOKL_intro _ _ _ _ (vendC_ok s o g s' H) (fun W G HR => vend_law s o g s' W G H HR)). Qed.
Lemma StepOKL_id s : StepOKL s (fun r => r) 0 s.
Proof. refine (StepOKL_intro _ _ _ _ _ (fun _ _ _ => Law_refl s)). intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|lia]. Qed.
Lemma vtrainC_okL hs : forall s s', vtrain s hs = Some s' -> StepOKL s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H; [apply Some_inj in H; subst s'; exact (StepOKL_id s)|].
  destruct (vmk s h) as [s1|] eqn:E; [|discriminate]. exact (StepOKL_trans s _ _ s1 _ _ s' (StepOKL_mk s h s1 E) (IH s1 s' H)).
Qed.
(* an event that turns one object into another, and its composition with the step over what it leaves *)
Definition First (s : sst) (obj : side -> side) (A : nat) (beh : side -> side) (B : nat) (a : sst) : Prop :=
  before_word s obj A beh B a /\
  (16 * ivS a + Z.of_nat A <= 16 * ivS s + Z.of_nat B + Phi a - Phi s)%Z.
Theorem first_join s obj A beh B a t : First s obj A beh B a -> StepOKL a beh B t -> StepOKL s obj A t.
Proof.
  intros [R L] S W G HR l n r. destruct (R W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  destruct (S W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2 & L2). exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|exact R2].
  - unfold Law in *. split; lia.
Qed.
(* what a frozen word leaves: a train and an end *)
Lemma fbL_okL p g u v a : vtrain u (dtsN p) = Some v -> vend v false g = Some a ->
  StepOKL u (fun r => trainR (map N.to_nat (dtsN p)) (lin3e50_btrain.Db *> [S0]^^(N.to_nat g) *> r)) (length (fbL p (N.to_nat g))) a.
Proof. intros H K. rewrite fbL_len. exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL _ _ _ H) (vendC_okL _ _ _ _ K)). Qed.
Lemma vobj_okL s o s' : vobj s o = Some s' -> StepOKL s (fun r => objsV [o] r) (olen1 o) s'.
Proof.
  destruct o as [gs g|gs g]; cbn [vobj];
    destruct (vtrain s gs) as [a|] eqn:T; [|discriminate| |discriminate]; intro E.
  - exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL _ _ _ T) (vendC_okL _ true _ _ E)).
  - exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL _ _ _ T) (vendC_okL _ false _ _ E)).
Qed.
Lemma vtrainV_ok s hs g s' : vtrainV s hs g = Some s' ->
  StepOKC s (fun r => trainR (map N.to_nat hs) (Dv *> [S0]^^(N.to_nat g) *> r)) (tlenN hs + (10 + N.to_nat g)) s'.
Proof.
 unfold vtrainV. destruct (vtrain s hs) as [a|] eqn:T; [|discriminate]. intro E.
 exact (StepOKC_trans _ _ _ _ _ _ _ (vtrainC_ok _ _ _ T) (vendVC_ok _ _ _ E)).
Qed.
Lemma full_motionL s gs y d : vobj s (OA gs y)=Some d -> StepOKL s (objsV [OA gs y]) (olen [OA gs y]) d.
Proof. intro E. cbn [olen]. rewrite Nat.add_0_r. exact (vobj_okL s (OA gs y) d E). Qed.
Lemma vobj_ok s o s' : vobj s o = Some s' -> StepOKC s (fun r => objsV [o] r) (olen1 o) s'.
Proof. intro H. exact (StepOKL_weak _ _ _ _ (vobj_okL _ _ _ H)). Qed.
End lin3f79_base.
